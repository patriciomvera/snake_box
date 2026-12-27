import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31956 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144008874291871788) (lf 8560172038198548529174) (lf 57349)) (node (lf 35737416622125) (lf 11543412780) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610110881991) (lf 138552827412566) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975031351) (lf 13288824902) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2751537159) (lf 963877535526600768) (lf 118758396264486) (lf 2751537159)) (node (lf 135801968320663) (lf 8855401021365870575662) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321431) (lf 1130531058946473992) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443547838) (lf 74772159791112) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 5838921751) (lf 1135039060579942512) (lf 1507408) (lf 5838921751)) (node (lf 4228309039) (lf 9371810780636921724982) (lf 4228309039) (lf 4228309039)) (node (lf 16040927463) (lf 85222083919892) (lf 16040927463) (lf 16040927463)) (node (lf 3244337) (lf 6051207674188580175886) (lf 3244337) (lf 3244337))) (node (node (lf 127005338427527) (lf 16643981352) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453641) (lf 9298122889031309770816) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856897071) (lf 11141341222) (lf 62129856897071) (lf 62129856897071)) (node (lf 3482023) (lf 9932505108) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 1135002774548742190) (lf 130851950936086) (lf 1335443)) (node (lf 12282405043) (lf 9298167914032467279916) (lf 12282405043) (lf 12282405043)) (node (lf 136904298930377) (lf 1144031961552699476) (lf 136904298930377) (lf 136904298930377)) (node (lf 9372063017957968363734) (lf 138004280311912) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5167751181) (lf 1008916280780783688) (lf 1044953871946678310) (lf 5167751181)) (node (lf 516157) (lf 105565196386356) (lf 516157) (lf 516157)) (node (lf 876647) (lf 137998104920076) (lf 876647) (lf 876647)) (node (lf 3383707) (lf 972886380290555912) (lf 3383707) (lf 3383707))) (node (node (lf 18790645768) (lf 1144008871808172072) (lf 1044942872669454404) (lf 18790645768)) (node (lf 1441187619047702576) (lf 123157516910646) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 108807751488355205487820840) (lf 1130512368188047382) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408193) (lf 90169483231246) (lf 3408193) (lf 3408193))) (node (node (lf 10920940892388331929608) (lf 1144046255204073512) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1044953874296258756) (lf 123158724870216) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1080995317913796782) (lf 138005084799024) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3539325) (lf 8560181044298291658772) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074084997) (lf 963869282075697204) (lf 1107975676205858852) (lf 11074084997)) (node (lf 134702322573477) (lf 8264961095818015064110) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 9372081014206750490710) (lf 1810587) (lf 1810587)) (node (lf 136905775456441) (lf 1130538762373087342) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9597722761) (lf 1144026468625399884) (lf 118760409694256) (lf 9597722761)) (node (lf 1564827) (lf 7896125296833490157620) (lf 1564827) (lf 1564827)) (node (lf 1990851) (lf 1130538755796418572) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 666609713886167052) (lf 3490073) (lf 3490073))) (node (node (lf 303139) (lf 1135006070465789992) (lf 9076843028238220197958) (lf 303139)) (node (lf 55531042086981) (lf 9371954895824997842998) (lf 55531042086981) (lf 55531042086981)) (node (lf 1117024664621465800) (lf 138001058660388) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3211601) (lf 1071975468100337678) (lf 3211601) (lf 3211601))) (node (node (lf 11068316686594672508940) (lf 8264952087519248678956) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 13758980293) (lf 9372062992111659581512) (lf 13758980293) (lf 13758980293)) (node (lf 16577880275) (lf 138005085356148) (lf 16577880275) (lf 16577880275)) (node (lf 109962102112296) (lf 7231862349700968775702) (lf 109962102112296) (lf 109962102112296)))) (node (node (node (lf 4764852231) (lf 107214598209590) (lf 8560181053094384680996) (lf 4764852231)) (node (lf 11437512784544503578646) (lf 112161863598126) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820749) (lf 1130493675550572552) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 6124994647185017716744) (lf 2089211) (lf 2089211))) (node (node (lf 172037) (lf 131954482479188) (lf 16509747248) (lf 172037)) (node (lf 8389107765) (lf 9150548929844295155764) (lf 8389107765) (lf 8389107765)) (node (lf 1876165) (lf 137998239399950) (lf 1876165) (lf 1876165)) (node (lf 3326245) (lf 101164465389580) (lf 3326245) (lf 3326245))) (node (node (lf 99517413499013) (lf 963880277192015912) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 12885590080) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175112365) (lf 882796796832153638) (lf 16175112365) (lf 16175112365)) (node (lf 3408225) (lf 738671705970737172) (lf 3408225) (lf 3408225))) (node (node (lf 61026049810471) (lf 8265006130714777223212) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 9371909871923351961676) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028021) (lf 1107993270875504708) (lf 139104933028021) (lf 139104933028021)) (node (lf 139651063988264) (lf 118757322522646) (lf 139651063988264) (lf 139651063988264))))) (node (node (node (node (lf 1106053) (lf 819750800632234030) (lf 8560181045397803286550) (lf 1106053)) (node (lf 62126769446959) (lf 136350985551916) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804250415255) (lf 138553498501216) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775538359) (lf 16846094416) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 13490004101) (lf 1116998271643877440) (lf 891813892429758502) (lf 13490004101)) (node (lf 9076626847213796245654) (lf 9150593962542034059310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 1130538755527983112) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 891813890416492552) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 1144050655733727352) (lf 1769656) (lf 118209782145171)) (node (lf 8523341871) (lf 8265042165009354391606) (lf 8523341871) (lf 8523341871)) (node (lf 16577847527) (lf 1098963531162615828) (lf 16577847527) (lf 16577847527)) (node (lf 3473717) (lf 972859992413749262) (lf 3473717) (lf 3473717))) (node (node (lf 1035927981061849222) (lf 123151745450024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 9298239982621621616704) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143666995246) (lf 107762541953072) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3342711) (lf 118759605043220) (lf 3342711) (lf 3342711)))) (node (node (node (lf 872488965) (lf 819754099167117364) (lf 828753601907441700) (lf 872488965)) (node (lf 16308953267) (lf 9372080991117006307372) (lf 16308953267) (lf 16308953267)) (node (lf 1117015867454570696) (lf 1144037459110920276) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9372063017957162926262) (lf 135254427000950) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11610988677) (lf 1144024269602144328) (lf 127554489745446) (lf 11610988677)) (node (lf 516147) (lf 9150449850652492824628) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 891797947766325260) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 1044909887320621064) (lf 3293449) (lf 3293449))) (node (node (lf 156136825323532) (lf 918829986595848232) (lf 14497120324) (lf 156136825323532)) (node (lf 12953559225) (lf 139650191573046) (lf 12953559225) (lf 12953559225)) (node (lf 108807751488355205353373736) (lf 1071941933532561430) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3547567) (lf 101164599607310) (lf 3547567) (lf 3547567))) (node (node (lf 11745468587) (lf 7379481350381815316524) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296258696) (lf 1008916274136907848) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1974385) (lf 107764488822852) (lf 1974385) (lf 1974385)) (node (lf 3441023) (lf 1071938082557263892) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221601413) (lf 1080962877555081268) (lf 118759605174308) (lf 13221601413)) (node (lf 134702591025317) (lf 7896071250339426730030) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826971) (lf 9298276029010826690656) (lf 1826971) (lf 1826971)) (node (lf 136905641107641) (lf 16375832692) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9530605704) (lf 14362894422) (lf 118760543928368) (lf 9530605704)) (node (lf 2056371) (lf 123157382692916) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 1130485979371716622) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 6051207673089068548108) (lf 3440925) (lf 3440925))) (node (node (lf 1351843) (lf 1008906378532012072) (lf 135254426697808) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 9372080996614564446262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958123) (lf 1130512369127571492) (lf 1958123) (lf 1958123)) (node (lf 3375445) (lf 130851414065166) (lf 3375445) (lf 3375445))) (node (node (lf 11611234445) (lf 7084369473998944649260) (lf 11611234445) (lf 11611234445)) (node (lf 13758931085) (lf 123158993305676) (lf 13758931085) (lf 13758931085)) (node (lf 66528306159701) (lf 891820488761327684) (lf 66528306159701) (lf 66528306159701)) (node (lf 1335336) (lf 9076536757075279380502) (lf 1335336) (lf 1335336)))) (node (node (node (lf 9597689991) (lf 1116992774085738550) (lf 1044953871812460580) (lf 9597689991)) (node (lf 101717107957911) (lf 11677630510) (lf 101717107957911) (lf 101717107957911)) (node (lf 761933) (lf 137997836484616) (lf 761933) (lf 761933)) (node (lf 14020088513050675216444) (lf 828752500516749320) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5704687637) (lf 139648916504660) (lf 1044942878038360132) (lf 5704687637)) (node (lf 12953559221) (lf 9150593965840568942644) (lf 12953559221) (lf 12953559221)) (node (lf 15369543845) (lf 1130534357884059662) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 12349177868) (lf 3309863) (lf 3309863))) (node (node (lf 1026915284114751620) (lf 1144024264971190312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118210990497927) (lf 136352327729216) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980418765) (lf 91269867634726) (lf 16980418765) (lf 16980418765)) (node (lf 3260771) (lf 972867689397911572) (lf 3260771) (lf 3260771))) (node (node (lf 91277957943850287122169894) (lf 7527172396562072010796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135043605) (lf 9371954907919625748556) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513076) (lf 16845930564) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 864785697394393132) (lf 10066722838) (lf 864785697394393132) (lf 864785697394393132))))) (node (node (node (node (lf 1597573) (lf 918829992434565166) (lf 1071939182068891670) (lf 1597573)) (node (lf 62126769446953) (lf 1135001672419541036) (lf 62126769446953) (lf 62126769446953)) (node (lf 8191327264458147414166) (lf 139654083887216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775440087) (lf 138004682096720) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 13624254603) (lf 1144021520621748288) (lf 12349390886) (lf 13624254603)) (node (lf 136901614297269) (lf 9372080992216517935150) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556818512) (lf 698139315498287116) (lf 193520556818512) (lf 193520556818512)) (node (lf 3318163) (lf 1071957875511640072) (lf 3318163) (lf 3318163))) (node (node (lf 117659959222418) (lf 783720896249823272) (lf 16376070260) (lf 117659959222418)) (node (lf 17114341567) (lf 918834385179476022) (lf 17114341567) (lf 17114341567)) (node (lf 16577781927) (lf 738675561106538518) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 738668407435853838) (lf 3424567) (lf 3424567))) (node (node (lf 57727112241189) (lf 1008923970718318632) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 112163608428616) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192090799) (lf 10402529328) (lf 132507192090799) (lf 132507192090799)) (node (lf 3187075) (lf 12349243412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 900827139937992756) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 64324987412517) (lf 7896017207143898185774) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007709) (lf 1144052852273938516) (lf 1007709) (lf 1007709)) (node (lf 1693419988264583272) (lf 1071984265065775208) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 918828891447050372) (lf 112161125466188) (lf 12348686384) (lf 918828891447050372)) (node (lf 11585104751533025017898) (lf 109963242962996) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1876131) (lf 138003205947404) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 127552476479496) (lf 3244301) (lf 3244301))) (node (node (lf 157234323701774) (lf 1008901980485435432) (lf 118760544010310) (lf 157234323701774)) (node (lf 614467) (lf 8265105215404137693238) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 10403102742) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293509) (lf 9529851918) (lf 3293509) (lf 3293509))) (node (node (lf 15772016811) (lf 9150368781461153497132) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 1144024264971288648) (lf 15772262603) (lf 15772262603)) (node (lf 62129454063665) (lf 12349300816) (lf 62129454063665) (lf 62129454063665)) (node (lf 100066497421366) (lf 1098997066267262996) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 7231862348606289805445) (lf 1144013272338382900) (lf 12349374500) (lf 7231862348606289805445)) (node (lf 9002857885867424759972) (lf 7527172397661583638574) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056395) (lf 9372063014101892137072) (lf 2056395) (lf 2056395)) (node (lf 1121531563521802424) (lf 828740405888663560) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 16644595832) (lf 127550328799280) (lf 10134659219)) (node (lf 9224227824150015983770) (lf 963869282075836468) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564549) (lf 85221681004558) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 82472767504396) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 12885426216) (lf 15972810832) (lf 1351717)) (node (lf 1026932878649893058) (lf 8265042170506912530496) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16980517099) (lf 1098968479434702884) (lf 16980517099) (lf 16980517099)) (node (lf 3359063) (lf 828744804740546580) (lf 3359063) (lf 3359063))) (node (node (lf 1433647) (lf 8264961094718503436332) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 139651667968076) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727329300533) (lf 118760410406980) (lf 68727329300533) (lf 68727329300533)) (node (lf 117660831105064) (lf 7305658333195195957270) (lf 117660831105064) (lf 117660831105064)))) (node (node (node (lf 10134610055) (lf 1144014371850010678) (lf 14496858148) (lf 10134610055)) (node (lf 135802505339063) (lf 136351119769646) (lf 135802505339063) (lf 135802505339063)) (node (lf 16980353229) (lf 1130511267736879112) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 747672308155727880) (lf 2089087) (lf 2089087))) (node (node (lf 98966046916740) (lf 1117010363385823299) (lf 108863999836230) (lf 98966046916740)) (node (lf 16980091061) (lf 9372026952319524274228) (lf 16980091061) (lf 16980091061)) (node (lf 7047274567) (lf 738675560972320788) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 1044953870201847820) (lf 3391789) (lf 3391789))) (node (node (lf 30239724216359) (lf 1008918473160097832) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 1008911876090396736) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1135039063198040268) (lf 1044926383417786406) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3228009) (lf 972868788909555732) (lf 3228009) (lf 3228009))) (node (node (lf 131403384938639) (lf 8265042159511796252716) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509764628) (lf 15033172052) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135043461982748852) (lf 138003206422598) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 94568939421740) (lf 118759605059606) (lf 94568939421740) (lf 94568939421740))))) (node (node (node (node (lf 1597575) (lf 95668451049518) (lf 1108004265656238102) (lf 1597575)) (node (lf 1466419) (lf 9298122878036193493036) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1008923970718318676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 138005219033168) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1155085) (lf 109964249694280) (lf 8560181054193896308774) (lf 1155085)) (node (lf 1116998273120780468) (lf 7896026217641687826484) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709958095064) (lf 738675560435449868) (lf 123709958095064) (lf 123709958095064)) (node (lf 3449251) (lf 972885280778911752) (lf 3449251) (lf 3449251))) (node (node (lf 153933104447496) (lf 11543085096) (lf 8560181070686570725444) (lf 153933104447496)) (node (lf 1581121) (lf 9298077847537477845046) (lf 1581121) (lf 1581121)) (node (lf 66528037642313) (lf 137998776008726) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506491) (lf 972867688995258382) (lf 3506491) (lf 3506491))) (node (node (lf 26940786647049) (lf 1117015860944044072) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906181) (lf 9150503904843137646664) (lf 128107668906181) (lf 128107668906181)) (node (lf 140203773485231) (lf 127553751547952) (lf 140203773485231) (lf 140203773485231)) (node (lf 3416479) (lf 8560172037099036901396) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 13087703092) (lf 891802890870849572) (lf 4630683653)) (node (lf 11363716799950764785684) (lf 7379517380278345973806) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1827037) (lf 9371954913417183887446) (lf 1827037) (lf 1827037)) (node (lf 136905775554793) (lf 15570526312) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1215997189164187654) (lf 1080976073842098252) (lf 135252279214128) (lf 1215997189164187654)) (node (lf 1548443) (lf 9298059832039456702516) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 1130534357749841932) (lf 1892515) (lf 1892515)) (node (lf 3391763) (lf 6051171644292049518604) (lf 3391763) (lf 3391763))) (node (node (lf 1288081174635397134) (lf 918833285130780712) (lf 1044953874094161990) (lf 1288081174635397134)) (node (lf 1663171) (lf 9371909859828724056118) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063176) (lf 1130494776941264932) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227975) (lf 107761669537806) (lf 3227975) (lf 3227975))) (node (node (lf 24741897609229) (lf 7379508371979579588652) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 9298167929425630068808) (lf 1679437) (lf 1679437)) (node (lf 7986913395) (lf 127555698122856) (lf 7986913395) (lf 7986913395)) (node (lf 98966985670696) (lf 134150351650836) (lf 98966985670696) (lf 98966985670696)))) (node (node (node (lf 2617319431) (lf 918834390481076278) (lf 8781532974780047196196) (lf 2617319431)) (node (lf 9002857885867424645268) (lf 8855337970971087274030) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321749) (lf 698136016694919176) (lf 6510321749) (lf 6510321749)) (node (lf 1024123) (lf 7231790284410349322248) (lf 1024123) (lf 1024123))) (node (node (lf 7748434236364146507923) (lf 117658683621460) (lf 135254426697776) (lf 7748434236364146507923)) (node (lf 532541) (lf 1135006070466052148) (lf 532541) (lf 532541)) (node (lf 16443580645) (lf 882790748645785614) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 7231862344203410636812) (lf 3178789) (lf 3178789))) (node (node (lf 88253503491431971867082756) (lf 1144019866924613672) (lf 1108013066178445416) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 112163071557696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16980467885) (lf 91269867372582) (lf 16980467885) (lf 16980467885)) (node (lf 3391835) (lf 972859992816402452) (lf 3391835) (lf 3391835))) (node (node (lf 26941189316623) (lf 9371765739143089799212) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513271053890756684) (lf 1117004865827668044) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 139104933028083) (lf 1071964473856475204) (lf 139104933028083) (lf 139104933028083)) (node (lf 136352529055784) (lf 91269531746326) (lf 136352529055784) (lf 136352529055784)))) (node (node (node (lf 13355901063) (lf 12885450816) (lf 101166210220070) (lf 13355901063)) (node (lf 100617327796375) (lf 1080959575597416494) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 137997836746760) (lf 794719) (lf 794719)) (node (lf 115457101795695841518534718) (lf 972868788104249352) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 188435) (lf 1144037459110920227) (lf 13289062470) (lf 188435)) (node (lf 4362592311) (lf 105565330604086) (lf 4362592311) (lf 4362592311)) (node (lf 7449927719) (lf 101165472841748) (lf 7449927719) (lf 7449927719)) (node (lf 3457327) (lf 6051198666989325418510) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120682653817520134) (lf 688168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 1144019866924777536) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135035764260307116) (lf 1098969578946330662) (lf 1135035764260307116) (lf 1135035764260307116)) (node (lf 3244399) (lf 81369229557780) (lf 3244399) (lf 3244399))) (node (node (lf 1071961176664260750) (lf 112161729380396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 17046683732) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69827109511223) (lf 1130534361642156102) (lf 69827109511223) (lf 69827109511223)) (node (lf 1080958479508570156) (lf 12349259798) (lf 1080958479508570156) (lf 1080958479508570156)))))) (node (node (node (node (node (lf 90117) (lf 1144021519279570988) (lf 107762206408726) (lf 90117)) (node (lf 62125695688749) (lf 117659287601196) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881943) (lf 139652339056726) (lf 122610110881943) (lf 122610110881943)) (node (lf 113038991888536552793096246) (lf 13288562758) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 4899282953) (lf 1008911880586788928) (lf 1044926379994775590) (lf 4899282953)) (node (lf 7010591510958326464662) (lf 9150548926545760272430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114603743) (lf 1071941932593037320) (lf 17114603743) (lf 17114603743)) (node (lf 1148555359906676926) (lf 1044909887320358920) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3691175955) (lf 1144046259834699888) (lf 127557845844072) (lf 3691175955)) (node (lf 516151) (lf 109963377180726) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 118757658886164) (lf 16577798375) (lf 16577798375)) (node (lf 3375413) (lf 6124994650483552600078) (lf 3375413) (lf 3375413))) (node (node (lf 819750800901554310) (lf 16912449576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259986953) (lf 9371909865326282195008) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574767) (lf 16845684774) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309941) (lf 882806691967041556) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1597587) (lf 1135014320159031342) (lf 134150485868566) (lf 1597587)) (node (lf 12148170899) (lf 9371954890327439704108) (lf 12148170899) (lf 12148170899)) (node (lf 123159866687688) (lf 1080987063388209236) (lf 123159866687688) (lf 123159866687688)) (node (lf 9372063017957968363702) (lf 130856380489838) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9887797121270128132100) (lf 1080973874818842696) (lf 1071975469710950438) (lf 9887797121270128132100)) (node (lf 499763) (lf 864790090139303988) (lf 499763) (lf 499763)) (node (lf 843843) (lf 101165472776204) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 8560181037701221892104) (lf 3178761) (lf 3178761))) (node (node (lf 1269907) (lf 819750793317302312) (lf 1107993268392165444) (lf 1269907)) (node (lf 175926223028272) (lf 131953610063926) (lf 175926223028272) (lf 175926223028272)) (node (lf 108807456308923179341512744) (lf 85222218137622) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440961) (lf 747675606690611214) (lf 3440961) (lf 3440961))) (node (node (lf 1400875) (lf 1135043453861691432) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 131954818023496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1144046262788374702) (lf 135250333057072) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3359103) (lf 9002902902068126203924) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221568645) (lf 963877534721294388) (lf 11006246948) (lf 13221568645)) (node (lf 103916265447589) (lf 9297978763947629002798) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827027) (lf 9150666047623862812768) (lf 1827027) (lf 1827027)) (node (lf 136905775325369) (lf 16846274670) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1171597) (lf 688195) (lf 1044942872669356080) (lf 1171597)) (node (lf 2056383) (lf 8265060178308352278580) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 16845471756) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 828743704692031500) (lf 3522841) (lf 3522841))) (node (node (lf 319523) (lf 918834384642424872) (lf 127556637229126) (lf 319523)) (node (lf 46734412128261) (lf 9150666024534118629430) (lf 46734412128261) (lf 46734412128261)) (node (lf 1117024664621449416) (lf 882795697320525860) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3244369) (lf 1108004265119367182) (lf 3244369) (lf 3244369))) (node (node (lf 11068316684945203691532) (lf 8855247897879028072492) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 112713566560397) (lf 9372081006510169096264) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880243) (lf 135252279517302) (lf 16577880243) (lf 16577880243)) (node (lf 109964249595944) (lf 7305649325995941199894) (lf 109964249595944) (lf 109964249595944)))) (node (node (node (lf 2617434119) (lf 963870386754863158) (lf 9002902910864219226148) (lf 2617434119)) (node (lf 11437512780695877238806) (lf 918829987132964910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8389369941) (lf 747682759421771784) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 7305586267904576503816) (lf 2056435) (lf 2056435))) (node (node (lf 434197) (lf 136350381572180) (lf 891820490707484740) (lf 434197)) (node (lf 499757) (lf 9298122882434240004148) (lf 499757) (lf 499757)) (node (lf 1876133) (lf 118757658837006) (lf 1876133) (lf 1876133)) (node (lf 3162407) (lf 9395634188) (lf 3162407) (lf 3162407))) (node (node (lf 125906229502117) (lf 1080973869248479272) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 117660629778496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980517069) (lf 1130511269750145062) (lf 16980517069) (lf 16980517069)) (node (lf 3440993) (lf 828752501322055700) (lf 3440993) (lf 3440993))) (node (node (lf 34637770711055) (lf 8855301941074556616748) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 8855446073854818779212) (lf 14430134419) (lf 14430134419)) (node (lf 136905641205941) (lf 1130538759554515012) (lf 136905641205941) (lf 136905641205941)) (node (lf 783720904101576748) (lf 1044917583901753366) (lf 783720904101576748) (lf 783720904101576748))))) (node (node (node (node (lf 1138821) (lf 864786796906020910) (lf 108861718052886) (lf 1138821)) (node (lf 35737416605737) (lf 138550008840236) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 139653010145376) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204444672231) (lf 127553751547984) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 109960357789828) (lf 1135012670153392192) (lf 101166210482214) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 9298167915131978907694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348688) (lf 10402988040) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3219847) (lf 101164197216264) (lf 3219847) (lf 3219847))) (node (node (lf 118209782145159) (lf 1144052854756982908) (lf 1071984267011932264) (lf 118209782145159)) (node (lf 1040447) (lf 8855337975369133785142) (lf 1040447) (lf 1040447)) (node (lf 16040911047) (lf 1107970730417373204) (lf 16040911047) (lf 16040911047)) (node (lf 3506485) (lf 8781325797102559870990) (lf 3506485) (lf 3506485))) (node (node (lf 8486322024707295297670) (lf 136347495596072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 9372026958916594040896) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584177088541573166) (lf 138001863180336) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3424633) (lf 1044936278552674324) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409359877) (lf 878301994975412276) (lf 7231871364596804927524) (lf 1409359877)) (node (lf 16308920467) (lf 6715425586424339398702) (lf 16308920467) (lf 16308920467)) (node (lf 136354476007624) (lf 1117024657037197396) (lf 136354476007624) (lf 136354476007624)) (node (lf 9372058511608756486326) (lf 138005219836022) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13758472325) (lf 13691543628) (lf 130853024677926) (lf 13758472325)) (node (lf 516139) (lf 9298023803242437673012) (lf 516139) (lf 516139)) (node (lf 1925349) (lf 1130512367516958732) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 9127460872) (lf 3326217) (lf 3326217))) (node (node (lf 156136825651220) (lf 11677319208) (lf 9076843027138708570180) (lf 156136825651220)) (node (lf 106115624304824) (lf 963870381587464246) (lf 106115624304824) (lf 106115624304824)) (node (lf 136905372803303) (lf 1130534358420930582) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178821) (lf 118756785651726) (lf 3178821) (lf 3178821))) (node (node (lf 11611234443) (lf 95669054717996) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296242312) (lf 1080973869248577608) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129856913489) (lf 138001864130628) (lf 62129856913489) (lf 62129856913489)) (node (lf 3473791) (lf 1098959680724140052) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11074183301) (lf 1116991674574110772) (lf 1044936279626416164) (lf 11074183301)) (node (lf 134702591025301) (lf 8855301942174068244526) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728715) (lf 9372063005305799114848) (lf 1728715) (lf 1728715)) (node (lf 136904835801273) (lf 16846323828) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1204243) (lf 15033172035) (lf 1044943972181000240) (lf 1204243)) (node (lf 1400987) (lf 131953475846196) (lf 1400987) (lf 1400987)) (node (lf 7852597349) (lf 738675560569667598) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 675616913140924428) (lf 3473693) (lf 3473693))) (node (node (lf 1368227) (lf 1080963973643681832) (lf 1769552) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 7527172407557188288576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925323) (lf 118758262923300) (lf 1925323) (lf 1925323)) (node (lf 3391829) (lf 6051207677487115059220) (lf 3391829) (lf 3391829))) (node (node (lf 12684992677) (lf 100067101294636) (lf 12684992677) (lf 12684992677)) (node (lf 990904631520952460) (lf 131955086458956) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867093) (lf 1130512371275055172) (lf 68727597867093) (lf 68727597867093)) (node (lf 1597480) (lf 90170020102166) (lf 1597480) (lf 1597480)))) (node (node (node (lf 10134560903) (lf 1135007172595253302) (lf 1071975469576732708) (lf 10134560903)) (node (lf 135802102669491) (lf 117659421818926) (lf 135802102669491) (lf 135802102669491)) (node (lf 1024093) (lf 101165472743432) (lf 1024093) (lf 1024093)) (node (lf 1711436586065559612) (lf 972867688592605192) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 98966046916740) (lf 139646433132611) (lf 1098986073566904388) (lf 98966046916740)) (node (lf 12953559213) (lf 9298167918430513791028) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 1107970730014720014) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 107761535320076) (lf 3326247) (lf 3326247))) (node (node (lf 1026919682161262724) (lf 13690830888) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127007083520135) (lf 138551351017536) (lf 127007083520135) (lf 127007083520135)) (node (lf 16980418733) (lf 137999850012710) (lf 16980418733) (lf 16980418733)) (node (lf 3309923) (lf 8560027921910960783380) (lf 3309923) (lf 3309923))) (node (node (lf 91277957943850287122169870) (lf 109962706092076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544200348022960848916) (lf 9372026965513663807564) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1135043461982863540) (lf 108862053679174) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 878307491996762156) (lf 882806692101259286) (lf 878307491996762156) (lf 878307491996762156))))) (node (node (node (node (lf 1138823) (lf 918841538044854318) (lf 10066984982) (lf 1138823)) (node (lf 11216124826914795126824) (lf 1144008871808499756) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9076798002144061571222) (lf 138555109113976) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775440055) (lf 134150821412944) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11476787339) (lf 918844280247222307) (lf 8560172046994641551398) (lf 11476787339)) (node (lf 136902151184567) (lf 7084369478396991160372) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556802128) (lf 666609718919331852) (lf 193520556802128) (lf 193520556802128)) (node (lf 3326211) (lf 12349145096) (lf 3326211) (lf 3326211))) (node (node (lf 963870385950048390) (lf 819749693805658152) (lf 16510287990) (lf 963870385950048390)) (node (lf 12819292335) (lf 7896125297933001785398) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 747682760361295894) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 828752500919402510) (lf 3359035) (lf 3359035))) (node (node (lf 26940786663433) (lf 1080981565829988392) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906183) (lf 918844280784126024) (lf 128107668906183) (lf 128107668906183)) (node (lf 140203907735783) (lf 16844980272) (lf 140203907735783) (lf 140203907735783)) (node (lf 3219847) (lf 7305793440084505690132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 918833290969448500) (lf 91270471270436) (lf 2483134469)) (node (lf 64324987297813) (lf 8264952088618760306734) (lf 64324987297813) (lf 64324987297813)) (node (lf 778323) (lf 8855446079352376918102) (lf 778323) (lf 778323)) (node (lf 206716307161204) (lf 1130534363923857512) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1171471) (lf 112163272949836) (lf 14497022000) (lf 1171471)) (node (lf 1564861) (lf 900818887158333492) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 1044920335097200652) (lf 1925351) (lf 1925351)) (node (lf 3162383) (lf 130851011411976) (lf 3162383) (lf 3162383))) (node (node (lf 157236471185422) (lf 1080959575597105192) (lf 1044943972181082182) (lf 157236471185422)) (node (lf 680003) (lf 8855401025763917086774) (lf 680003) (lf 680003)) (node (lf 132506789388489) (lf 10067337238) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342661) (lf 118759604994062) (lf 3342661) (lf 3342661))) (node (node (lf 8633859947400709554314) (lf 9297942734051098345516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 8265105225299742343240) (lf 13758980235) (lf 13758980235)) (node (lf 1657386792662138928) (lf 16845832272) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 94568939094056) (lf 14496727060) (lf 94568939094056) (lf 94568939094056)))) (node (node (node (lf 1105927) (lf 1144021519816441908) (lf 7305793448880598712356) (lf 1105927)) (node (lf 9002857885867424759956) (lf 109962840309806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1663131) (lf 9372081028500401651824) (lf 1663131) (lf 1663131)) (node (lf 1121531562716496056) (lf 6051198663690790535176) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14161191059) (lf 16912769148) (lf 655408) (lf 14161191059)) (node (lf 1548349) (lf 1008905279020630068) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 137998239137806) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 6125057699778824273932) (lf 3408159) (lf 3408159))) (node (node (lf 29140078370853) (lf 105558753935400) (lf 16375513168) (lf 29140078370853)) (node (lf 918844288368394372) (lf 8855337980866691924032) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175161549) (lf 1107975678689460260) (lf 16175161549) (lf 16175161549)) (node (lf 3424599) (lf 7231799298206673846292) (lf 3424599) (lf 3424599))) (node (node (lf 26941189349415) (lf 8855256905078282829868) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716473473078755400) (lf 963882476215369804) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68727329169461) (lf 138003206406212) (lf 68727329169461) (lf 68727329169461)) (node (lf 123156241842216) (lf 972868789043773462) (lf 123156241842216) (lf 123156241842216)))) (node (node (node (lf 11208351879) (lf 1144021519950659638) (lf 8781695104366632828964) (lf 11208351879)) (node (lf 101717107859607) (lf 138550143057966) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 891797947497889800) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529086) (lf 828753600028393480) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 98966046916740) (lf 1135024762163740739) (lf 118760544862278) (lf 98966046916740)) (node (lf 16980091053) (lf 9372080995515052818484) (lf 16980091053) (lf 16980091053)) (node (lf 7047274535) (lf 747682760227078164) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 14496661516) (lf 3457325) (lf 3457325))) (node (node (lf 56628540203047) (lf 1117004865827602472) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 1080969471202066496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135039063198040236) (lf 1130531060959739942) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3309929) (lf 8560036929110215540756) (lf 3309929) (lf 3309929))) (node (node (lf 855780147877691534) (lf 8855337969871575646252) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 16107044948) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1044943975603830854) (lf 2023543) (lf 2023543)) (node (lf 963864889196724268) (lf 1044936278686892054) (lf 963864889196724268) (lf 963864889196724268))))) (node (node (node (node (lf 1204363) (lf 1008901984982138926) (lf 14496743446) (lf 1204363)) (node (lf 3691421747) (lf 9371909854331165917228) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509769) (lf 1080981565829988436) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323415) (lf 1269840) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3020005387) (lf 963880277192015907) (lf 108862791794726) (lf 3020005387)) (node (lf 136351858475188) (lf 8264961099116549947444) (lf 136351858475188) (lf 136351858475188)) (node (lf 843877) (lf 747682759690207244) (lf 843877) (lf 843877)) (node (lf 3482023) (lf 8560172030501967134728) (lf 3482023) (lf 3482023))) (node (node (lf 153933104447496) (lf 94563637493800) (lf 9076689904751377694788) (lf 153933104447496)) (node (lf 1441187619047702576) (lf 9371864823832450269238) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66528037642281) (lf 101165472858134) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522875) (lf 8560027918612425900046) (lf 3522875) (lf 3522875))) (node (node (lf 57727649128485) (lf 1135030259721961512) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502109321) (lf 9371864833728054919240) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773452463) (lf 138004279394352) (lf 140203773452463) (lf 140203773452463)) (node (lf 3441021) (lf 107762072190996) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630814725) (lf 98966985932852) (lf 118758262046756) (lf 4630814725)) (node (lf 11363716799950764670996) (lf 100067235512366) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1810643) (lf 9150666042126304673878) (lf 1810643) (lf 1810643)) (node (lf 136905775554777) (lf 16846225512) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11745222795) (lf 1117004868713644108) (lf 1507376) (lf 11745222795)) (node (lf 2056381) (lf 9371846808334429126708) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 1098963530625744908) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 78074720927756) (lf 3375385) (lf 3375385))) (node (node (lf 1843393) (lf 98961684070440) (lf 1071975471858434118) (lf 1843393)) (node (lf 1728707) (lf 8855446061760190873654) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 90170355744804) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293511) (lf 972886380693209102) (lf 3293511) (lf 3293511))) (node (node (lf 26941055082509) (lf 98967589650476) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 9371954905720602493000) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577896691) (lf 138004280049768) (lf 16577896691) (lf 16577896691)) (node (lf 107214463729704) (lf 6125057705276382412822) (lf 107214463729704) (lf 107214463729704)))) (node (node (node (lf 4764803079) (lf 12214255651) (lf 9002893903664964468772) (lf 4764803079)) (node (lf 1499191) (lf 9150485876150976970798) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 1130481580922486792) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 7305577260705321746440) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 117653516222531) (lf 1769520) (lf 1220629)) (node (lf 8389140541) (lf 1144013269855010868) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 891797947900542990) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 7305649320498383061004) (lf 3195173) (lf 3195173))) (node (node (lf 88255274378863047984037892) (lf 918844280247222312) (lf 15571026024) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 7896125303430559924288) (lf 1630279) (lf 1630279)) (node (lf 15772262573) (lf 137999849750566) (lf 15772262573) (lf 15772262573)) (node (lf 3490139) (lf 8559964871516177481748) (lf 3490139) (lf 3490139))) (node (node (lf 61026184060967) (lf 105564659515436) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513271053890756680) (lf 1135019264605585484) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 136905641320629) (lf 1130534361507938372) (lf 136905641320629) (lf 136905641320629)) (node (lf 138549404860456) (lf 101165136478230) (lf 138549404860456) (lf 138549404860456)))) (node (node (node (lf 13356032135) (lf 13087801408) (lf 882796790993518630) (lf 13356032135)) (node (lf 135801968418983) (lf 1135002771931168814) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523604055) (lf 118757658787848) (lf 8523604055) (lf 8523604055)) (node (lf 140204310388927) (lf 8560036922513145774088) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5838659603) (lf 1144037461594194016) (lf 14497022032) (lf 5838659603)) (node (lf 4362592303) (lf 864791189650931766) (lf 4362592303) (lf 4362592303)) (node (lf 7986798663) (lf 882790749048438804) (lf 7986798663) (lf 7986798663)) (node (lf 3506479) (lf 666610813397794830) (lf 3506479) (lf 3506479))) (node (node (lf 88859811120685952352403462) (lf 14362001448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 8265105220901695832128) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135039062795190444) (lf 1130537658029604902) (lf 1135039062795190444) (lf 1135039062795190444)) (node (lf 3285391) (lf 1044916484390125588) (lf 3285391) (lf 3285391))) (node (node (lf 1071961176664227982) (lf 918828887621337132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 123159664394326) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440279095) (lf 1130537660177088582) (lf 66528440279095) (lf 66528440279095)) (node (lf 1116987276527599660) (lf 7305793441184017317910) (lf 1116987276527599660) (lf 1116987276527599660)))))) (node (node (node (node (node (lf 90119) (lf 810743601377476654) (lf 891795194960723990) (lf 90119)) (node (lf 35737416622121) (lf 123156845821996) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804250415303) (lf 131956428636256) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672243) (lf 16845946950) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 9740205152082650513412) (lf 1080969474624847936) (lf 11140464678) (lf 9740205152082650513412)) (node (lf 9076653869361651925158) (lf 9298122879135705120814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587351) (lf 1130534357481406472) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 9127198728) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5838659603) (lf 1135043456478969976) (lf 134154915610740) (lf 5838659603)) (node (lf 8523341879) (lf 900819986669961270) (lf 8523341879) (lf 8523341879)) (node (lf 15638257863) (lf 1044920335634071572) (lf 15638257863) (lf 15638257863)) (node (lf 3391797) (lf 675618012652552206) (lf 3391797) (lf 3391797))) (node (node (lf 1035927981531652258) (lf 17046683688) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874309) (lf 8855446067257749012544) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324271) (lf 12349300784) (lf 69826438324271) (lf 69826438324271)) (node (lf 3252619) (lf 891813891221798932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 1144009973803499566) (lf 135249997512726) (lf 7158066364012550996100)) (node (lf 16308936883) (lf 9372026947921477763116) (lf 16308936883) (lf 16308936883)) (node (lf 136354476007638) (lf 1117015860944044116) (lf 136354476007638) (lf 136354476007638)) (node (lf 9372063017957968232630) (lf 138004682965102) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11610988683) (lf 1117002671837872200) (lf 1108004266729979942) (lf 11610988683)) (node (lf 499755) (lf 7896071253637961613364) (lf 499755) (lf 499755)) (node (lf 843811) (lf 138001058463756) (lf 843811) (lf 843811)) (node (lf 3211529) (lf 108860778528776) (lf 3211529) (lf 3211529))) (node (node (lf 1269899) (lf 864786790262095912) (lf 13153992772) (lf 1269899)) (node (lf 175926223011888) (lf 136351656640566) (lf 175926223011888) (lf 175926223011888)) (node (lf 108807751456828358694338600) (lf 137998776270870) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473729) (lf 972868788506902542) (lf 3473729) (lf 3473729))) (node (node (lf 3154485291) (lf 1144052852273938472) (lf 3154485291) (lf 3154485291)) (node (lf 1044945627757707400) (lf 138551887888456) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1144046262788341934) (lf 1269808) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3383707) (lf 108861583835156) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 1008905279020367907) (lf 882806693040783396) (lf 10000375941)) (node (lf 103916265447573) (lf 9371765740242601426990) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827019) (lf 9298240000213807661152) (lf 1827019) (lf 1827019)) (node (lf 136905641238745) (lf 1108019659154571380) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1171593) (lf 1597524) (lf 13153894448) (lf 1171593)) (node (lf 1466539) (lf 12080283700) (lf 1466539) (lf 1466539)) (node (lf 1597603) (lf 698139315632504846) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 7231790286609372577804) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 12214255656) (lf 127557845188688) (lf 352291)) (node (lf 97926090784102505085681668) (lf 9298239977124063477814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925227) (lf 1130511269615927332) (lf 1925227) (lf 1925227)) (node (lf 3293521) (lf 14496677902) (lf 3293521) (lf 3293521))) (node (node (lf 11068316686594672459788) (lf 9297969755648862617644) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13758980237) (lf 13690896460) (lf 13758980237) (lf 13758980237)) (node (lf 9224480056519836713138) (lf 138005219573878) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 112161125400616) (lf 972867689532129302) (lf 112161125400616) (lf 112161125400616)))) (node (node (node (lf 4764917767) (lf 963877534855512118) (lf 108862657576996) (lf 4764917767)) (node (lf 11437512784544503480342) (lf 7896125293534955274286) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761941) (lf 1130494775062216712) (lf 761941) (lf 761941)) (node (lf 2056427) (lf 82472499068936) (lf 2056427) (lf 2056427))) (node (node (lf 696341) (lf 138549404860500) (lf 107764488208452) (lf 696341)) (node (lf 8389107757) (lf 9371909858729212428340) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 1044920335231418382) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 891813890684928012) (lf 3211559) (lf 3211559))) (node (node (lf 810742502000967812) (lf 1117002666804314152) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736550504384708614) (lf 123158187999296) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980517037) (lf 891803996086911014) (lf 16980517037) (lf 16980517037)) (node (lf 3514795) (lf 7231862348601457147924) (lf 3514795) (lf 3514795))) (node (node (lf 61026049777679) (lf 9298023798844391161900) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 9150593979034708475980) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461493) (lf 13154607172) (lf 139104664461493) (lf 139104664461493)) (node (lf 810742501865848876) (lf 1071939182068629526) (lf 810742501865848876) (lf 810742501865848876))))) (node (node (node (node (lf 1204357) (lf 878307492130979886) (lf 118757322784790) (lf 1204357)) (node (lf 62125695672361) (lf 139649520484396) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804116066455) (lf 136355548954736) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672215) (lf 138004279394384) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1006739467) (lf 1135012667535679552) (lf 1044936279760633894) (lf 1006739467)) (node (lf 9076653868811560468630) (lf 9371954891426951331886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818524) (lf 16845438984) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227907) (lf 118759604944904) (lf 3227907) (lf 3227907))) (node (node (lf 100065692762246) (lf 1144052852273938499) (lf 15570763880) (lf 100065692762246)) (node (lf 12953575607) (lf 9371846809433940754486) (lf 12953575607) (lf 12953575607)) (node (lf 16040911015) (lf 10403086356) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 82472901722126) (lf 3359031) (lf 3359031))) (node (node (lf 26940786663461) (lf 138546787287080) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 9298276011418640646208) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503584177088541540398) (lf 108862053597232) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3449251) (lf 1071957876316946452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 864790095440904244) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 7379508373079091216430) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778333) (lf 1144046255204073556) (lf 778333) (lf 778333)) (node (lf 2039929) (lf 1769595) (lf 2039929) (lf 2039929))) (node (node (lf 13758734477) (lf 13691805772) (lf 107764488110128) (lf 13758734477)) (node (lf 1007679) (lf 9371810779537410097204) (lf 1007679) (lf 1007679)) (node (lf 1990885) (lf 85221547048972) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 1044953869933412360) (lf 3178765) (lf 3178765))) (node (node (lf 156136825651212) (lf 95663149137960) (lf 127556503011396) (lf 156136825651212)) (node (lf 565315) (lf 1008906378532257846) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 1098963531296833558) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195205) (lf 1044913185855242254) (lf 3195205) (lf 3195205))) (node (node (lf 15772000427) (lf 8264925065921484406828) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 1117002666804412488) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 108864000450630) (lf 62129856913457) (lf 62129856913457)) (node (lf 3506559) (lf 9932767252) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221666949) (lf 1135006073083625524) (lf 1071957877390688292) (lf 13221666949)) (node (lf 134702322458773) (lf 9150449847353957941294) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 9372081019704308629600) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 16510050422) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1543675923) (lf 15033983072) (lf 13288128560) (lf 1543675923)) (node (lf 2056363) (lf 138550545711156) (lf 2056363) (lf 2056363)) (node (lf 7047258181) (lf 747682759824424974) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 828744804203675660) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 1135007169977434152) (lf 1108013059601662032) (lf 1400995)) (node (lf 125907840344261) (lf 109964048269376) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925291) (lf 1044925283906158628) (lf 1925291) (lf 1925291)) (node (lf 3424597) (lf 6124994653782087483412) (lf 3424597) (lf 3424597))) (node (node (lf 11611185293) (lf 819749695819005996) (lf 11611185293) (lf 11611185293)) (node (lf 53331750395977) (lf 136353133035596) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867061) (lf 107762542051396) (lf 68727597867061) (lf 68727597867061)) (node (lf 13086916648) (lf 747680004737122326) (lf 13086916648) (lf 13086916648)))) (node (node (node (lf 11208302727) (lf 1135007169977540662) (lf 1098997067341004836) (lf 11208302727)) (node (lf 105015777091751) (lf 123156980039726) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 138001058430984) (lf 15101305037) (lf 15101305037)) (node (lf 16980549821) (lf 8560027915313891016712) (lf 16980549821) (lf 16980549821))) (node (node (lf 10000416900) (lf 139651063988308) (lf 1107993272821661764) (lf 10000416900)) (node (lf 16980123837) (lf 9371954894725486215220) (lf 16980123837) (lf 16980123837)) (node (lf 7449944167) (lf 698140415546802196) (lf 7449944167) (lf 7449944167)) (node (lf 3457321) (lf 108861046964236) (lf 3457321) (lf 3457321))) (node (node (lf 8412526040113556504708) (lf 112155823800360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 139650862661696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369609389) (lf 118758397141030) (lf 15369609389) (lf 15369609389)) (node (lf 3178857) (lf 747678905225494548) (lf 3178857) (lf 3178857))) (node (node (lf 131403384971431) (lf 900814489111822380) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879316) (lf 9372081008709192351820) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1117027414004498612) (lf 138001997496390) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 900827139401121836) (lf 891813891356016662) (lf 900827139401121836) (lf 900827139401121836))))) (node (node (node (node (lf 1204359) (lf 11677319203) (lf 1044953870872936470) (lf 1204359)) (node (lf 11216124835161333678124) (lf 8265105209906579554348) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9076770979996205891734) (lf 139654620758136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775308983) (lf 138005084799056) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 13624270987) (lf 918844288233209928) (lf 107763280150566) (lf 13624270987)) (node (lf 136902151184565) (lf 100067638165556) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101321433) (lf 1130484879725854732) (lf 15101321433) (lf 15101321433)) (node (lf 3350935) (lf 7305793433487435923464) (lf 3350935) (lf 3350935))) (node (node (lf 117659959222406) (lf 900814488306286632) (lf 891820483728162884) (lf 117659959222406)) (node (lf 17114325175) (lf 8265060179407863906358) (lf 17114325175) (lf 17114325175)) (node (lf 9076870068535266164902) (lf 1130494776001740822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391803) (lf 7231862345302922264590) (lf 3391803) (lf 3391803))) (node (node (lf 57727649128487) (lf 1144031961552699432) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502125705) (lf 7896125307828606435400) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192058031) (lf 14496784432) (lf 132507192058031) (lf 132507192058031)) (node (lf 3375485) (lf 882786896194338836) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630618117) (lf 12080021539) (lf 101166076002340) (lf 4630618117)) (node (lf 11363464594523139899412) (lf 8855247898978539700270) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1007711) (lf 9150593984532266614870) (lf 1007711) (lf 1007711)) (node (lf 206716307161192) (lf 1099005862830047336) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3154239499) (lf 963882483530252364) (lf 127555697705008) (lf 3154239499)) (node (lf 1548467) (lf 8265042163909842763828) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 1130531059214909452) (lf 1990887) (lf 1990887)) (node (lf 3211535) (lf 134149546344456) (lf 3211535) (lf 3211535))) (node (node (lf 157236471513110) (lf 1135002771930857512) (lf 1107994367903793222) (lf 157236471513110)) (node (lf 1614019) (lf 9150548930943806783542) (lf 1614019) (lf 1614019)) (node (lf 136904835899593) (lf 16845553686) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162439) (lf 1044936278150021134) (lf 3162439) (lf 3162439))) (node (node (lf 1417261) (lf 9371729710346070769708) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 8855401035659521736776) (lf 15772246155) (lf 15772246155)) (node (lf 16175194345) (lf 14497022107) (lf 16175194345) (lf 16175194345)) (node (lf 107213926793256) (lf 9003056024455457079316) (lf 107213926793256) (lf 107213926793256)))) (node (node (node (lf 1006706695) (lf 864791194952532022) (lf 972885282657959972) (lf 1006706695)) (node (lf 9002839869819446395028) (lf 900815588623450158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956932425629850) (lf 10402881584) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121530463204868280) (lf 6124985639985762959368) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013723795) (lf 16913031292) (lf 127557845188656) (lf 12013723795)) (node (lf 4362575925) (lf 1080962874132299828) (lf 4362575925) (lf 4362575925)) (node (lf 6778560549) (lf 101165472792590) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 738667307924226060) (lf 3440927) (lf 3440927))) (node (node (lf 24741763391493) (lf 963875879145439272) (lf 16509747280) (lf 24741763391493)) (node (lf 8412634141899923931268) (lf 9150485886046581620800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175161517) (lf 11007123492) (lf 16175161517) (lf 16175161517)) (node (lf 3490135) (lf 7305586274501646270484) (lf 3490135) (lf 3490135))) (node (node (lf 26941189349391) (lf 9150404810258172526636) (lf 26941189349391) (lf 26941189349391)) (node (lf 1513262256791060552) (lf 1008918473160163404) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 112434676557187077582389300) (lf 1044942876092203076) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 131954482479144) (lf 8781397859094644441110) (lf 131954482479144) (lf 131954482479144)))) (node (node (node (lf 13355835527) (lf 900825489529700416) (lf 9076843009546522525732) (lf 13355835527)) (node (lf 135802102669479) (lf 139649654702126) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338135) (lf 1130512367248523272) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902398014) (lf 7305658325498614562824) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12080816260) (lf 1135024766928781398) (lf 1044943977549987910) (lf 12080816260)) (node (lf 1135012671898681516) (lf 7379562420672666271798) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7986864231) (lf 1130494775867523092) (lf 7986864231) (lf 7986864231)) (node (lf 3359023) (lf 127552744914956) (lf 3359023) (lf 3359023))) (node (node (lf 88858040197222780681601030) (lf 1135019264605519912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 1116998268757901376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992568731861164) (lf 1071947981182058534) (lf 1080992568731861164) (lf 1080992568731861164)) (node (lf 3342697) (lf 101165002260500) (lf 3342697) (lf 3342697))) (node (node (lf 1071961176664260774) (lf 9298059827641410191404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426780905495) (lf 16643981396) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440377399) (lf 1130531063107223622) (lf 66528440377399) (lf 66528440377399)) (node (lf 963877534184423468) (lf 1071957876451164182) (lf 963877534184423468) (lf 963877534184423468))))) (node (node (node (node (lf 1335435) (lf 1080971124630487086) (lf 8781695096670051434518) (lf 1335435)) (node (lf 3691405331) (lf 8855446056262632734764) (lf 3691405331) (lf 3691405331)) (node (lf 136904298930391) (lf 1117010363385823316) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204310323383) (lf 2056272) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3020005381) (lf 963880282359513160) (lf 1044926379995037734) (lf 3020005381)) (node (lf 136352328261814) (lf 9297978767246163886132) (lf 136352328261814) (lf 136352328261814)) (node (lf 876645) (lf 1130494775330652172) (lf 876645) (lf 876645)) (node (lf 3514795) (lf 107761266884616) (lf 3514795) (lf 3514795))) (node (node (lf 18790662164) (lf 1008900880973791272) (lf 108864805060676) (lf 18790662164)) (node (lf 1441187619047702576) (lf 12214501430) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 62129453998121) (lf 882790749182656534) (lf 62129453998121) (lf 62129453998121)) (node (lf 3350935) (lf 9002749776382260445198) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 1144037459110920232) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 13422461000) (lf 128106595131529) (lf 128106595131529)) (node (lf 1144046262788374758) (lf 130852286480432) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3473789) (lf 891794095449096212) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9463472261) (lf 107214463991860) (lf 1044925280483147812) (lf 9463472261)) (node (lf 101716973740197) (lf 819750795330633774) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810635) (lf 9372026971011221946454) (lf 1810635) (lf 1810635)) (node (lf 136905775554745) (lf 1099009161364930670) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222791) (lf 1135019269370642508) (lf 891820483057057840) (lf 11745222791)) (node (lf 1564851) (lf 112162266251316) (lf 1564851) (lf 1564851)) (node (lf 1925315) (lf 1130537656284774412) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 5534689831825006821388) (lf 3408153) (lf 3408153))) (node (node (lf 1835200) (lf 1008905279020367912) (lf 1108004268877463622) (lf 1835200)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 137999715532836) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342663) (lf 108861181181966) (lf 3342663) (lf 3342663))) (node (node (lf 11068316686594672508964) (lf 810742496564248620) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 51132727140421) (lf 9298239987019668127816) (lf 51132727140421) (lf 51132727140421)) (node (lf 16443662547) (lf 130854233006190) (lf 16443662547) (lf 16443662547)) (node (lf 100066497314856) (lf 738672805482364950) (lf 100066497314856) (lf 100066497314856)))) (node (node (node (lf 1543626759) (lf 13087719478) (lf 107763145932836) (lf 1543626759)) (node (lf 65424633159703) (lf 9298059828740921819182) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 1130485978969063432) (lf 8389402717) (lf 8389402717)) (node (lf 1007723) (lf 666607517010395144) (lf 1007723) (lf 1007723))) (node (node (lf 172051) (lf 117660831105108) (lf 15570108464) (lf 172051)) (node (lf 4094074925) (lf 8265105214304626065460) (lf 4094074925) (lf 4094074925)) (node (lf 15638241445) (lf 1130512367651176462) (lf 15638241445) (lf 15638241445)) (node (lf 3227941) (lf 972867688861040652) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414891845003001860) (lf 13422362664) (lf 15973679214) (lf 88255274414891845003001860)) (node (lf 12027736550504451858498) (lf 8855355995265201438784) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16980517093) (lf 101166211096614) (lf 16980517093) (lf 16980517093)) (node (lf 3318163) (lf 82473304375316) (lf 3318163) (lf 3318163))) (node (node (lf 61026184060943) (lf 864785692092792876) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396716473473078755400) (lf 8265105227498765598796) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104664576181) (lf 1098986071620747332) (lf 139104664576181) (lf 139104664576181)) (node (lf 138551552344104) (lf 891795194289455126) (lf 138551552344104) (lf 138551552344104)))) (node (node (node (lf 7305658333200028598407) (lf 105564055699520) (lf 891803990382477350) (lf 7305658333200028598407)) (node (lf 105015642742935) (lf 1144009971320127534) (lf 105015642742935) (lf 105015642742935)) (node (lf 778327) (lf 138003205914632) (lf 778327) (lf 778327)) (node (lf 1148555360443678942) (lf 91268592222216) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 450583) (lf 1117024659922944112) (lf 127555697705040) (lf 450583)) (node (lf 532543) (lf 7896071254737473241142) (lf 532543) (lf 532543)) (node (lf 7986798631) (lf 891797948303196180) (lf 7986798631) (lf 7986798631)) (node (lf 3178801) (lf 828743704826249230) (lf 3178801) (lf 3178801))) (node (node (lf 100617059360903) (lf 15033172008) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 8855401031261475225664) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1107976778201088038) (lf 1957999) (lf 1957999)) (node (lf 3309935) (lf 1071938082557001748) (lf 3309935) (lf 3309935))) (node (node (lf 8781505959233624260750) (lf 7896125292435443646508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415315) (lf 131955757547606) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440148023) (lf 1107994370387132486) (lf 66528440148023) (lf 66528440148023)) (node (lf 1135001675037114412) (lf 882787995705966614) (lf 1135001675037114412) (lf 1135001675037114412)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878300895061114926) (lf 972886381230080022) (lf 77978150488493595035746308)) (node (lf 62125695688745) (lf 131952938975276) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441649815) (lf 136354475212896) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775538391) (lf 14496784464) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 13490004103) (lf 1080971125838446656) (lf 882806693175001126) (lf 13490004103)) (node (lf 9076653869361651925142) (lf 9371909855430677545006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139653010940118) (lf 1130537656016338952) (lf 139653010940118) (lf 139653010940118)) (node (lf 3162371) (lf 882806691161735176) (lf 3162371) (lf 3162371))) (node (node (lf 5838921751) (lf 1135043458626453624) (lf 135254427238518) (lf 5838921751)) (node (lf 516143) (lf 7896107283534492270646) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 1071941933398343700) (lf 15638257831) (lf 15638257831)) (node (lf 3424565) (lf 828744804337893390) (lf 3424565) (lf 3424565))) (node (node (lf 1035923583015338118) (lf 117653516222504) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 9150666030031676768320) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584177088541573222) (lf 16845832240) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3277175) (lf 101165002522644) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1089541) (lf 1144021519413788718) (lf 747687701318516772) (lf 1089541)) (node (lf 12282388627) (lf 9372062976718496792620) (lf 12282388627) (lf 12282388627)) (node (lf 136354006221000) (lf 1135030259721961556) (lf 136354006221000) (lf 136354006221000)) (node (lf 9150697582724241866934) (lf 138005085618292) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13758472331) (lf 1135017070347386952) (lf 14496874534) (lf 13758472331)) (node (lf 1007677) (lf 8265006135112823734324) (lf 1007677) (lf 1007677)) (node (lf 106994141370981130044981282) (lf 882790748511567884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 118756383260680) (lf 3227913) (lf 3227913))) (node (node (lf 156134677839884) (lf 900815587817930792) (lf 1044953873959944260) (lf 156134677839884)) (node (lf 12953575609) (lf 138550679928886) (lf 12953575609) (lf 12953575609)) (node (lf 108807751488355205487591464) (lf 1044920335768289302) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522881) (lf 91268994875406) (lf 3522881) (lf 3522881))) (node (node (lf 7181033515) (lf 6715398563727063498796) (lf 7181033515) (lf 7181033515)) (node (lf 8560262138234951729288) (lf 963880277192114248) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1144045712696983726) (lf 2056240) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3408255) (lf 1044916484390387732) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074117765) (lf 1008905283517022260) (lf 891813892295540772) (lf 11074117765)) (node (lf 101716973625493) (lf 105564793733166) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056415) (lf 9372026976508780085344) (lf 2056415) (lf 2056415)) (node (lf 136905641238713) (lf 1130538762775740532) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1155209) (lf 14362001443) (lf 108857020432432) (lf 1155209)) (node (lf 1466523) (lf 117659824472116) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 698140415144149006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 81373255860236) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 963870381587218472) (lf 130856380121168) (lf 417827)) (node (lf 97926681079912863791333380) (lf 9372026953419035902006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13355992209000575352874) (lf 891802896575283236) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3342673) (lf 127552879132686) (lf 3342673) (lf 3342673))) (node (node (lf 11611234469) (lf 9371756731943835041836) (lf 11611234469) (lf 11611234469)) (node (lf 14832738501) (lf 117661435084876) (lf 14832738501) (lf 14832738501)) (node (lf 2007157) (lf 2056376) (lf 2007157) (lf 2007157)) (node (lf 112163272884264) (lf 8560027923010472411158) (lf 112163272884264) (lf 112163272884264)))) (node (node (node (lf 4765048839) (lf 1008906383028650038) (lf 11006509092) (lf 4765048839)) (node (lf 101717107957927) (lf 8265060175009817395246) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369933) (lf 85221278351368) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 738665108900970504) (lf 2072701) (lf 2072701))) (node (node (lf 5704687637) (lf 138551552344148) (lf 118760410644548) (lf 5704687637)) (node (lf 1024061) (lf 8855446060660679245876) (lf 1024061) (lf 1024061)) (node (lf 16443547813) (lf 1071941932995690510) (lf 16443547813) (lf 16443547813)) (node (lf 3227943) (lf 1044936278015803404) (lf 3227943) (lf 3227943))) (node (node (lf 1026919682631049378) (lf 1135017065582231592) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023060679) (lf 131954281152576) (lf 127008023060679) (lf 127008023060679)) (node (lf 16174915757) (lf 1130512369261789222) (lf 16174915757) (lf 16174915757)) (node (lf 3539297) (lf 7305649324896429572116) (lf 3539297) (lf 3539297))) (node (node (lf 91276186993368266130636814) (lf 9371810775139363586092) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1089988771729391762) (lf 9298167931624653324364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 13154345028) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 819749701120606252) (lf 1107967979624464406) (lf 819749701120606252) (lf 819749701120606252))))) (node (node (node (node (lf 1335429) (lf 900815593925050414) (lf 1044917583902015510) (lf 1335429)) (node (lf 62126769446957) (lf 1008900880974118956) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571270) (lf 138554572243056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672183) (lf 130852286480464) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11476770955) (lf 1144019869408149568) (lf 1071957877524906022) (lf 11476770955)) (node (lf 106115288719541) (lf 9372062977818008420398) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457348688) (lf 698136016963354636) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293443) (lf 1044936277747367944) (lf 3293443) (lf 3293443))) (node (node (lf 117657878806662) (lf 1144052856904466556) (lf 15973417070) (lf 117657878806662)) (node (lf 12953575599) (lf 112162400469046) (lf 12953575599) (lf 12953575599)) (node (lf 16577781959) (lf 16845537300) (lf 16577781959) (lf 16577781959)) (node (lf 3408183) (lf 6125057700878335901710) (lf 3408183) (lf 3408183))) (node (node (lf 22542605918217) (lf 139646433132584) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 9372081002112122585152) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203907735787) (lf 138001997414448) (lf 140203907735787) (lf 140203907735787)) (node (lf 3539321) (lf 1098979474081218580) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630585349) (lf 900818892459933748) (lf 972868789983297572) (lf 4630585349)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 761939) (lf 1144050653250650196) (lf 761939) (lf 761939)) (node (lf 66528440393833) (lf 2056408) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 112711552835717) (lf 112155823800355) (lf 108863999754288) (lf 112711552835717)) (node (lf 417835) (lf 7527172400960118521908) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 118757658820620) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 14496628744) (lf 3195149) (lf 3195149))) (node (node (lf 1279072875734794252) (lf 963865983540641832) (lf 135253084520516) (lf 1279072875734794252)) (node (lf 581699) (lf 1135007169977679926) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 1107970730551590934) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227973) (lf 1107963581577953294) (lf 3227973) (lf 3227973))) (node (node (lf 11745452171) (lf 8855220876281263800364) (lf 11745452171) (lf 11745452171)) (node (lf 7181279307) (lf 1135017065582329928) (lf 7181279307) (lf 7181279307)) (node (lf 62129856716849) (lf 138001998348358) (lf 62129856716849) (lf 62129856716849)) (node (lf 3539327) (lf 1044953870738718740) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221798021) (lf 1135006070465912884) (lf 1098979475154960420) (lf 13221798021)) (node (lf 6936804533563976614036) (lf 9371810776238875213870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 9298276037806919712880) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933496) (lf 16846340214) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10109185075051545919507) (lf 16107724912) (lf 14496170032) (lf 10109185075051545919507)) (node (lf 2056347) (lf 139650057355316) (lf 2056347) (lf 2056347)) (node (lf 7047258149) (lf 1130494775464869902) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 972859992279531532) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 900825483422728232) (lf 15570108496) (lf 1466531)) (node (lf 112713432342661) (lf 7896107289032050409536) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943819) (lf 1071946881670430756) (lf 16040943819) (lf 16040943819)) (node (lf 3539285) (lf 675621311187435540) (lf 3539285) (lf 3539285))) (node (node (lf 846771849111306380) (lf 7896026213243641315372) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843418185) (lf 138552156323916) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528305913909) (lf 138001863278660) (lf 66528305913909) (lf 66528305913909)) (node (lf 117658683621416) (lf 828753600967917590) (lf 117658683621416) (lf 117658683621416)))) (node (node (node (lf 13355786375) (lf 1135014320695902262) (lf 1108004266595762212) (lf 13355786375)) (node (lf 105015777091735) (lf 131953073193006) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980386013) (lf 882790748243132424) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 90169080578056) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12080816274) (lf 1080981571400237142) (lf 13154844740) (lf 12080816274)) (node (lf 12685058221) (lf 9298239976024551850036) (lf 12685058221) (lf 12685058221)) (node (lf 7986815079) (lf 675621316220600340) (lf 7986815079) (lf 7986815079)) (node (lf 3375405) (lf 9395896332) (lf 3375405) (lf 3375405))) (node (node (lf 1368103) (lf 963882476215304232) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 963875879145603136) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16980222125) (lf 138003206160422) (lf 16980222125) (lf 16980222125)) (node (lf 3211625) (lf 828753600833699860) (lf 3211625) (lf 3211625))) (node (node (lf 131404458746023) (lf 7896107278036934131756) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308434414017740820) (lf 14362001492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1135041812513980596) (lf 118760544624710) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 13087637548) (lf 101165136740374) (lf 13087637548) (lf 13087637548))))) (node (node (node (node (lf 1335431) (lf 13087653934) (lf 1071975468637208598) (lf 1335431)) (node (lf 11216124835161333678120) (lf 9150548925446248644652) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798002144061472918) (lf 139654889193596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421719) (lf 135250333057104) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7453250302387237781643) (lf 13423370312) (lf 972886382303821862) (lf 7453250302387237781643)) (node (lf 105565532897460) (lf 819754093865517108) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305049) (lf 698140415009931276) (lf 15101305049) (lf 15101305049)) (node (lf 3416479) (lf 882780299124572168) (lf 3416479) (lf 3416479))) (node (node (lf 1543675913) (lf 918828887084204072) (lf 972886384317087812) (lf 1543675913)) (node (lf 17114325167) (lf 8855355989767643299894) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 85222217875478) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 7305649321597894688782) (lf 3473723) (lf 3473723))) (node (node (lf 57727112241161) (lf 1080987063388209192) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 8855355999663247949896) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203907735727) (lf 16846094384) (lf 140203907735727) (lf 140203907735727)) (node (lf 3391869) (lf 972885281584218132) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483200005) (lf 12080930868) (lf 882795691481890852) (lf 2483200005)) (node (lf 11363716799950764785700) (lf 9371756733043346669614) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12765696389844770111562) (lf 9298167937122211463254) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 206716307144808) (lf 1108013062084804712) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 3154239495) (lf 1080976071694614604) (lf 130854232637488) (lf 3154239495)) (node (lf 1548459) (lf 8855337974269622157364) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 1071941932861472780) (lf 1892547) (lf 1892547)) (node (lf 3244303) (lf 135249057988616) (lf 3244303) (lf 3244303))) (node (node (lf 157236471513102) (lf 1144009971319816232) (lf 13288210502) (lf 157236471513102)) (node (lf 1630403) (lf 9298122883533751631926) (lf 1630403) (lf 1630403)) (node (lf 136905372803273) (lf 747687708499165220) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211591) (lf 1071957875914293262) (lf 3211591) (lf 3211591))) (node (node (lf 26941055131685) (lf 6715425585324827770924) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053954476615417994) (lf 9150593976835685220424) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175186152) (lf 16846094520) (lf 16175186152) (lf 16175186152)) (node (lf 95668450738216) (lf 127553281785876) (lf 95668450738216) (lf 95668450738216)))) (node (node (node (lf 1543577607) (lf 878307492667850806) (lf 8560172045895129923620) (lf 1543577607)) (node (lf 9002857884217955877012) (lf 7896107279136445759534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 1130480481410842632) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 666607514862911496) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 17047249022) (lf 130856380121136) (lf 14161207443)) (node (lf 4362575917) (lf 1116991671688134708) (lf 4362575917) (lf 4362575917)) (node (lf 1908965) (lf 138001058480142) (lf 1908965) (lf 1908965)) (node (lf 3490079) (lf 828752500785184780) (lf 3490079) (lf 3490079))) (node (node (lf 55528357437477) (lf 1116998268757737512) (lf 1071984269159415912) (lf 55528357437477)) (node (lf 1026930679425286276) (lf 9371846814931498893376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980467917) (lf 16845668388) (lf 16980467917) (lf 16980467917)) (node (lf 3359067) (lf 675621313334919188) (lf 3359067) (lf 3359067))) (node (node (lf 34637904994343) (lf 9297978762848117375020) (lf 34637904994343) (lf 34637904994343)) (node (lf 1513271052884082760) (lf 1080976068271833164) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 112434528969722038816768052) (lf 1130531062973005892) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 136350381572136) (lf 9076545764274534137878) (lf 136350381572136) (lf 136350381572136)))) (node (node (node (lf 11208417415) (lf 12886237248) (lf 127554355527716) (lf 11208417415)) (node (lf 135802102669463) (lf 1008901980485746734) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523620447) (lf 85221278613512) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544365527102) (lf 747672310303211528) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1237015) (lf 1144031966183538774) (lf 1071965575314260038) (lf 1237015)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 85222083657748) (lf 7449927751) (lf 7449927751)) (node (lf 3408175) (lf 5534689832924518449166) (lf 3408175) (lf 3408175))) (node (node (lf 88859811084653856798556166) (lf 1144026463994478632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1135012667535818816) (lf 1646665) (lf 1646665)) (node (lf 1135039063197843628) (lf 1130534359494672422) (lf 1135039063197843628) (lf 1135039063197843628)) (node (lf 3359083) (lf 891794094777827348) (lf 3359083) (lf 3359083))) (node (node (lf 1071952929991475342) (lf 9371846803936382615596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12617996332616565440534) (lf 16912449620) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69827109511255) (lf 1071965573368102982) (lf 69827109511255) (lf 69827109511255)) (node (lf 1008900885470511148) (lf 1107986673470193686) (lf 1008900885470511148) (lf 1008900885470511148))))) (node (node (node (node (lf 1597579) (lf 1116988376039227438) (lf 127553416003606) (lf 1597579)) (node (lf 7717969971) (lf 9150593961442522431532) (lf 7717969971) (lf 7717969971)) (node (lf 136903762043081) (lf 1135024762163740756) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204310192311) (lf 127557845606504) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5167489029) (lf 963880284506996808) (lf 11140726822) (lf 5167489029)) (node (lf 136352328261812) (lf 9371765743541136310324) (lf 136352328261812) (lf 136352328261812)) (node (lf 827427) (lf 85221546786828) (lf 827427) (lf 827427)) (node (lf 3547567) (lf 891787498379329544) (lf 3547567) (lf 3547567))) (node (node (lf 18790662152) (lf 1135001672419213352) (lf 118760409792580) (lf 18790662152)) (node (lf 175926223028284) (lf 117659958689846) (lf 175926223028284) (lf 175926223028284)) (node (lf 108807751488355205487820872) (lf 891797948437413910) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375425) (lf 9076536752677232869390) (lf 3375425) (lf 3375425))) (node (node (lf 57727649128457) (lf 1117024657037197352) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906121) (lf 117661166649416) (lf 128107668906121) (lf 128107668906121)) (node (lf 9372026984762366017710) (lf 138004682096688) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3506557) (lf 972886381095862292) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10000343173) (lf 963869287243235380) (lf 1071946878650023972) (lf 10000343173)) (node (lf 134702591025331) (lf 7896026214343152943150) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056413) (lf 9372062999808240975958) (lf 2056413) (lf 2056413)) (node (lf 136905775456473) (lf 1108016360619688046) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 95667109314694) (lf 1144026466477916236) (lf 107757508788272) (lf 95667109314694)) (node (lf 1564843) (lf 918833285667848244) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 1107970729880502284) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 6051198665889813790732) (lf 3424537) (lf 3424537))) (node (node (lf 1335331) (lf 1116991671687872552) (lf 14497136710) (lf 1335331)) (node (lf 46734412161093) (lf 9298167919530025418806) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129425608) (lf 101166076878884) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178833) (lf 9530114062) (lf 3178833) (lf 3178833))) (node (node (lf 11068262641749675245580) (lf 7896017206044386557996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388872717) (lf 9372026963314640552008) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662515) (lf 138004682702958) (lf 16443662515) (lf 16443662515)) (node (lf 107214597963816) (lf 828752501456273430) (lf 107214597963816) (lf 107214597963816)))) (node (node (node (lf 2617368583) (lf 100066497560630) (lf 972886382169604132) (lf 2617368583)) (node (lf 11437260579116744491030) (lf 9371846805035894243374) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 794717) (lf 738675560167014408) (lf 794717) (lf 794717)) (node (lf 2072827) (lf 8559955857719852957704) (lf 2072827) (lf 2072827))) (node (node (lf 5704425491) (lf 123156241842260) (lf 15972810800) (lf 5704425491)) (node (lf 499765) (lf 8855401024664405458996) (lf 499765) (lf 499765)) (node (lf 2007269) (lf 85221681266702) (lf 2007269) (lf 2007269)) (node (lf 3309861) (lf 8560027917512914272268) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414894044026257412) (lf 109956800512040) (lf 130857453863016) (lf 88255274414894044026257412)) (node (lf 12027664485213765386246) (lf 9150503900445091135552) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16175112397) (lf 138001058676774) (lf 16175112397) (lf 16175112397)) (node (lf 3375457) (lf 6125057704176870785044) (lf 3375457) (lf 3375457))) (node (node (lf 25841409253391) (lf 7896071249239915102252) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167571) (lf 8855401037858544992332) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028069) (lf 1130537660042870852) (lf 139104933028069) (lf 139104933028069)) (node (lf 139648916504616) (lf 82468741185558) (lf 139648916504616) (lf 139648916504616)))) (node (node (node (lf 1122313) (lf 107215269298240) (lf 91264834207782) (lf 1122313)) (node (lf 135802505322663) (lf 8265105211006091182126) (lf 135802505322663) (lf 135802505322663)) (node (lf 1040479) (lf 1044920334828765192) (lf 1040479) (lf 1040479)) (node (lf 1148555360443678910) (lf 101164196954120) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 712727) (lf 1117024662070427760) (lf 130854232637520) (lf 712727)) (node (lf 8523358271) (lf 9298023804341949300790) (lf 8523358271) (lf 8523358271)) (node (lf 6912794663) (lf 1130512368053829652) (lf 6912794663) (lf 6912794663)) (node (lf 3211569) (lf 9002677718788222386190) (lf 3211569) (lf 3211569))) (node (node (lf 127005875364007) (lf 16107044904) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 9150548936441364922432) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856929839) (lf 1130538757541249062) (lf 62129856929839) (lf 62129856929839)) (node (lf 3457393) (lf 1098959680723877908) (lf 3457393) (lf 3457393))) (node (node (lf 26941189365801) (lf 8265060173910305767468) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311441748119) (lf 136353804124246) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975260759) (lf 1130538759688732742) (lf 69826975260759) (lf 69826975260759)) (node (lf 1135014320024813612) (lf 972885281718435862) (lf 1135014320024813612) (lf 1135014320024813612)))))))
set_option maxRecDepth 524288 in
private def p31956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ca913d2270dc54b4615b81f2a5830e7496052c7866a012496352cf881209dc08852798a0a0cdc1c99278a59b12dc25c8024a5970cbc12e928925524a6694c873aa5930cdc26b8049071e4b1e1e483548b7f1814263427f8b7e0b4213dc27b04fe0b42962c5b525711e2638e87888e63052c0c446918d221cc2961c505071e4b0626d853ea57f092c2f652a589b64a9295ec5490ae94aee13a8188a57315242d052b78b6a14042d0411387e6096c08952b58b6a473a952c33525494ace2da85a0a5631b1c36952af83620b42956c14309fa09740bc52ab8a0a0cdc1c98370a54b013495252a9828613fc0bc52a78a0e47ea952c39906ad4a8e0ec8176a543074405f529f8e764a640bb5175801200648ba529d80120054076529b8e5a1cda94cc75d0dd14a5e25d85a6a52b100c1ff8454a527488c3b6529183b605da915c4bb0bcd105e19b83912455105620a8443082d473603d91cca51f16ec27284c6a51b1394916528b866a45d2939c25d24e54a2627d83f506c54a1e3ae86a8a50b01ac045428b8a1e01bc1b9428985120af4145528389b2191429f528189b2191c29f527f80ba02340035273828649ca93ec1d10b4549ee37386b78f0a1ada93cc40706e549de0068009021949d6004810ea4e713cc031817886db16ec31e862684b30cdc1b6425584b20ad412a5271a2d204d28dcc07b237149be202836c822b10fc21c83150d01044608a8015022117c630791f48bd7052402381648af717c425685ea8aef15ec2558576a4db0aec1598682a4d71e74379c7810de52dde2e685cf16ed49a62788524a4cf13942f4427184e209ac168526586260a0a931c0d1021d498607f8bc68eeb1c743ba525f89c246a292ec0d101e1496e2a485788c5316ec2f646258c4a12d4314479785621e5c3ca52598296062e288818aa4af0c3c8e2471b8f5e0ac4394871aa4ab0984929c7a90e231e3438852518c4618841408410a49f09dc208524d829a06ac012523180b648c2925c4ff06c30cbc1b05249865e019c1b1524784420b42922c2b90596073a921c14b0a1a131a920c7270d4548fe06b83ff07cd1e8e1c087a2a47b143403681868db7021436d87930d4948ee3b887018f0a1c0291cc523246f05dc91ac7270ed91d163ae8744a44f1e4437e47a3a44e1e8c0425233a4461cfa918c32f06c2021439a87a38f221a8a3a4c7a30f4a1d22917c1a903e51d363c6874ca45b0cd41cd922b80860d5a914c4c70cc6170422a5227865e050c371873502f217f41b152258a0214ea3cbc7a50e251a5e3cb86970ec212323c5c2d9063d1a6634c878a868f0cb41a34ec5806600ec762435d865e0d72911c7910e69488622084530795056e0a0815aa43f07cc2d0521d8832109a90ac6632429486e19684cd070a0d1a90cc6b10db9485e2d081a905a148562de8454a427034407652118cc2121430f8680a41f19fc13a81faa41b0c0c07e8134a3db0bec8f6520b85ca19aa904c66106221a0a1fcc3f90ea61b52903c65f0cde16ec26f84c681df03bc00680f4a40b052402084e7049205aa345c04d06a51a26003868b0d110dd603c8374a4071984302868108861712900c48f0cee1afe8b3875e881b1e3435f4375866e10342878374a3ff0c5c34251fd89ba14f28fdc14b04e606228fcc5ad09da149a8fbc4cf02b547d618a867ea3e7141c0c451f184520b428f7c221050947b616d8320a3d7006c08751e98f221db2342c6610d09479e19a8149009e00928f2c4e1078e0d428f1c38f2365478627083c706b11e0e0d481ce8d231a443c14ce799d2339c22a51dfa3b21dba8eec4e9009e0d528edc75d0e6147663c986daa3af08bc14c51b38a0a4752370c04b049a03c234ac6950dc1025e09280968da346cc368436f866e0dba8eac33706e10e9e0a583a6a39b0cdc8e643a78312141c28983a6a3a711e450251c7a38e1b428e8c57d03f11a8635086d0a39f15242ce51cd8a260dc28e5c5110311035606a810ca393034408651c78f4a1d7a8e2c1a903f1470e19b8374a3830cdc2898374a37f052c289818a8d631e1435851bd8b76179a8ddc46d07951cb63c9872ca373144c0c447518f4a1d428dbc6c70ec11bc63cc86f08d431a843af848ea36b45c43b051b38f4a1e523aac7650ea91d4e34c8752a3631cc43ae86dea35f1c1c3c686c88cff198433f51ad8e5a1e4c3b751ab8b9a0b8433451a98a9215ca8d3c7070f1a1e6a2a1c1a903e915062a084a90a85469625a84bb0b39468e25484ab0b394686192879e8eff1424311469b8d361dfa8c2c2e32309467e8b38794a32f0b7c8cb519d829a053c168519b876611528ccc2b703e945de32c9176a32f196423585cd0cd146568be831ea3271c84363c7990d8d46468be831ca31f0bbc0e747058f321c128c6c339067611528c5c3df07f1462611e9180a30f0cdc285807906e14616235866aa30708848c0c1a905de0b428bfc46b025545f68b88720a2f70bec17c8a38a2f3086c130517788d619a28bac4e506ad45ce36c87278f221b8a2d2c69d0645168e2d184b30b491a7e34f87268df31e0437c46f58f4a1bd28b8c7990f2d45be38f916d8f4a1b428b5c13722d31eb436bc7650dad459e3d287a2a2cb0ad4142516386421a763d187a50e3d0c9634e86cc86470c941508322a2c3117c249c2d902551246249842d0921) (ReplayFast.packedGroup 6 0x4d54294934720ce4d4402e923925b24cb49b680c71f8a4ca481c808d03b2065405c86b70e720d941fa90750c86109a9b6d2d920ce4d1c9a8805d018e3f14994808d1e314b6627984ff20c148e6816837f20613f1676f837f1db53c660ec92388a53419c2948fc51e3114a62948043241701b40454fc5a0ce14a49a3904926aa482c7e284db00ba031c81d8edd011a4dac82f902f20de13fc0ec83f501724b641b2536b8a06190429f53698e7603fc1b252519f76017c7e18fc71f7a065492853679472041c52b5365a08e0de4822536394d6041c51d52ef8a0618e49775361844e03629afd04b2052065481a535d89360d1a003c6b7000d4d6e01a84f125464a6c1b15183806a4a8c2789182a6b33b247e38fc31f8213c4030803523064a8a8d5c7430e5d14a68d5806f0f3241541c290688a4f14a424d8526a6af16c44b1535580de0dba9a9c06f0f3135266a38d4908a94d467e3837f1f854b8698e8f0f25c2492c27f87390e7a1d0c0bc83d7040e05ea9a7c3bf068d4d3635a86b70e5a1ce49a5c34709360d829a4cf1706f23c529a3d285001a01ac0875039a0c240b40ca9038a68b3b4c1df902aa68746b49985341a46a4cc299fd045077e3b5a947d28f20c20e14829533da662133401c876f0e5a0d2299dc3b907ad4ce6991924aa66f13c41b0533580be07642798176a6671d143b95331899a148a997c50b06e54cb6825837f208d4cae78d837f1e2d4ca681c837f20794c9e78d83851e294c9627885b106c24c8e91983daa60f04ec21452e1a4964b2e94c92a8a2cb459419552a3877e486a94fc6550b76194a947c37f06f2415a944c06124a147e68fc924aa4f700c43445251a49613fc0ec91f8a47302e493d8176a41f16ac0f28a6ea417417c1bf9068a3f31cf40bc8176a3ef14340c351aba0be0de482a5185a5c205ea3d2c25b02211e8e28983728f3314141b9479389fa1e8a3c8c45f09191e3628892508f0f0c54907478589e648e23c0c4f323f11dee27b929e8eef0154983476b80b24a8a3b4c335251d1d9603392ca8ebb0cbc944475b828247da3acc6592415057e0a0815e82b305040ac415d828205721a2c32d06890d2e196834a82f7050c0bd4175828605d21b1c32f06c505de0a181768ce7196c33946798cb619e233ac65b0ce91ca632c91848e3b19648d546698cb219a21afc32f06bd0d9619783648cd7196433546778cb619da367c7290d9d1b0e39486c28e2f1d9438b46c18eca1b02349c71d0d251aae38e86aa8d1f1d74347473b8eba1cea376c7810dd91c1e3c687068e2b1e6438a468d8f321a32067c799019d151e3d28546886f1e9421b470d8f4a1c323abc77b0f0d1d0e3c287428d5f1e4c35746878f221a1a2a3c7770a8d129e3b584a68e331da425344378eae10da38bc75b086d1c563ac843685631c6415846b98e2e0ac2346c7150561033e35c80ce800f1a3400346878d0e001a347c68f000d1a4e3498006a64312ec2b9531f8a160962974c06125d14aa603392a8a47b052c91e523f867648fa925c067249549b6241926c9d8b00dc762468b866a1a2a8f2c33523c9478619a91e0a3fb141c8fe40d9824603622e2c6630b8906ce0a681b28cfb198433e46818cc21a02341c6610d05061e0a58186830b052c0c243b786720eda0b6c14902d905ae0a4816a82cf05240b34169829205a20c1c14b03050d4e19a835286b30cd41ac466f8cbe19ba1b9c33706e508b60a7822c87cf0cec1f34165829205928bbc2e722ed0d5619a835486a30cd41a851cb80ee472a953c077254d484618a9210a37f01ec8df51dd866a477298ec06100ce3c3a98dc2c5057e0a12359c6b30e554c661c891d4a62f010c1c8808aa62b01bc8ea5239832a48e2989c06f258f142c8ea428b872a0cdc202828aa3d315242b85183a5360d82089c4f1022647a4934473589c24b1a375c31323051b3636682b10eca1c620c4c06d029648f428681ed03de0622371c06d257505e638e86ea8227050c19786e30e6a05e408983628313062491bc26705a147e60ca814323f2076c91b52398286076c2d69238a623010c1cd9284a397052c14091caa5274a4c291530f84ea190c14e4245829609d4288818481eb091407a52bb82964aea937c50f24dd1d2e3cc874aa57f18f495f530da3260c6a1b6c51104ea0db21a4c32d06914c2e3248426a613050c0bc529f82864ba40f2929e831701dc0a58281031546e60a591b8a523050c94851b984e646e2983c4f325454c1603a91c2a607133427685ad0a454afe2dd84e5257d4aee28892baa6031dcc354c75d0d52021297fc07b23814bf68d692688eeb1aac3ba8522a5f71dd4355527980f249e21b8c505066e0ddc1b8520188ee480297cd2d70a794bde021808a8baf13441f485d68d671e4435947798f0a1de297ad22704254bce01f808a8e271e9438982b0a4ff0334018927ea547050c0c992a2a5e3021427f832f0d561aa438e875d0e7a1ba41b1810125514bbe2dd8620a5db4b6c97452eb89ae15242da8574a5d313dc1b052e789761682972c3370a0a0e5c1b852e3829646e2970d27b01711e2630187890dd547ce0a591f2a5bf0bac0e7527f89fe019c0a1832f03b249fc349868f0e3a1d7439e86e906c6041c0bd4357866a0d5a96ec36125b702e496cc6b70e714b5e25585a0a5ab140c29d52d3858a)) (q (ReplayFast.packedGroup 6 0x13e4948458d89ba162e123816a8943162c250858ca5b701e48d952d987724a8e26a8346a53713549a7529389ee00a4918527b84420a1a931c7330d560212928c049247b136c1ab523b810a47e69208176a30713dc91850758a0a192c1c9853ea0e7192c29d506f8a26061a836c5b106fe148a356c6870d5a028a835d29306c1418e01981bb02b5417e1cf80412509416e273816aa0b308841898286a0ab084c91d8526a09f10e4209502b8082022a7e0c4a902d13c860ca81d9124d3c6e26e81689dbf47643b785229dbb1cc40c3816b0dd605a276ac4e902d53b4e27481689a8b01bc972489b808205921a5c4f306951e96279819702ed1ade27f806703b647e235ac4cd25fa461224fc1f123ed06269a19184820b08bc07740f58bb2131a05ccf210f4a02e403680c70a0e061c0e88105073a0e7c1bb906701ea018482a8edd011a0efc01a889a81eb02e4082839720c902e63d2810506ee3b4c030902b0dc6031c07a90751dbe13ec04683610e721adc05c81d1247a41cc0ee903c81eb419c7698061020a0ddc278836124461db439c87790e861adc39b902b0f4a031c1ad8f1d1f820e6c9ac8ed507b6122495180f50a3e18b421240f589e2031c24e849f099a3c6c6a28d430d6a41640c4803f01e93b560638ed49f8301841bb84f106c21ce435b80c720763b740468fc3017241ac0e8923c9dab16c47e08ed5247a02340e880b8a0830c34195503f806a0efc8165037891a1c543b0502d87ae1d0439f872d24464d2a815d067020a0ddc7699049073641dc03084f106c21ce43a1902b07ae031c99f502b8b6240d27e1c06125d2077496d4fc18b6216ac81f4f678442093a7b2c511030d3b4e0828ed3072a4192769ced320bd06c60d884c69e3f137c32a4f1d84e6044278dc1dd0b113c5625985709da71e9403691c0811f023c0d947a59e4240cc7698061020a0ddc925873d02f213fc78a81d902f603f47698061020a0ddc925873d02f213fc78a81d90e721adc05c808d0f4a4b6278aced3020a0ddc78a8fbd1e360e7481b80c724961cdc0a18061065e3b54046803501f21a2278dc10506ee3b4c925873d02f213fc030835b208607640bd87a501fa494278ad24b0e6e050c030832f00d6031c76a808d24c6043c7b080cb24f53b4e082837720ce3c54813902d072e0e4481880c7205616c49a28ed31e330f5c78bd1ab23093c56082906500be0e541cb80c71dba41a481d808d09e6065478c4f01891204f277cd1a324491e963d2817a9db7140426b85b50a753b6626b853a8d6b1cb4030832f1eca3b64066808d0d6a1a2231cc4d90a0618e429d4eb9862a0b4235ad18500623d92359d1a50c5514a627083588853142c8e1434ba66a16c49a04105a0ce4d1c294810500da1e8c2148f011e2e01940458027008600f401f8f151d723be41df86b31e36141c76d92831e263c7437184d107d23c7c1a5929b0eb91ace032935b07ea3c7c95d8f128853419c9a38529020a01b43d184290116009c021803d0a0e061c0e88fc1007e1ad476d9283265a01740e89067208a3b5c99f8f63209e02341f480b90d660d1276dc50720aa412437192811ed241bc83683f507d22e9a35ac05d20a63b6c7b39047011a4ca494080b920c61ad41f484d10e5a0d2a7e0cfc31f823b24030808d077e226e9a680b88853041403687a30a524d1c833904100ba022c0138043007a00fc44d92a323064b8483b84f10b620d8439c92230e861db41ed8489085218b4324851f0996133482d52e1a0aa41a427883610e6e1cb48c28edca307412c76b918320894a8e81e903723063b5244dc05d20c2414c76d8f67065a461404680cd0e561a1c07f889aa30b00d4951504180da1e8c0458043007a4d621aac32b056a0a0a082c1051e220d549a98f17268e3c042949067018e3ae482092e104b640e2820c3b9077e48e478a410586aa14a49a39067230a04147dd902712ba031c769808d00c20cbc07c80ff11360d7c39b87390d121adc3a18035017240ac103933b247104168c293470a520d5492587370e7a05e497b80c726562e7c27f814300c20cbc1fa8105020e05ec0ec80b51daa4104344936b006a136c81b532ba68e14a48c292f724961cf40bc84ff00c203f40bd81d920694c9e2688348a5ef492c39c86b700c23ef40ec80b9011a4b660638ec8a30b0d549a99064a07303fc07e8b0686ab3c84294934720ce4d54063925100ba257481c918520623b4c81384f1011a16c41b087390d6e1d0c05c83d701fe07fc1dc9345176a27bc021856106a9461602e92d924961cf407e817902f607648214fc581fe2582787c1d902ed14a68338fc50a523c3c03687a325ee4d22294d3471f8a3c04294906700c646149a98f17269213fc26d923907724c9c325936b0852150478f84890b520fd41b2923307b14c9e7e28f12a30b4cac993806f25ed3f1629490671f8a01b43d191850a0e022c0219365265b192c26b853ea30b3f1403687a320ce4bdc9474fc58a524d1c83393551f8a031c7e5805d20ca0de4996864b085204ec14f829d04b64db476c9037011a40ac27f81d923094db6110928d09b64a949b5825726a30acc146532da052419c29493551f8a4d1c0638fcb20ca4d9419792a52086050c02e81d91dae3d8c04680cd0062001e00380b8a6530ee41df90532473010c26d83549f8b) (ReplayFast.packedGroup 6 0x34048c28cfaa94700a4996808500b2015ca408d1328c2331aa50c19f03764d1435c86dd00aa015c380821303a25204a238cc6a65f16a40cf8caf195a526c19b949f1932133c016949d0d4a4a1c39691d90ee605749b88c9b029652842918ca709da13bc1c68cb72916101499754a18b52067c293862d045e326401684cf057211041a493032662173c65b84eb09de32ec2a4948b240e15eaa4ec08500ae5272a4fc19f29360cdc0918125029200940258c91022e5276a408c96a937048c0928ca9292e13c402d91e7194e00bca4cd3012661525e64c8ca9267f016c99f549580ce1e12a49c08d1f85524620291c2a91f066c9a2436d880a0db2a46c34f0049522e0cf8cbf1aa61ae476f805900aa38fc6be946119d5522602d8362a90f048c02580eca90b15249215483832234eaa40c123080e043aa3fc4cd099e36240278d3aa8fb05840e7547b833a36142c58d3aa8f3048c076546ba8d619baa3bc39d06ad4b360918125259951d60728b92a8e712cc2bc54718732192c29f546f8a0e14faa36c08d014527ee07289faa8d713643228538a8d3016c09280bf03e2326c0c984ff2475519e10981d1288e0322a32c37707164db46f954639bde0e047035461824a07c405f545f80fe0322a2ec0c503f1516e67d81171a3a36a4a2cc27324ed515e1398daca8ab048c08b8d3f1a2209cc086545388f20a92a28c04d19e1513e6488117192d51360ee8212a897141c0c3522783b613e402c8213244e05daa24d44903ba07646ba544988a61124220844f199a076c6735447824a02faa22cd6103b23362a21c123024a510a91dc125017e074491d544382d205242578024a8830bf418f543fa87a0e7462fcc5f031a06646314c5f9a6e064c62f543da87a066c0ca8d36a87b35340c68d70a8770cd46f2543981fe04caa1bc51300f64d4aa1ac24902cd50ce050812ca86316548ea45538aa6157c263454f8cca153c22a541b88be4e62126c24d283550be2ae8551098d17962ee85e5098d50b623b938d0d7e12322e4c5f50b9218caa15c47508ee2e0aa14c4b5095217b2a13c3ab074614148e1538d860a4e32a12d1b70919508e8db848e854b04dc0e2d1c7091906fe0e282a5037d44868908ea906fa44caa10c379070e3a22a0fc54b076d50761ef83eca82f0b5c1009416a837139c0b65419862e07ee30684850d0107de0fd82bf03ed505e0d281c0a82b165ca0654138be61a02a08d31b03e9503e241940d862e1a0aa05c51103091c7622e871ca8130f8c06c54078876104a9f8c47f061618049f8540580e6060aa01c51b22bd4f8e9f1879aa803160c9ffc30b08fe19da9fec51b041a43729fdc2dd02a608ea9fcc4e302d14e8e06d93a2a7ef119c33553f58cb617e410d871b0ce94fce2e083e6a7e3041c9f7c67922d204e28e8c0b323a14fb62718166a7d7183c340470f8d1a1c3c12f46fb8dae1bea0f3c17103cd08de10d82368f3b06943ca879d0dea1bcc34d81e9037a06442d9538d88ee4e329f4c1a5040607023acc4670eb14f9e15781b7046d469e2e991a6a7cb178433753e38e9a0fb2932c17d24c94f8630c861d27bf15849eec555098d4eb623d93aca7b70bfc33a53d98f424e4a9ebc2e10ba619a23a4c3df0bee0fb43a48674a76f11bc1798483062a1a043418559276d4f4605493d0a7ab06a418b81f8a7a7160c33b53d1814a00929e7c22104a54f360d480bea7970f2c9e4c4e106ad46468c88668a71f11fc9c753c7863a45f433553c585e64f0e237866ea783146c31a51a785c2469c33453bf8e221b529dec50d03094eee2cb831703ea4ee603981f8a76f142490353b5a2ce19da9d9c18f21054ec60be80bd03e51d3e367874ea75f1a7c3c753ad8bee19d29d2c51b27494eae0e793a989c605aa9d3c2e708d619aa9d2c20721694e8e2e38252a743092c2bd539f80f24722359c5090d6549ae394926b03794e762848620a73748542f6539981c604aa8d3d1a704714e5e23193958b9619a29c9c5cb22ed1c5e38b87aca7230c3c0fc538f860a4e362fc8674a71708c4389412f85ba118405080e9025d4e2628381848c6318c434c879a82334e0c08c47558eaa1eb29c3c79b0d3218da9c2c3b708a94e0e36386bca703073c0d68570a6ff03dc2f98286a6fb13740b34e7580f20dba731d37d1cc6019c0328e609cc74df473a80631cc54df602b805900b63f42831c4d520c54dee26e9379808205a29bbc4ff02ed4dd636d9062a6e701c408746b9805a1b6c9a241eb89e601643d2930904360c040f586f90d714dc627984cf0b62148a9b7c4830d014db603a92c6a6cb091c077532781c624e2377c3e9264d1aa635486e8893f01cc24f41e3899e00b427980550d4a1a8c8ec87270eb605743bb87a52612086c16e81df03c61c4c37781c0820b476408252e7896a4b9a9adc4dd24494bf627492fca6b31ba41bb86a88b1b012c2c64105820a05729a9c4e9009e3b728fdc07723f54d3e02584e7049a05aa9a6c38d06ad4d2627283588817102c8e15345899e418a9a1c4e9009e0d629a0c70104254cfe2788383005a1dd62678774a67712ec25585ec9dbf133c27685ad1dbe418a996c029265701540425329880e0e343d152fd809e0d5a3bac7750109100620083fb08a94bde1dc8346a5cb0344970c24701d541ae27685ab20d54a2e026928aa523))) (q (q (ReplayFast.packedGroup 6 0x1a94012872d009605841a28cf901d224e204dc0291b4a1ae41b880df09ae114c0918441024a06d40dd809b0d4a1a8c353872d24461d0c69f91e707964bac092812323ce5304a61c5af07ad53066ec88931b7a1bbca1a8e3c9a7f114c2248441089e352469f805b297e4a9c95d8d110eba354aa5fd24b1a6d4ca619a850102460ae422081250296490c012834f297214e204dcda50d720dc406f809b00b6016402b8d651a3e4a9c6d6409b9b4a06ec01486b906e2037c0428193013635946a391e39b5a4a9c2c688af9a3e045c67e409b9b4a08340c981bb0d720dc406f8123024a0cbc1eb873f24460d8427584f701360cd48f38d371a9e52d469f409b9b4a06ec0da86b906e2037c229844107964bac6ec809b1127353c6de858d1a0d026e014809b01ca03741a2872b115e1a1a06fc453024611040928cb318fe382c6f9802907020cbc02d91e3265206ec6a6814923ce0f2c1d28dd51126225404d80250096341406f86a5010a064c08b8d71294636e206fc72d0d12037c1a25329996631fc7058df323c60e042298123088204949948d4d0292479c1e583a513d22254012804b02c234140718aaea653478c02d8381005204940cc9293010a4dd471886a509361abca368ce5247602fc0f88d70a3c7016c1c08029024604941df8dd523ce35340cc93752373126c91843718d720dc48f18c7f237204940918337029600940268d05022e349c9948e1ea373369435c91e31c1631fc659812502460cdc1b8814b004a009c6ea929b1a9a012c6829467237236e2a33c1171a4d4a6e1c3929b28cd52f62ec85c4a96b052c99751e389ae0dc4224844f23c652d48dc90752576104ca1387989c0f37441c38e06a96b46cc1c994b185720b041958c7b888211243b5c49902790dc61b8876b09ae31ac83a8c7aa65f135c163844f0a923b6c26386470c8217121b8c76b09ae36941b881931aba41d46b643719b4a1dac28283711936016499794b5293602143518727252232dca588393195d52d69978371193601646d2876b024604948f3838f296a522c65b9241810a4904948532f86e232b43b58387194e32bc9529279289d0dc63b58371265d52ee6b483871ac152c626b85b50a794cbe6d2876b0a0a135c19b845305960ae4220932f079652c42a485b50aea15c40e78149098e3b6ca5cc5d90cdd52c601494b100b20214351872725224aac71154b1a962049409183370292009402594b799e6045c68992791ad952c601494b11ad2358469b9063253746c494d54b18052016404286a50d46476439392911a9e418c6ec54af9ad2358469b83bf037627a2997d1e30ed70d6c35c8da5024604946598c7f1c1635c4014819300b252bc718876b1baa479c6a680c928ca4dd424d923a8ed701640c98029077e0e1c04286a50d461cb4393834709361dac0bb932f19c952be02c81930052048c09285af03b64a4437386e90e024a1c109808503760e1c6a691e71ba95296091804b25c1528ea2c8d26a943326c6ba8d6529263332a4fc1f5288d527626b82b9088214f42a084b30c8a19bc2b8549b805200bc6535491833234fa90cd219014551ae15c844128d5522e0168029193151d69f5859ca8cf066483154578e4e1dac67253458c0a167235cd3450d720ddca2b8c7706fe52d463954578d724d141bb838b070652d46f553458d72048c092934523ce4d5e9ab8389071637329abcc77070a31ba9a2c6b91b4a322c0918125033e0e241c583831b9a381c6568e0f20ce37ac19a85ad03764d1436e87010426076c6b4814b26520094691804d022e340276fce2326063742681cce300ae52046634b979a3e515c08646b99b4a322c0cf86b9195e32b42d8949b293e3264267802d293a4a1c3b9852309d613bca48948a8d73369464586b9172e519ca3a4b9788a6110409281230d72479c1e584e319163694681819f172e15242ba81b51dbe528c353870126ae519e2d88e1aa6af519c6d2532f83a2511a76fc5171c0e0eac9ab4b9788a6110409281230d72479c1e58da51916340c28b8edf0b624cbc6e883ab077e2e5a997cda519161ae476f85b1295d3b7e092812323ce381c7078dcd0b5a529235ccda51916067c99786b9296e4d1476f94b10dbe528494385b12946383aa5bcda519164cbc35c8d03033e352c83385b1296e353c27681891a860e344b154b79b4a419c6a58c8b265e1ae40cf94a30d4a1cb48c28d43071a52d69b680c8a65f00a40cf94989a073694645819f0b524cbc0148d0328ea526435cc19f08a61124220844f1a921ae476f805900aa37dc6b2849f19b552ce6e4933f1a8551d6014819f0a2e114c0918441024a479c1e583a528ea529e6e4949989e248c2a3ac02928ea37ac278805b293151d61df895a9a07322c6d2932f0a2e114c0918441024a0cdca538e072962352c0a491e7004a37441e583ab00960efca3a8d02a963067c35c8edf00b201547118d6d28c2338aa53cda519164cbc28b94a70b6d52be19b8123024a05248f380250096529467d94ada90252ae08b8d1ca95312ec2bc54a5866e067ca54876f0e5a52948c281172902348aa54d303266213ac27794911c7d529e2d494a1066e00a40cf8123024a152428594a30d4a4a1c39687731aaa052427191e7294a131c6f2918526621bbc2778e130b76385aa52c123024a05248f380250096) (ReplayFast.packedGroup 6 0x1abc1b8849f191e14340c381d10e62026c0a589e9194e048c09283850dba138c020816b004a0cdc6548061264a122409e828f19451b760a589e9194e0e142d88123024a32640cd86dd0f96009236ecc990336052c4f48ca70076133401f8c9119464aec65f84ef26624cf43b7877107d247643808cbb195e057410b8649045e0c6414f437198be026c357814b1b4a048c0928d3f122232b47078e0b0b5a0dc419b906f004a074402090670336523c9a086dc86e3317c4888e0b1c1e026c357814b13d237346568da51bd60deca4983709223026c35782cb0582246402092cd122124666d2809b0d5e317c69f814b13d20b2c15c81cf1231479e04491d49233114c22083cb13f224648f183bf1932066c65951e39baa066c6a14d3f836a478c69f88aaa3c70104a214d3f829627a437f8d3f070a32cc0dd8d4c9a7f052c69f51db81d2057269fc9e90dfe048c0928d3f193232cc0cd87cb12ba3c5e04480249a7f06ec1df8d4d1a9e3c5ca614c5f81361abc16582c10a0e2446a2e8186915732b40dd90668dff317c6534005877e0012357c6ff05720b2c69f81cf1c36026c6d282c103e622ac3579449101e50f448881bb205a523c36f91db23c64614a2251e380860a92816cce503b235c2488cd3703b2332a407c549256d1abe6d288ab05820b2c0f9880f057234fc0e7809b0d5e12e43f181bb0142351c408931924411abe70d8da511560b0416581f3101e0ae469f81cf013627a43578377205a50f448881bb1a860e146a6502d88a61124220844f125646cc81649e98246049419a804300491abe70d8da511560b0416581f3101e0ae469f81cf0136114c09184490882113c09283cb0d5e00944f4943d23c60e5c816d02d1ac9478ea1e84530892110422791b3295e40b60c68d4893d3022449348ab85820b2c0f98d3f11563692407cd3f1b4a0b2c16086ff03e6203c455cc9b191e32640c6881383b224aa407c2c105961bfc0f9845310260ae469f81cf1c36026c6d28441205a203c1e591e3077e22ac8f381bb011227a28f3cd37263a332c27f808d03b24b72455c123024a22ac012480f85820b2c0f9902d0246049402192cd004a12fc4079449256650f43e4480f901e50fc3db502d86f2478c021902ca3c7350c66c8d61037607644d5502d86ee4f22726c2cb0582527a409c6ff1025317e0dd8d42902712f415c82cb1a7e073c257845308820cd41e585750b52386c6d282c103e6204c40b944925d650f462f8d711ac213c41bf81889a7f386c04d8da508a60b2c09182c1088204940a491e700820f2c96680250d5e1bfc0f98813102e512495c85a90b6a317c6b88ccd1ac20dfc030903e98bf13fc0ec8cd906f233940ca81889027326c64781d9102d1bfe062809a8d730e7c29f46af866e026c6d28ca91b920efc06283371aca0b2c16081f319b607644094371818a337a152c123024a1ecc3da80248137026c70d41599a02045c69140df832613fc918409b9916026c09181252916479ca4d409b99160dc404d8ca90702369435c80df02b213dc65b94690191056691881930332326c64c8ca30b1a4a9ca27409b81360efc6f28c8b1b4a1ae41b880df0596048c15c812523ce073c092812323ce114c2248441089e05646a48199037624620acc1250246479c1c08159037635520acc1250246479c4f58399123206646a5400586f200d41eb903f0e82001435780a28137322c6d286b906e2037c26b84530596048c15c84490882113c092809b06ee0e041c394631952372495291e719fa073c6a48199037605641528df70a9216d4280946b0ae50a9609285af289a084c9508cda82b300a437f91d901c6056204dcda50d720dc406f84d70246049404d8ca900b60a940c981991936326465191e71a7e526c65385a920590a9602d8123024a0a9464c91e72936329c4fec0850d4a1cb41a2d1b9068d0a9602d84d71b4a0b2c15c8151005a073c04286a50d461a9c39692230e864a8c65394c3196e15242da92eb0ae64ca49258c9a8137026c6d282a503320ae41658151039e048c09287b3122e1ed448a948d24410a9604d8da50d720dc406f84530596048c15c84490882113c09282a5039e35241a28c5f2922052c95392bb1a2210646a983f50fea27f4a2a802528a248821a2c05b0052135c94980851a9e1a8c2a485b525d6488c2b99221265252fa152c09b1b4a1ae41b880df08a6048c220812523ce0f2c1528125024605241a289170f8e00940258161264e33f21a2c19323c63592152c4530882049409191e70796026c01483450e6e1ce4357874328da0a9249ccdd912723362152c125024605241ea845f13f222b423c8025091a05841528761157a0a843639398868b114c22081250246479c1e5809b1b4a1ae41b8834501bd24e624f8d60868b016c092812323ce00a41a289391c9a492c1b0935d1ac139362c6805b024a048c8f384d7254e34fc2d4903f295633ea49cc58d00b61ccc3558085032624e40918cf3022e344c6b692cf021e35f41f984fb291124e602d92bb127134fe28391fd0a76192c1d1493986c213ec726434580b6049409191e7005236a41a281931aba24e43a08d3f0e5e1ac4a368cd5093e530c6de4d3f824a048c8f38da9068e126ca44948707e633e408781171a3524e6396934a868b049409191e71b52052404289170f8e)) (q (ReplayFast.packedGroup 6 0x4a841438d810032135c16582c1058e113c039818503f2152476d92430c8a1712950c14909ae0b1c22782490c9617149ee853a9a37011c68d527f842a322c6aa81991b4934b616582c1048a4ee495d45d78d22175a68dc4e3039a05a210ac21500d6329a10ac215007e51e266ac087194d085669684d7042a4a84967839f011601a4036806f018e48b40ba8cf91b6233546ae8dad194636a41bc927f1a354b3e10a8db49a5b34b410a8db89a5b08546968d85032a3572696c06d194d3446060809a854b07949b1421585960b0410a8ca7001201a4036806b03e6344c68b8cc7032a06340ec8d271a22163490282a519da34b468e83e914d14ade32092d4842b0854950c009007a026a8fec0ed04ad38a615c84410aee15d426f866e8dfb048c09284bd097e009210ac21501ee112416082c7089e329c034806d00de1bf426b8e2923fa0e7c325936b051a1064983829ca3fb03dc224844f082235b40c680b89c53245c26b806f00da01a43b5808726d5329e063809a8ed7112407b844f08320b0416581f319a236346ac8d9d1b4607941fa8a6a8dfb50f46cc94831ab10856271816b02d2073410a809b010e4f2236dc5090b410a961ce93c8842b073404d8247240a138c0a482a5010e0852152c09b010e05d404d806f00da01a416082cb03e6026c02982a50912329a152c0f70892113c09e828f052a10ac20882a52071085622984410796113c04d806f00da01a40298019036a03dc22482c7122e4dac20c85c50db616a41b88555063204ec263842309d635b40ba9449042a1bf4393817b04ba38a20bac45308820f2c04d806f1b22327c6c481751b191b6e2248441293a150414a876a820b0414352410382061a8a343c123024a052c03d80248947135401d86db02b505d61df8379010e2e42081c1430e4e05dc0ba84a302061a1a8f3c18f071613cc3ba51e3817a026a831c47f026d307603a944693f70e04a32476980e602fa1b8c371183a026c0348c8b00e201cc03a82c1058e27ec1bb876928c527ee60e8371013601cc03a8069191601c42d489fb1b0240b42db84d70a5a14dc831506f9b22383c9488d68a0c7026c029800902460ae422482c108820b1c09e829d053e122424c828d28e2106c07692ef2936095c0428f1b0d4e06d43a183db1b22383c4888d68a05b112478cc2c10d0536066d281931b012c0e083902c93f7112416582c103ea0b1c2278f1909ae4dac341828d083225744fd8b031472295c9b3902d8c0234ba581cb4d173e2c0c10281071a2d3c866ce81931ae93c665ab895c9e2f45bc18f4def9b320e0c6c64d3f80f641ba63dc7210635307604d8c1d00da032260ec0c9089211043b5809b00d60dc416082c7010e1da62db84d70c964dac146829c86e316a416582c10a9216d404d800900a60dc463d80c9027a01ac036806f010e12240f987691a7e4f2460e8def1c2740b44954def9bde337c6638cdb06fe3f126f7cdef19321b747e28d1e9bdf35a46f58dcd06f63c8260ec449089e307269fd43d294a329e6538d65032a37ca653cca7032a32646b44ca7a05a34140728a6899330dfc99247699b3236446ac8d8d06fe4ce21b8c44908821dac04d807300e2005c004854905720b04163837109c23264a3c813d27920d642108567053a05a4146876904ad326616082c7052e0a7c321828c86e3026c03880750a92112422780bd027a0dc460ec419083a142414e92110b4d0dc604d85b500e601a46458b570afa01a403a83a500e201cc059844905820b1c2138643051a1a041b84b5796ae35640cf8d7096af064c0cb8d9893f7297c5ab82051ab205c4586437188a611041e58c1d13f6325c1b88fc4983b250c4b793f112ed27ee70d83bf1bc927a623f938f22d2483249cd4971965246e03980c892330e049494917802e0064280932e9223076c97a92908ed314243b448ab877610da37fc4d70a791abe091802b29164b8464843dd8076135437f906286e3329c659837b19510a966e88e1f06f637ba04dc6af06e214341ee809b1c162444398409b81361abc0a589e907ba37341b8850d0246112422781250e620a94271804102d6009419b8deb1b624aec8fd9205048e0a4470b8d230832384c68083f50c5e0fa460e42a587ba3694357809b029627a46e6845308820f2c16582b9039e22ac833819b054a245c0448915067e246a37fd1b1068d0f7604d86af029627a448c89fb07ba1b761bf83851b910f764fd89190d5e0dc4286818703a21b742be809b029627a40b783dd1b9224e42788061011a4b721eec12502461abc0a586ff004a12bc4fd8da5123216c41b8850d030e0744398849f0dba114c220809b13d20f2c15c84490582113c1df91850f8e1cbc0cd87010e860f74244813d06320cac10a92bb23f60a3c0da841902da02e237fcda5123216c4357809b029627a41b8850d0e62244436e82cb057201040e786ff191f0efc78c4c5f8e860f5a4fdc6af0136052c1b8850d0246049419b91e700491bfe02086ff23c6022448a49198d5e114c220809b029627a41e583710a1a1cc44888da50dba0b2c09182b9024a37541df8919066e0094020803f039e353468281bb13f524664f48dd5024604946f98379115a3c5c5c849118a1a152422482c112211b7635783710a1a152422482c10e621b7465989118b6a51d476d46dd9b4a) (q (ReplayFast.packedGroup 6 0x3c12380010132085494387730dbe07ac02c81e283d74a1c3b986a50e5a0cdc10a8d591ac22d5c67985b10a92142c37793311af213bc26f8d7d0b76131a0f1c4cf042a1a948ec815d0eb60b7494387730d461c9c9b891e70f4a31542d581a503c607aa36fcd431a7634dc26685b109e6148a24ec24700020cdc357821502460494343849d07720f2436f8775010a1a94351872d0e4e1de490d8d431ac205243bb802500ea325a3bac123024a014c02c8025029234da36fc6af048e127400083370d0e08543ba83c90772085435292870e5a1dcc3bc921b26e2358224ec001066e1a1c12386af042a049405881b5093a1d6c36f92870eeb021402c80550186333224ec1250162073419b8687042a34ec69b85b100b213cc04286a3250e1c9c3b987770f4a4cc424e42478d5e009c017802d172e091a24ecc9703a23072123cd1b1a85000635782150002152424e8775004e00bc016802b193616c449c83c9296633ec27181cd02da091c6d44939824a24e2126c24d127302c40e689388eeb1dd46598dea927314a46a147758eea085449c86a5010a016c65dc0550186336a49cc21508a61124220844f024a1cb48ec8b971272486c1dc80b1036a07343ad8cb31a912e5e27089fb87920d6249cc215294d1dd62a480a90156011c0228049042a1dd4352808500b6016402b8d651a3e51646d64775842a47643ba8cfb2966350c2d484cf02ba15d411984df1bb91dd68ec872d042a13341a48cb319fa476c6a3449d842a04946c6805b09e2127404286a5250e1cb48ec87730eea1de4058947f0a4616a4714477987720f246c8921b1b111dd610a81b5039a1d6c69d449d824a24e2000c6af042a048c24e814b13f600046598df709da16b43ba93030ee64a1c042805300ae2e5a3bac215024604946e48335009200943bc80530ee932ce10a9498993f06d40584c9b849a049405881cd20cd09361e48dcc8003052c10a8123024a00040138003005e00b40158c9b0b5a1de47e18c9700e6009419a94b319f607341268ddd099641ac6e6477988a61124220844f024a35243bc8dc8993704946ec87791a9d325e0928cd90ef2332a4fdc6af042a04946c08939804e27ea24ec6af042a049449c805909e612746c68d9d0ef633442c4923113f700bc0168d891a761de61e481cd0161162602c8009004e48ea24ec9390d5e12746fb821508a61124220844f2512030c673449d89e6016410a81db0b5a4a443c286e7093a1de42c449398d5e08546ac8d651aea16b499f8d1b1a6d1abe10a809b1aba517c03986af1bde24e464d8d65252635d249cc2150136517c03986af1aba37bc49c807113f6526c014802b193e32a464b8cb7192252542658ca3257e32ea4fdc4f30136014c10a80850d461c9c3d289fb03b648c46c649fb8136014c10a84f3010a1a8c393930904b6488c1608071089237dc6948e230eca0d8c71f83f31b7a190c34186249273026c0298d99196635c4718802924811abe49c85490136517c03880731aba08544fd91e30d5e37cc6b88d270eca1b6c71b46af9aba517c4fd809b00a6002410a8cbf0dd24a1c3578084997f08546ae945f127227ec8f18549013601c403992b90db632fc6b28d1f24e637f265fc09b28be01c40398053042a325c65f8029010a1a8c9118d2f0b6235a469187651c2d34be68b875d1b4527ee4fd8e0b070637aa49cc5490136517c03880731aba014c6978939017a392249cc5a90136357400b801900fe08542a984c709c2138c2b083a51bde24e448a80a112b534be2d482150a1232fc6f98ca91aca347c6f58dfd00520e2c3549272997f085464b8029197e3c846b88d270eca38da65fc4eb07064cfc04286a3250e488c3b985270a4618b42658cbf1a26348c3c98d2e997f1d746a98e451b860924a144c979966325c64d8cbf07061d92724c09b00123924357c0290d5e328a724c2150136014c6ae945f00e601c47008e491e4235c49788d269c9312d42d485490136014c10a844905820e0c2788085250e1dcc2d385230d02132c2dd8e48a4ff481c22482c10d0137be6f783831e430e047054def9be60e2c6f54d8599964ba46a74d819bde36346cc8d9d09da48c26aec09b00fe0dc2656c4f9252205dc0f28cd096af35c46ba93031ac10dc603a80c88207337c6918cad1ad20dc4014808d03b2040a1b8c085265a1aba10ac371042a36042718d1b0136002448b816b048e2d5c03b8d5d033e519c6824d5d86e208545ab8d811a36026c03b8d5c9b0336046cc819d1a7536060cf81991a99085610a8c8a9abb0dc468b8d99033a34ec2718d1b01360024a3d811719ed245e6dc819f1b090dc693f8d1b013608546458371123635721b8cd810a063c8426b927f1a36026c004816b00a6085464584490582113c48b92b70c824dac69685a906e20ddc341828f0c4a0da420894712576064c64f8d8d1b2240fc6c452bb993635a46b2903f1ac136066c08f21842a49fc68d8c8b013601dc03c80711aba245c0418f210136014c9508193193e33440f2808d25da3632950d4a11ab1360610a8c8b2542141c6c052a1a4fe346c04d80091e36135c0b58019042a322c0a482c7089e4a84a5889170492171426385550a760a446c082cb058201cc0fc81849abb35740c98d84a54349fc68d809b00123c6c26b816b0032085464582c1058e) (ReplayFast.packedGroup 6 0xb2c160805300ea07cc1238d1b0205091e28292c48207091c0818dcd20de00bc3544247824a353c6ec802d094602140da86a501621cb496c4103824a16bc08181b501620ee4123929118be1b9a123cd371ac200b493192a28207244469b84a31ac1037e03f809b06e208540138da50006026c08180df00a6005c00c800109ae01fc6548029010a1a8c39380c900e635949488df70a9216d4280824c8207014c00c8deb0d0e01e403a81031b61037e1dc809b00fe0d141b8809b00a6000c6d28001042a32a41238029010a1a9c3a180de868b48840018001071e380206fd4c31bed000e00080df005200ac001948b1922163465140038002009c06f802d005e000c6d284d7042a346c6a183350792030c64b92891f8634dc6a7814b0a0e15242da824d8b3a09342b840df868a037c02d8027042a346c06180850d46488c6c2805b042a0214352872d024a48c42c484f7036a02c41dc83c9254637621a2c0df0002135c2a485b5068a15c40568572868b000428085b50a92037c02d802709ae085416582c1024a126c04286a50e5a168406181f32486127405883b9068a50ea24ec0df036a07346aa805b042a021435291d92372056a24dc5010b6a152426084c3093909362a482b9088249fa06fc001004e037c04d801709ae140400c8549098e16d4163844f1db609342e285db0bb205ac9228572849b005c26b85010032152426385b52689037e02d8215010a1a8c39386a501360cbc6d2800108a61124220844f01be093403b92310936129427b8cb719ce34a49ba808d0d12033444940df813601cc06f46af89ee13fc6ba424d86b64a84a24937681bf037c1264247802e006426b85490b6a140426385390b3a112416086050d0102be1dc8c9e804f3694004800105960b040138507015e091c314c1f9030d162635286a323b2488c1b0849b09ee056c6a74247801205de061809a815f000401385070012026c26b85490b6a02ba013c24702ee002404d800109ae08542c48009013601246b08d6506fa009c126d1831ae9091e0bb80090136000426b8215048e09342c4c5490b6a1404057c0af0a92003c008849d8572110493f859c849b009c02c80850d461c9c9119291249637da123c009013601240f5c1eb06fa0e1c6f541eb9b920e046e641778012026c0008247255614140228049001207ac0248e0700b2011c0138215010a1a94351872d0e4e4a440bb83471a96388c1dc84a3036a4baa0bbc047042a126c26a81771a9e0744007801109ae0ae422085490b6a167c93f80af8ae202bc2b941eb83d633ea123c001048e09346da844f001214140088449254e52d469684132381093600492aa848f0004004809b008a52da0f5d4ad1ba1000603f86af00020ddc39a935700021abc1bb87351baa0e1c70540018d5e08540008d9903c6375401782471ae209346f981eb09fe0164042858928ae1a8a0f5c001048e35c402c86af03d6346c6a6424d8002091c6b880590d5e36640f18dd5005e0854092824d001201d40f58ce5010a353435286a3039a1cb439380b11e1e0ee49ae424d866e00043578123024a09346a6836d8292011c012424d8d5e091c0008d71042a01640f18dd5005e021435291d90e5a13540f5834902ba01140738d04848f00043578247066e1a1c1268db900ae528a126c0010d5e078c6ea8247066e1a1c0238d4d09aa0114682807b005e085404286a50e5a476436f8348848f078c6ea802f042a04946f9805b048e35340e6804701620ee44fe424780b6078c6ea81eb008a341426a805b005e085404286a50d4636e439691d924461bbc0ae8e351c3e08bc26f86490bda16ec71b875d294507ae0f18dd509aa00bc10a8125010a128c35281b50e5a4bdc05841e389c201244fd40018d5e04940f18001004e00bc016824c8003078c00086af03d6091c1b683370d0e01246e64247842a014c03d824683d7078c000821503d61274029824780ea36441238d68893b07ac0f1836d9ad201646c8821509e648ec123ccdf0d521dda10bc0590f0907ae3578001066e1a1c02281e31a02085400086af099a078c0f586a50e5a47641a4807b066e1a1c02384cd0dbd07ae19b8687008a011c266875b00f602140f594611c1e4c0c6c841eb80aa337a0f1c0010d5e0854123849d00120124022804703c607ac2d8862928c2516c266875b26064cc42938d4f1a0e13bc3168e3f1b7a09d492c81d106da1cbc39987010d2a085c0ae831923ad0db698186ef1c7a0db476f475b80121dbc3b9872d23b24a1c1a4808500ae1b7c676945919f11b7e8ed94548c5316c40248047008a0cdc10a86291a8633ec66c84cf00aa0214352928723b21dcc0ae8523046613bc2768ddd1bc21b7c6ec46298b6200240238045042a18a4399872d0d561dbc042933100aa015c2778cc719d60a0493b46298b62085431486a5010a01546814629899a0d2410a91d90c521dcc943808500aa332c8ed8cc48c5347642668349042a4cc429384ef0c5a1d6c6788d0b02ba08bc2e78d0909be18a23adc215266213bc98191d9099a0d2419b86ef23b6353c6a98d510dbf15242dd84df248507ae3578247093a01240238045042a34ec6c4947f19ee030c6688055010a1a9439691d923b60d220f1c49d0012091c000821503c6021402c80571a2652046b641e38d5e127402380450092))))) (q (q (q (ReplayFast.packedGroup 6 0x4648bf4d818e1a1b126bec03d039d35a60d481f30a8602cc2be8d6920c535e69de940b0cfd35d60368f649ae301b43984d6d8a3644326b4d16927fd359607e82609ac311fc9064d5da81646fc0c180770829356673781911d61355617c831e9aa7040430082629aa3187c3424d4f8a1218aa6a6c59b23fd32c630781150cdd1ebe65887ae9a971d6c9bf81349a93053c6814d47a7fe47448314d438cd646842924d3b8cca06b41684d3785de058c2f182508da31b443344d2fa2e219aa696c12304464602694c12b234245da693d4171a471bcc36545d78b7218bc2eb4d1f80ee061a68ec5e704a5345e17e8f170d51344e25492d69a230b1415b82cb0361342e16282b704a1342607f8b309a0f08942e245d78bae1bba682c25104a6012c0b44d038446009267cc2ef2302467411284c699ef103408f4cb38c3a32ca679cccb0012010c8e183a899e307d467281f899d70ec41d981b299cf01241d541b1a33a06c41684ce580e61cc2671d1930645337e11282d099b70cd419b83a099b312b4254862699ab0b448ce81ad098d33468b7831a999b17042634ccb87560e8403791c2998f01b40c14cbf83520bbc0009189039d024e04981b2997708f41684cb78b36131a659c619098d32c634f831e995f03f40984cad820e11f409a4ca98c12184c2634ca78b2216542634ca383324dd264fc2e724d5326e1bc903e992f196c90046a5861e1a920bac37f02e9320e16e93e698ff0dfc83546b586fe1ad2639c4f120d906261c2818886970e141a544d386124f4a126c4cb0499091e269824698df00b494d4c6788fa50e2631c4db28e1317e16f939898b3067499f465d80be3c3a2a3c65d0a8d3156171877a8eb711fc3ad452585ce149260ec03b25452e5e033937696af139ca1a4b0388c64f5a377c0390ddd102e285840a93fb01349a649fb89ba05aa49cc195266922be19b926e8ebb01943ae4687866e1a1a449c04f1da5204e1ce92388f4701ec3d147a5861645b48b3847f0eb604d42f980f708251e1622d83d1091d1dee23494328ef311a498694328eef11a418f919328651dd622f82df091a46dca0d476ba3ba1cd40e7475b861619d237fc2e708d61b1c8b8812b274645da37ec46301ca0b9c09546e98c12184c2a946e789060c5434046df88da126236ec4750f211abe6588caf08a90fe61fc81348d5311f407f81348d4b4664195462988f2196c24792010ebe15f48b69257016604da2dfc48d0d7e19d22c4c2db272d1496235812c89470c5c2cb867e893b182c2df449b85f20c6a1e3c3c1078e1152132c4df2909098e13282a904c50dc6026835886db140c31f853e86a7048c092836c868b1524285859c849b13bc3178524848f08cc0ae41eb883e194a0bac06720d505661f48233127502be8ba91d4800701c405f40018002322c00180691a21000e16082cb0006329c03681f3042a365467188131ad9000e0ac800300de329a001c159000602bc10a81751bd6257406f86dc82eb0854057800312ba0dec1bf8dcd01bf138491640038006000463f8d99042a0b2c1608ca700da01a40f98e12815f33540ac4003800600041cf8c8a804f141c839400389ae000c01385070a79009e00184d7004e140429e40278006135c00082150596112416082c7089e07d4057802702b201a403594490dfe1504281864b0d0a0a1420c80de82b300046454103807613540ad402781361cd40008215004d02be6338d8d1ab21abc057809b007a4b3429e40af9b1a019c6ce806900d632b468b93690dd1000e00082150596112416082c7089e16d434180030a0e140c0fa80af0136322c034806b08320a3406f94490ed6345a06fc937125e2c0c49140af8006141c2da8001042a1cd405740038b6a000410a800301361cd406f80279c9a009c6c68d911b3a35646c48cd100ce0de43bd4027804e026a06fcc8b01360b2c16080c10c51000e2da8001042a0b2c16080030e6a02bc036807318ce31cc63b8c8318de31640fc837903ba294a057c027018e319a013c0c718e631dc6418c6f18c60de435b40038b6a0b04224868309ae000410a8c8b00d201b4001817528920b0403682cb00d207cc035853f126e18fc32582c1059607cc15c82c705060cac09e8923083a2c0c4974003802e002400c82c7089e4a341a985530b8a18fc96040018006009ca318003004e0ddc000807f03d61cd4952809b019201c40ac8381115d009e03f802706e2026a013c0c3066e009c343800105960b040f9824700060ddc00092db066e009c3438da528920b0416581f300060ddc39a82c72976381c937828d1c360e1c68e8de100ab097451d400380063694013821501be01546f581031a36351c016824d1bee16bc1a280af1b910d160a582150246049419a83c9004a02c40298073036a021466d86a703ba4d02126c0550006000406f81031a36351c283814b004e135c10a85490b6a02bc6e483350792131c24d8570815f32ec057410381be346c02a80031aca01646d280df000208546a3802d010a1a8c39392911bee15242da850101860b2c160921e815f00b404286a50e5a049425180af2545015606f80c3066e009c343810300b20154666410385820cdc0138687059607cc6d281250246093401281490dfa037c00092c90a0a08549598102849b037c00092c9066e009c3438da5042a) (ReplayFast.packedGroup 6 0x37466e8944f032a39caa27cdd11d1d36161118d84a89312b4a544d85859208946c25447860e32ea350c4790d4204ca023c047016151160558024a887138c9bc543f895251ca49ac9350402247a0e2c479038a04ca66ac2ef19a950f63638c54a87744c48a283831d4d50e61028deaa86b13841a851c78446095a75cd1c7026932ee23c81c50269090e1218cba9cf319841108eb89cd750d47358191033a39e2735ce6b032e40baa1ad0691d5a063c850543389da148aa0bc2c5056e095a9f8d0791cfe065c85a53eba2da4832681d19d1a060b428bed17d0645428e0ee81d921454fa60f290d6a7cf12d425485e69b3b05240a78d9ca3230b6c8c84d9d898612c46ce45898b120b6c8ca53dd891e471c09b4e3784a616ec68ece371a394f6626084b70c4d351e8b3916d03520c4c6a353d7a43e4f4e9588cac83bf0c1c0ef4e4d98aa464c726516385fe458c9d653bf898212bc2f653b985661a023bdc0a10ef54ece07f830726e94e8e18386a883d307fc0f445b38b661eaa0f4c1a503d14e660a9820d1ec14e5e0a9820d20854e3e0778f62a707086c07191d126e2063c99751d781d2475c90f51d184360b7c0718d6123a208d29b8c30b01fa4dc29bfc11d0d761af438686c704c20a8c6fb537781fe4dd672486a8a333173c8cc519f89a6467c9fb5371a07e35820efd16d0e1a1c4c09881df04bd4c762c1847f04360c1432d8203252e06943d386d326394da68cf866aa6cf11ac8c48728a63b1bdc33c931d03d14d7610d9296a6af0b4413381f2a69b135c26f864e9a1303f4684534b89ae46a299ac4e70bd14b8699a92e115d54cd62e69334a68b139c2f7534184ee0a62666d18d199a1152949c0fd25254cfe0cb90849d5306447544f65860a3d9292cc31324b14ce64cb815314394cd62e58ad2a65f0c1423f80fd1c2f385c09a532d8c2a043a994c2ed257f0c3495f532784364662992c1e521094c7612e8134a6332c0c5f853078c0e4c1a984c6070c224f7a983c6110aa5074e0e9825ea453143c91453039ac217e436a8d658e22359297bc30306162d0294bc1a505ba1a326b2c21b1ac938a625a92968de30c2c71493ac84631bc4346823103794bd617994b8a5e30bcc16852ef87621b6a976c1cf0a924ba62718570a3330b7c8cc921ea5c3173c61352dda35e317a96dc2df01c64b668eb8c5ea5af479c3905253861e494a8b4c30b22d11a6e17f869aa5ab0f942e252cf87ca0362966ceab1f5a045c80952c9a2da459c6a34f6588f63d92962d21f23422c0a960ce0b18bd4afe149832aa4770abc10c923aa5774aec605519981d2466295dca6d0b063012959c7a70d8e317a957c2ff063d4aae07f811ca54711f461c4d51862a354207ac4710cde155c2b480f4a54303a42e78238a53714142634d23856a0a1a3bdd3e91a461dea366c21b0d9a1dea8b2c30d0c1e4592949c3030e1a45b412f813102de02cc0f94e459c8a1b22944c1b70e2548ee142816f03d11c2e91d92388d831b04385527f80fe0482938c1cf24c7138c931526f844e0b42935c19d2169498e020816aa4b345b48b38d4b058a351a929c1a923ce1e9c3698d46a48b038c08c52418b46443a91dc6cf0f42465a91cc46b18bd48862838ce4a43f0b7c23280e90255469e23580e9234d48063908d54a3cf0b9c2358d2e9a8f0c2c6a351e38d8a317a656c303195914f6305853ca3b71b1c0954ed5809e3b528ebc6c90e0e08d28e8c7070da947060a99050a3730c3c1955199a35e08e28c4c79f064a317a6d4c46b05ce36a42924047808e01141274c35986a312c2fe8c38986b17e43008c34996f166465b5027a426409a8bfc253009609428bbc47f061604d2831c30b20c545be1bb8c1ca2d712d429d5169863e45bc6b0507386ce0ea2837c57d016607da836c4bb0966189a835c5110c4d1a6e3d786768b671a6c2d9503fa77e097a81ed3ff061611fc8b55027849e38dc0b44fc389c615ca7b2c6010cf13c8633292ae9e1f135c29d8edf896615ca769ce9f00ee07ca66fc66319bd3a7e0fc81f31d0714343984e7185e24f92733c3e308a9393616b83209c931b54722c40d0239033e10e80ce9c7f1e543354d4b88fe0c2c8b691671a9538f618a93ea9c6f093c27382529c6b09442718d049c2f385c36a4e318f5a19e2675cceb05a138a63d686d70d51070669181c09c4701c40864e1f8a6e195270bc40d023536260728d889c270c041848b409c1f0c441954da98d9e36a2705d193063d381e2fe83f987be11f41fc4e01a70604826fbc4651bed37ae6f5903d27663a0a6f5cdeb032e06748134dfd88ca0b646fbc0e5025537ce034806d03e537be0e382509b473a14842818f208508f6177823d1b4537ae73381911ce13786072941c80930d649a18049039d377625b84bd0b3935f617781611af93766008802301d93756283853a9ba3067c0c9908c99ef33dc36a4dcd85ce45fa6e4c52b0ca5370e1f086070bb6341a6dec30b08fe49c49ff4c6b9d62066c7374917922e31aa6dcc37b1d3d35a61858d689b6b39f474281951d6136c67428f81022e3fa26d6d16d1ac1350e173846b1a8536a63d086689b47071c1684d9d8bce09426ccc06b021935666ac8e7c9aa7494c6a94d958a2201cc0c34d918a764894281867e9b1b140c3114d8985ce45fc36793d89b0b0f9c22a411985ce)) (q (ReplayFast.packedGroup 6 0x346c66149439a3632f23a4c7491a1e4d946d947499a1e1d241df93651a3632923a4cd0f00be25b49b28d0f0e92017c32f897500aa256c4a185cb12e6107c210896f296e25c24a1cd0f269e37023a4c05f0cbe25d4231866112ee1f1c02a895b06b61994331844705860b242268149074213742c684c70a0e14bc281828512e6103c4a185cb12de0c143a44cd3877e346c64a4ccf8a6e336a152c4e705493326911924a8b17198c330851104ea188a025c04b0b150db671d862f1c950a96331865f0bcd07f60ed892680d314bc263405580aa07f41bb92fd2995017e228843f1a360f2a02acddf00d207f4035806d06ee0b3416182c903e60a946e98dcf00be33746b38d211b1e37d40ec84dd06da0a3402a8dfe80bf377c0fe82a51b9e374c035806d00d200641bb86650cc6111c22681491be24dec26e81b5098e017c254836d0a564872152cddf03fa0ddc44984e922e647740da82c3059a01a403681f300d619842b385a300be37b466e8d671b1e333c6fc405f85860b340f986610b460ddc02f82a51a2a34646928cc91a56333e2d781d914dd0a9622382c3059a07cc33085a3059211346678d9b19a6356c6cf8503051a10641524ccf8cc2168c6708d6b199e35dc2d781dd14dd338633085a31b26338467485af03b629ba6c9c6610b46111c16182c9089a07646c98e330a060a3420c93629b270764223844d14de03fc2d78db314d638349b5841880bf0dfc6c98ce11ad6017c7084df19bae0de47064ddf86ee40aa6e9cdd31be20de47044daba536052427492e51ae6224c6cd819329a531e69728d5a98bb18b43178dab29aa377a62dd2fd1bb507f60fe837725fa37a20fec3370cca0b342288663059e111c161843f05920524a34838909c64b9491484c70a1631e403c807500de317414681fd18b631946448c8504ba079451d4c79a8d20e241bb8385205631e202fc5ad032a017c4885469a53651a46408377299301bc815529b8292137494d5469870e383299ad1cd051946b68d686eea5cb1994331833728d135fe2d885ab1b3d35ee33186610a22188267ac6630cc2190ca6c4c73888e0cd40a484e9087e199422882cf245235fc1c58d6f266a0e34a648d7b19ea09340158773250e045c0428d1500a653723aecd6b266a35ec265838300b645cc0278c7f18e635dc3b687730a12488c9438d7f0eba021468a802b25ca33d2a6ec40706dd5356331865f29a9536e2d88c78a9b3143c20286209f87199432f8cc1039a3f0aa63d17309d20cd40a48e150996389a70ccdfb0c5e37fa70ace150716148c2d894c69c2b199422882cf088e10fc6c98ded1c2a48a42858e191c2218bc2d68520a66b198c32f82490c924cd29a2c6630cbe09249a252fb8a464beca5554d78d464a1c91187732492149c1f9862d0c49391e27986630cbe1984351928724461dcc92485a30b52149c291862d0bfa132c72394d584924cd2355c73d0d5652aaa69d1730a1638cc0da80591b3624442d78e0ca597198c33086210c460fcc12d92caa9a317dc72752cba596492294dc6650cc60cdc94d4de38cca11441678447087e378c6e583372451533e014802b1929533603c8407071a0dbaa65ce051bd20df464654c989d227f273ac4071ce9373e6e7837f070a372a6e7cded06f6373a66bc0c519ad531e2d58d8f0a16367a8b9c6650cc6052419a84e9098d197627884f31acd040e27f818d0cba45cc08154c585da19baa60c295237152fe266837b24d152ee17e82d504360c6c0ef871ea97303947228df6992f160c64b53e585e211bc9f254b781ca3734a5ad1b70db952ce07e8e49241952c6757913f0702452aa57d13f22520de48a55477808651daa56c25b0e4e4aa2a55c05903260212924c4ff2491057e01d815ea7b71ebc9ed5339a6722b9a35fc479091e1afc3ad54a988861262a53c06d030d529631f86412211508ea118128a9470ba4a2f832aa94303f41818cbaa93f479c3b0549d9b9a4ac409a549b98be4ac43545499862e19faa4bc50504b1525616a831e8e37196c0d2871b09a5524623a848ca7c72c0c2e993e2a91b0b7c095548b80e6512a09cc30b0271521e18485bea83705940b3800909521cc264cc06119310d2e0ca834a93cb0b644f24247806e091a96ac2df283508ae11592d4881701e4205411380ce044a314c30b0c511e76103879c8e9311ec3a453f5860a4fd23c9c0670f2551ee16c947aa13b066c0c6909ca8d7185420753b588ee4ed42465455880e51aa9f4d48701614a2e19b814b28a93a6674c83851d59428e128928b049d3c968518f251e82076c79550a3a1464fa48405487803603b2a41c2e302595206159828693cb0b8c4f24d2f85b634baa3fc013001202c2a3dce0b02593a06740818f20fd51e636386fca8eb46843ac547385fa1aa2a38c47928491e2e17e878aa8d701e41b94eb99d72123aa34c513098d519e8e5840ea8cb06740c7909ca8c7116c22c896ca8c30b8c09553b5a76a1d7aa2fc2bd05660942a2dc0d301d951660c681991ced4fc66f582431b3631a40cb8d5a9b7736ec6c349e585ce279288fc389223d1dde17187769b7731b40cf8dba9ba337449f8545785b204b23abc4e30af1180e3ab8602a8ab144c2a954518616514a915c4df245615e226cc4d909ba0942a27c45b08b222ca3bcc2e304161de22dfc4770b7d) (ReplayFast.packedGroup 6 0xcd402a86650cc6052402f8dfb19fe132c0158d8f033e16c401c8e151ace1dc492187011bf2084ca26811703a2337469082732809017e0a4800509d24b9428b821700d23b5402f8c73000a45cc2858d7f1daa085c0a484e925ca145c02f8069049200a42758893036a0cf402a805909ce02149438773298e148c1c684cb18b624446d04217800a3b5403482490052224c0da917309d201540a48c75190e4a6c972850b18d232046328d7f190a1f340ca874920a901a66368029000a45cc03485131b5d01a60148d1b1b5e00148b984eb00aa142c1528d871b7e1d5c6af4029991a00148b980290cca0cd433184e92486141c10b8dbb1b7e0b3c002805500d2460c9a781e3299d0b3e7198d1b123232d210bcc8d0cca001419a866309d200a492191730a0e3b541248da71c76067c721806980b6246463f84cb128500a6002917300d200a463494db0b5e32042808c84805301a42d480051b4e16c42d780291c6638941cc92fc805300148b984eb00aa19842808d731a3632d4014927d0bad01a60028055042e01a46cd8d5b24961ce43a183d71b2e0ee4276406980aa00148b98217059e13ac449866100d214046b98d1b054a175c0e885a30ace4d0a034c05b000a45cc275805500d235cc6bb83610e721d0ca6183b91ade13b61cc91dc80d300148b984e91126015433286630292064c35b8e331a36140c2768e4100521e4c03491dd0ace258a167c2cd058631a46328c810a0207d464281db14a614b4537421780aa085c1678c6918ca32140ca86b6859f145c1ad800522e6145476a80550cc2016c02f82cf09e602140148d1b09d913ce35194ad29ad13b665086b719710b3e6bb8d1b1232327210bc517000a3b5410b805f059e356c6b7875d1abd0b3e0028ed50a2e017c2738da700aa0b3ca5544e79a360a92167c00522e6142402a86a3250e1c9c911877325522e5c924852703a217f47238dc4854b001427480290faa533a10bc00522e6142476a805518d23194644819518da0924643824d19921db20c4d2fd0009017e03f82cd059e0b0c6dd819f27e100e60cb84f30b624bea002c4ed054a4a6c19b81891c3a017c02a86630292346c271803909ce4f7c972850b000a0efc65a8cb9194232742668216800b052415284e325ca4a6c0c4800500aa375c3578de31b16358c62e80590f0113b6152805f059a0b0c0a4865d0d5e138c2be92e51b1613b40fa8d6303b624a232ec2a525360cdc0c4805f00aa198c0a4802f0cba138c01c84e727be4b946cd84eb0a1635cc719875783b6175a32ec189005e0a9470e805f00aa133490d872d0ede13b401c87d90b5250ca276c4ed054a4a6c0c481491b36065c2718c7889db0a9494d83370312017c3318149033e064c6b9803909ce144c9ef42a5831201fc70e805f000a01546e584ed1bea0e9468d8cab1b1e0efc0cf895a83130014152818889db0014152d29b1c09062600282a518ea00146fa80051b96133470e805f00aa346c01c84e71956363c2d481b5006a0efc8c2872f0e5a1ac43b7946d19ba062424f8df909da147c6d793450dc638620c4cd670cba0622152ce1d00be05243ab82a518e2346c27180390fb2315c9728c690b5213b40c48c64854b0a9435787d9866e387402f86650cc6052468d84e300724b9426385a909d6142c65c8d9f1aee06260ca81888d5f0cdc33286630292376c271850b098d0a9670e805f000a01540a485ab054a138c27392e51bc6362c0da8d6318ba06540ed9054854b13b470e85ab00aa13343ec82a50a3e1dbc396918508a2111c21f844d0d5d0a9631682a5066e199422882cf088e10fc0a48e2709c618bc9148e2a8fb301bc02087d88eaf0cdc70e805f00aa19941668663058605246eb8c811a36138c65a92e5098e366c1df8d730a1638cc0fa81db0eae29423ecc39501151f363178c8918fa33d46364757872a38823a4c1d103b634fc63245d7832601648fc94aa89cf199432f8756800b001470e416b80c2326a002c05f000a00e6332865f25d1001602f8de906b61d2402a86650cc6197c0a485a91a36138c2bc800527be225c45683a5077e3294025920519a632f41f488c4800b37a468d805f0cca197c2718579036a0014273805500720efc650819f032a329462b8c9d00964814020851119a632f40b58cc1045e175a01ccde91a36017c332865f09c615e40da8005099a015401c83470e5a1f32002c005196900e62718d1b007200d464a87d5809632923e6c0550e820f5a3a4c4dd0cca197c2b884dd00aa199433181490b521d241df89728e932f2c5c888ad0a5a131a377c061266d139e2738de880d31ad43ea8069133d1ad629b852d0fb2131a273ce1d00be01540a486ef0e92139c152862d0d6a1994331865f1c4215c429585370f86131a35ac451088e10fc22686b50d5f346c35747498e921bbc1ad80550f9a145c1d0895f07d2389a3e6c74900be01543e646ef8e92017c02a89770dde1f364b6894307d2257c3e686650cc6197c0a48d1b09c632d4263852d0ae125b61df80e512d91bbe02f89770e9213c437783bf031225b42d883e91b411bbe3a4897719b618b427880db00aa0aec32f82c912861bbc1f4862f0e56263499e92230b9a16a42d8893b1f86492c129858b1ab5336e02a86b5297e46b44a149778cc6197c27385e70c5a191471d86b512e7))) (q (q (ReplayFast.packedGroup 6 0x1eec4528425090a00048c648a58a721f0e25e84af198215d22d0c13b119914e6670813d0b42377418b8ce1119a1eec4678661096e12bc19b83350a721f0c29d83a48f87031417581a9114914e617581a9062e23343dd8661096e12bc29c87c3194a0314452c0c719ce07ca3e1c7bb114a453c28d87c28b4312f425b85a099d311bc2fe4ce7896e12bc00c801101363b740e74ce18f26317266ec0b320c5336e892913706f6453a3bdc2e30ef5335e0728fb299931d5c4874c5d8342233425b84af066e0cd46ee87bb19923172669c2ed0655332629d83a0998311c42b94cbd85b235523a4c45f0e91219636392d490c30b64a5c483981fa03fc43247bb9e020c4465a8311004600640fd810f190e004407584b70e621eec41c886510c220ac07f8cb985be52e241cc0fd08be20e4071821b25b63d3c0c68f4c996b0ba463f48a78526229a411c7571045329619b8335194a44841bd8cab87063a5a652c337066a44544a1913299430c6409e4c9f9bee03947004c9d81fe32ea64dc0ff1191237618b88dc992b50f43b045d78bae322618c8f0090df0ba414a8e0e8427084c87e47bb88be1efc3e8830329361eea403d2d5100d217615b8e0e8f970c44904867f090a4f623a4c48b236e4b522ebc85d0f96008c00c886f10f648443a4810f0bae321e18a82930c1e229e69192be8baf158c2448425190e25b42eb88a6990f006419a92d501c61b24206927f284d3216183949a90df21bc3e54c5781c652ca437c5630eae315c437485d98ae217443d8977107131fe14a832a98e30404a5c47cb8f9622b24bbc28f12ed1f2e43d83110912116c3e582eb065631fc96a8839051e31c442e4c7f86220cac23c86c50d9245b4206920d10ba484414788c9107203fc071811c8f9711e43e584af00460064008801f01621fbc0b48c5501421b14364916d081a483442e9211021e232407f8ecb1d92066408f4c71a942233262bc47901fa483436a840d023a241e07288c491ef405c7f090071e12524c767474f800a3b721f6d21f0e9e0fb247ad47301fe392246ec59703f123460d28203193d23069d78636916b0b5468b48b3862e150a454c28f2081227e16d8d16913317841788252912b172c8c84881a32604aa41ec221051e20c618682828fdb46dc24847dd912a02843f647c781ca22ca3dac30927691ebe3ab88e68e4b37a41bc8e1c8ddb0394a1141a1834204ec43d41a1906206842418c7d0eae0b64a0a87dd11ce1bb44118df7040a4c32376c2f705f61a0c2cb8822834320c43d788030eae23544188c5d05fe0cdc19a83a318e2145c2b2856325d603140fb816f03421ed43bb87c683430b6417f807f063e1c9437681a104161fba401c7e10eae243c2b2880304160bf4726856311811ebe62e883118e214dc41e846f0932120416c87af1a2e23da3d7c8d105fe1ebc9d688c8907b20c46388c5d0a6e0cec3ab82d9121e241c3ee882305fe081418f91630e3e23d424087a4906325b400c8339066a0cec63a865f08de31fc9f28c810bfa11542398481027620c4a13807f018e46ec41e88c111ee2244476885308c20bf4a4d483d861620f442188b511ba220416f8461258120f61858899116620f4234949a913303fc0728e16906322a444c8831113e0c2c62b4c818892126263fcc71096e12bc29d4c7d88de31e6241849898eb1d5c46a49018eae2402639c0ad079531c619b8335074231764b6889698b712042074c5788ca526a5e5c19b031a4282276c4ed21912e5e240841094a30c3c91749a188de267e240849893270dec860497785d2383a4b9cdf705c6159c3ff496d866e0cd4a57495b866a125424b8de91bca46324a5c37d1d55250e1c48db892530de47524919870e0e0488e49118d0e3732450d47518a91f660a281470d191f5617494c08f9b08248f64793892a125c70d8e1d23191e061748221051e1bfa3b8c0b318cd1db6a3c87608ebb1b243a683ea8eaf1d5c462452788da149a3abc6870df91d2623a88c88e730b9c380d17127ed1ade235848c8d5f22b41e888ce8d470efc6a14687a3424e9a32ec4970bfb1984241918c8baf11ac293846d1142527c246452786720cd41e585238132350a279c03d19cd13b686c83f51fc1139e1369236882f15242a681f887bb12a4259857487af039449d43a780da4bca1a4c3a70626512a167c2e508ba19aa152c3bf07b9085e1e88b908427066c8584189815a224a034c03b0691017e23794c4809f013c0028687286d00160028e1c80ab0b9c8ca93a680530e449aa400580aa001444984e9066a1994331934300be490c6bf856712fe00142748029245a017c33283350cc6490c7128055000a13a40148417245a4d0c8b9805f0a22199419a86632486111c226840f1afe224c2b38bfd1b2e19846088ed500d205fc59186011c5501a66638a6f040a07745b3828f19ad017e002934309d200a491680551126017c6bf856712fe365c002805509d200a491681951add017e002934309d200a4916841700aa45cc76a8893088e19842268509081e365c6b78e2b0ace16c40ca8993134217dc3008db7133e0a444a54055805200140c4839d07363882014c00509d200a4034804b042e017c6d5800522e613ac02a8df519fe1404283802b1b1e37e43ab8d6680bf085c00284e900d2012c76a8249005245cc2758893036a) (ReplayFast.packedGroup 6 0x1dbc939824d1b06392c0a584e525c900de0028d57006e198c32f815d048e08bc725864924cd056671780570bfa393c6e380051aae515420384a9261627f47258d0f049a477c123405780ae38ec7178dc709ae41d202bc493191a38746d38159000a355c6f484d5007638bc2fe8e4f09de00e42d893311b061dcc3d19287080e021402b8d34892705646f48e1d1b4e0a960028d57054a124a0accde902b238ec1c28e1c82b337a40ac8c8d070e38720acc5051bd238bc0028d5705760b2403792f32506343c12b81591c9517f66e38cf51c5d175e8e68d8289a7198c3308d8c8927031c66143d79b4e00146ab8199031a32341d38d82825303940944353858a0adc1274337a51e419a0dfc153037d0cd600880a72889085e07183d6836700442719484834300441a9809a8047003493a401f87720f3410b8ba2803308846a540118366068424b84950022463432f8c748023008c00880ed092616a419b8019066a007c0bb8c75118a03942b18565198a33f467d8d01016205ac64844938926134c0d981a1092e125478c85fc836706cc09e44d38046004426981a1092e125407689071a1e34348c644d3836623342eb887f1122221c22c8477091a1d7c3b091670d8e134c40686330fd6197607294608c6711dc246875f036652846a388568baf233422f863308ee12343b086c70bad18ce22f88ed28e24582314c4830cf9175e6fe88c48a730b64957433b862a1a0a0d9c6af0f7e04ec466833b08f2123c3af91670bae06cc29c8cc909a618a441145398cbe1abc3df813b119a0cec23c848f0ebe459c2eb85390c66134c46b45398d5e1efc09d88cd067611e424787610d8e1d7c8b681b305d6124c187925703521a5c31480b30d4204dc90692d501ee0a844398853025614e413d8117018a31da319d167104e19749ff433b8f7e124c19d847324110cee357813b119a123c3b086c70ebe45b418887bb03660bac249920906720cec1958485115209d434b8807060e326c09a45d78f7e04ec46685d708f21abc0d982eb0926123c3d7876312061a643dd88ff1202482421c866f0672171c2f986328f7f04ec22f88cc8f5f175c185813b119a11e435781b30926123c3af916d22ce04dc05992570f5e2072357c5d7036604ec46686af0ade31d23d7c4d3119d1e4e18685388f1b0a3c8f7471b8612325a376c31119a51ad6798932521bd1a5e18785428baf31d42b281b28aeb02843764539851e49ea262c30b0d5113066ac818f033a42a225ed35f1056066c0c6908c896f14dc329448b86121c6a19dc4930f950ce6188867e83671fbc0d9813b119a0ce419a848b07960cec22b847108f21ebc24687610d8e45c49d38972895f14dc2db448b8276233404c847908be0b8ca12812c86770ce419a87c3079509a61718df6836704ec46681b3112e04ec46681b304d212f42578579067625b422f8011096e05a429f92832652192ca51847909150cee008801f01621f747774269897a12bc1348574836712f4257857504d206cc008813b119a117c00f80b122960044257816920ce04ec466837700460cd41cf833b115203ac7628337066a44dc777912521a63aac26a805b19450cee2eb84c5097a12dc257801909821cc429c86b50fc250b43df41b38276233435785d70366117c134839f067602cca2888d68677004400f80b1019109a624985b683670ddc34b813b119a124c25e83370032004426083350676007c1d083a326f61e4c17686af0bae333c058809b018a1ffc18688a9065609a49df82d10cde06cc21c81f70f1a4a9c20787d084d3124c19b826904d610543e8c8f7017203fc3e847ff892612dc19b802300321304311810d082a20e447b4793897a1e4a3e3c0c303f11a5e32f86610276233446b88d50fde11dc22e82e50d2e19aa3c9c4af0af11d5e1bf838b1d2919762c188168a735164740452788c60f7c07393e2892714e42498757119a159c2b18335067211b41e580010bfa02642be852711ce11943ff45a1833206340cd8e7a8927124c3ab85a08927124c32e846b0f8e22f232ec469092721ec3ab88cd03421e4c32e84928f8f1d5c46681a1092a125c29c80190022007c32f8565231a02c404d44938eae233429c81a10afa256c40193ff0f4e1b1c3fa83bf0f8e124a32ec757119a0684000865c908740a481a81931cd120ae83c819121691fd617f947a8917122c3af876122da1b1c96a920d10551f463e8884302a61fd244bc8ad079a225a3abc90f0eae15f4185944f2769334675e83bf1ea533066689472929744944a59136994b43f4872837b21e1317686890bf06f6431a476c0e511d9243e29c85d711ad22a617488a891df410c470d077032a40ca3f6c7ed25a92326059903c91474da49ff475788be14e42b185d70afa1d5c487830b27691ffe66493ff0eae1e9c3ff86c7290514e619c83351146233429c8c7508e20f2c2b7809908f2232229cc8a3119a1abc29c48c988be12343b086c7025a0b8c3f748a39bba228c23680010bf9228e62e88a3083604ec46488c510f622e607f8860914731746ee85391146225c1e788ac914722e447788a3066a23846ec80e5067e33ec32e48ef8046006420d8dd911c2043c47780e501fe33b432e48a5a222443431791128a7314e425e84af0ae6377445288cd000233a2452cf011bba198462e813b119a)) (q (ReplayFast.packedGroup 6 0x54c4628f831dfa3dd47b781031f09225e0a4904890eb0ba43f5832910920ca4174814b029221d44218e7f031e41e243ac14b0292210c010800f01d6052c0a9818d0332231472a48498292052c3f288491b4605240a584bd001e005c045839f216521260a4814b097a05340ff820d100a21242da81f4907f17342e988e2906f11ac8c48668906311ac8c493a68fd71f6c23582e90f720ca409d87d318be11e436286cf22da1e8490691970f7a1fac3eb482f80020b423f5c14b002e00840a7830d112e1faa3f7c18d1edd1fae0a5814f10611f3e10d91a6886f233c581437386e603941b980e310750dce09d843706e620ec43e88e505fa1fba21bc021001e03ac41b837305be487c3638721086e174ca20888a886f12c426183730bde3ee21b9c7cf083a10843f5882f002e12e41b984b1001e0d5c01080f1086e01fc07288d8886f20bc00b84b906e612c40078357098600841f380f108de197c24a813b021e039446c80c7013611541d6846510ea20fc41683df1bfa11f407f86c519de10da43ac2df193d20be417889d01ce04ec47a887491b323644768f9d070e3e4a476c37d07023e5246cce5b1cb20de472e47eb8f9e107446c883b08fa03fc09d887d01c61faa3e7c8ed001e008407587cf027621f416f846f0932120468b88d88f9f11bc4cf80e902963dc40a48f6905be005c010810f1eb203fc64f818f0f9d23b64d0883f01fe008400b810f001e20ec07880e51eb1239e07f8ff091af008400b810d01fa3fe246ac2df2581233e3d0869f292923360078021029e0524076824e918b038c3f248bd89065052456c47908fe302a44bd32d05090a0e15982829123133c8fa48878c361ffa440cfef1f0e045c745487f83f2124c0f9487b83fa1c9428083a090e70c3c174832a90af39146e648539e2e04d241cc2011c9920ae3638dfc904f182c2cd94988f4b1e9438f48238afa36f240ec76f0d01205e30d861703f91a7617f93ad0d3a14e2406c2db278d1f06a0e87c10d5106ce0d481b2900f06a48e281b383e606cc0e7480385b2220429c47ff890a19f23f7c2d508d64b023f5c2fd0fc3392409a47dd85e219ba3e8c48308de1a043b786828f970b54a2047c385b2382c6fb43ed88ca03a41f643f981fe0fe23e0c74d0da91efe1398cc68397071c0e582d08d5713fc35594888f77120c2d147af8cde10e42208681233a12723d1c19325211dce97a856b0ab207f23b7c5090a9208ca3b2c60f0dcd1cde03a836e8e4b152428581fc8dd3108429b864c8db3116424646af88f23ae2350c6271cf21882048c54b01220eda008c01119a918ce0088d488bfb004468145e580224c1a2ebc011261103d600880f48b17004465b4553802233e20d8c0110361134e0088d10899f004465944c980224f8224ec0110939131e00886e889270044a42426580220992226c01127bd0fa60088ca687af0044654436d802250ba164c0110aa50b0e00885e4854b00449e8427780224eda126c0112499091e00892428467004490341fd8022131a012c011004905d6242860d0cf905661bf93230ddd044e636800503323502068c5071ae101a60028d3c80af06340cc8c64807700146ad8d3d031e31a201bcc0314d6160c5fe402d9c5e00b471d8dc70c9600dc02b80051aae369c0c68d830076109a01bc02d1c76371c0688037005a38ec02b8e051b8e111c22681130a06134c03482770822318c3924113806e015c7028447089a044c20784190e4a4c4464683811c39044e2138e2e80d3198c33085030c4100de0168e3b1b8e198403483f301a200dc6c18d7b12d253444b240d18c9638ba01bc011005a38ec0688e430a0201a41f980571c0a371c0028d570cca198c32f86610f82259c4b49281098e392c26484db1bd200dc37292a904b618043158e4e81a315f40b782cd0586369c0fa81fc80d300b471d80571c0a371c4b080691c8613dc068873d02f200ec6c180672522369a01dc447089a00ea068d24906c6360c03292a71a6901a60088961005a38ec02b8e051b8e00146ab86650cc6111c32f844d0a021f044b39281098e392c26484db1bd200dc39b92491b0600ee9538419294a162a01bc03b0e5a476403485d302b900b671780571c0a091c6e3802d0c86162c6c18159000a355c26780571c0a4b2c2848e4302ea3872016c0571c0a00dc6468383000a355c7278159099e145c01692690c5a0db4331865f09be179a016c383000a355c02d802d260100de72781591b8e08cc01b827324ee4a1201bc0571c0a360c6e381591b4e0b2401b8de9054a387201bc06b000a355c2678517251a392c1b6824d02261dbc06891d9006e343a164c057048e3812119ce4f00ae3814223844d1a6a10641fa82331b061d94123c37f1c3908ce02b8e0500da2584045837b008637a20acc0051aae066c6d34057800a355c02b81591c7606442eb415980ae0f5c68785fd1c9e371c0028d5705760b0c33082c90a0a4a047258257046605646f483e915b638bc93c864b15ae17e499a8a9682b3318c71740579b8e38bc02b81591c761414631415980ae38bc2fe8e4f1b8e00146ab8517099e13bc0ac82471a1e00dc8ec876f1c3a0e2c646928d06da14842d88da6848f015c2498e2e82b300146ab84cf00ae38bc2fe8e4f1b8e056469a8247006e343c249c4e113f9091e36c91d90e4e) (q (ReplayFast.packedGroup 6 0x30c3cbc7971e920764855480191ae20223fdc14d029e198418882d08f8b234c0a6814905d6148c0e747bd8d0e188c0a6814910ee1fec15982f7039e02643e287bd0ade206c40c88108f8b05340a481cf0132159c40c87c48ff700040a6814f0f7a1fce32f92f08f8b204410287c48d0f1fcc311814b029a052434382eb0ff31f8c52846878ff6222c34387f88ff705340a7865f05e600041688313062e2154447813d13d21f9444447f988d605340a4852518be02648c7882c8fe7188c0a582d905fa195c3de814d029e052432f82f30ade073c04c800110320b4418b88be8fd70c5c16847e38186073a3d9c2ff00a9188e00e87e90f66084410287f90c461f8a32bc65728811f9e0a5814d0fd5188e00e87e90bd20bf4400814b029a1f9c3fd862306261fae0fa81f30afa23223f3c7190fe611fc0a5814f05b245a442987e701ee18543f5415ba0c607749ff4033806648640ad481b841222dc40cc46928f520160a588490ffa42140c890dc8ffb06340cd90a88b4b08242d294008bd3052c0a685e88fef4c3409647f1829605240638da28fd70c4c14647e5a7ca0dca3efc2d908d204aa3edc5831b7916ce2d993fe8bd30c5c2f447bd8f7a1f5e17e80548fa70bf43e147bd85fa1f0c47247b9a80e12623d8c20f22fa1ca2010c48300424ee43dc4021801e00840a480ed0f611ee6466800f0042053c0a4864923f91ede12b8649049d1ec6321863b04a91c6616c8d168d9b120c36f46578e3e45b48b386568d6f17cc1fc4437886e0aa48d3467788f2483233ac2f90f85197607e8e068caf418c83793fe8c471f9c4f488008c073abc80d81171f6517a62cb81f48ba311e435b458588b252820dbc0fd297104fe67b9176803b06dc186801d0b0a0a5446b813e8b0b04fc0db830f061a0c4400b80210b0a200441285d1021a052c2f487de8ba307fc3ef4585898606dc188830d0972188c09f830f05ee052c00b8021021a161423f85d10f6e1f5c2fc80fd1fae07640ed93ee8ba3052c0a485d10bf203f47e4818d1fad17463fd81ff103d16160a585d10b0a17e440f85e982e203f47e645d18fae17e42c2c0fd1fcd13d685c8fdb04ba41e209fc01d036e0c343f387bd061a0c3c40481ff027e0a5485d413f861a0c3c40481ff0566053c0a484f5027e0c9c12844f58292410a09fc30d10d2130c18884b90c460c3c40481ff10e2052c00b8021029204fc0c88da32176438486e85f7250204344318397073e105209fc14b2109007600e81b706220c3427a887081e73c8c797825d1e09007600e81b7061e03cc3f1830d061e2024402865b002e008408680fd027e1b4c8bb413f861a0c3c404821b05ba0bdc382868d19060c9c7ed40f388fe06dc18680f3027e1614414813b0eea219a2c2c021061a005c08684c3062212e431182f70b0a212c2fc80fd064e3fda2c2c65b04364a5c98187fa827f03cc36381b7061a04fc1b986c70b0a211c90f88de8b0b1b1c32d81b705ee1ee42c2935d1075161622c865c827f20a490f885e81e7052c0db847f0f4e0bdc369813701660bdc3cb8676803b06dc187830d06220bdc00e80f30ffa242c426886b0fa62082079c0f3036e0c3c186831105ee196423c813f10a22004438882505c2069410d868d0da6483209fc1b7027e0c34187880909eb005c010810d01fa0c9c7fc413f81e611e422e85e90c5a06dc18682f7027e005c01086570cea4ffc2dc84f50b0a1b342e8810d0fb61ec438c8c9d0c051f6e0a587db210a09747f447db8296076c07e8fd88f2f15f435a81dd03b63c9a366c0f308ba06dc18694a11051195e07981b7061a1eb436b86571ac220a232bc8650f4d04be0d2879681e717a41b981b7061e0c3418882f70fee23ec433881b0fa6211a00ec5c7001e00740db82b30cde11c40588457004203cc187830d06220bdc3dc865710a221c441288bf11d20b7410d81a5025e028407486c519261c4a32bc021001e03cc36688291066028432b94828d9b0b7432d87db1032217c45881a50d991f6e16e865b02921f6c4048859034a04bc05080e90d8a4e2c75f47db85ba196c0a4821b0fa6204490f80e901421b1475f92891d811f4e10d865b252e1b4c6b047b9836e0c3418888010fca1f9c3f887a9a43e195e6d686c48bd3171c0db830d06220bdc41f805f0bd220043f287fb0fce1fdc2fc938d1aca1ea22f4c83f036e0c44186830f05ee17a4425890910d2207c16e865b0436069438986c518aa4c7445d856311f917a62e3805f061e0c3418882f70566195c33784570f7211dc2f488290bf216fa2f4c2dd0b9e20642f4885e8f7321442e788e88caf23ec433881b108e0b7423f85e9834a4fd20dbc7eb105e06dc25884c30cbe17a441f8e4a836f1fac0db889d0f6506de3f5882f06e62314149889d0cae197c33081490f721f6c3ef87d30f7a0b8422e821b060a355c6d381b70e2638fa462c7eb05760caa417c7eb057631fc3f582bb0cbe36743f5882f0fd622760a581491b4e360c0c68d56905f0a3c3eb87bd0986198425c86230fbe17e472747eb829a053c3f582ed105d225e7378193206520fe41f8905109a173c472483f907e20ec2e5884a8fd700043f5919c90eb40bc0ca90689093052c0a488ee8fd70ba40a5800f002e05243f58329097a212443a80c501160e7c1ce83970042003c075814b112e) (ReplayFast.packedGroup 6 0x18141f448ed8ad6156401248eb884a436a474d1a50459239613d85c320d51a3e2569320894f1a3c2534051869e0142471c129183d0ab633191f0800f0ab40034693855a1a4a253c2ad094d1a3e156868e8d130ab434448df8842387a46dc2eb257d235e9068b1e91ab038c0728ad091a70c0c07e88cf81ca5272466c46d1197108463c48c98742143c66546a199be1a82462d2d515bd230e62f8a98917f03dc2f98793146122ee2e59387272522de0598a509163182c31441d38da61b54346871103a5223617984b8910b081483c4879853e0a223ccc5370f3121d602e80b50d5b1b1c8b882ad05ce11ac6e6812d27ee033401886ac90db1784a514857896e14dc94f85b70a120a92427c17f0549201e64a87848fa31b4c3d3875b22ee1e462f980f70f250cce186828f00310cbe1a79426865b1e549fb42ad910a117c23c832d065e21e42468659055a1d7c3b08cbb22da1b1c07b8807111a03fc62f920d11e6213c43683318c3e1e4a197c32d110a11e4198845f121a19643e887610f210cb6196888508f20cc422f8857065e21e424688751c5a0a9c7018761071a1b1c09e842b03f637dc475432d910a117c43c8479055a0ccc64e888508be0cbc19688f11ce221d47018e2d071a4792199c88508be18b443c8857084a38b2198c88508ee117c19983310cb640da44ec6510ca617642958232912f193c29886870049223e3078e3d0886210444785f0908308a4a5e432d91b60cb442048918cbe39c417885e1087610e42ae85510f5e0b2415e85c50cfa223e2c98232865b221490f80e90d921d3419646078c22181c012488b851e21ca444c3e11a0d221e10d9198910b215c4654883835a06ac9c2487d8a6e1274329432d865a0ccc22c83ea90f7164c443487986660cc423c903690ef164c0ba4875865a0ccc1988de7206d21c6324866e90af04ec43c8807900e230a42ac5d904fd20be23488d4902f083c6718c5490170b649868c5e87db173c1f64807865a0ccc3aec46501ca1d746fe442f81ca03f442b43f185d2491a1f7c3ef085e0fc2402c2f10bc232c2400cbcb10e91fee28380248fe3084419147e9985231349628aec82b745b48b3815a8fcf128c305860505491f9662f8d8122f11f4619883330e291f262ab80248f8b4b845748c250ba63122311c31105da11c431147bd835e025a3b9ce89215e064c844476f81c60394559454b89be152c012400f801e201a311c00f0c451c9600787bc8d73003c3e245e9801e1fea2f2c00f1001175e00788908b17003c39244cf801e205a264c00f10f5131e007876e897f003c3b944b9801e1f4219ac00f066912c60078ccc893b003c2f2444d801e175a07ac00f01e90fa6007858a87af003c267436d801e1322164c00f09390b0e00784c6854b003c226427f801e0fa213bc00f07ad08ce007836c83fb003c164414d801e0b0a0a5c00f05490526007827680c7003c1194025801e07f2010c00f004900760e58168802f018c956401184fe19ba007c0110972003c3e484b1100a14ec3f2814d0279003e00780110aca007445887e90f92005c0ff889d10ee008200bd0db001e05243e48805097212c435c400f82921f240078017011614dc40241498f92052c0a48da30f92052c25f818d0987066473e44bf8f92052c0a4889686e7064c7374305818607ca0a7c19b1ee50046008814d803a06d40a687c9097e1fc2008c871002200863e4814b029241440c69090802321c43e4880b1162222c008888308ba12fc10688850bd2223ca5087e710a90046458880b111221c43e484b90962130c0a78373060a19842f48317110a0084106882f00221fa2182c8b111120dcc148888b10aa223c18280fd08fe5274072887c916321c445887c8901721c43e4880b1163082c25f480b90e21f2440581ff097d22264388889113b1f2425c84b1097e201410581ff0a7617a4405488990e21f2425f820b03fe21de447880b053a1f9e18987e690e31f2440290bb10e2192c86d48718f92052c0a48da3100a12e4258853f073e436a435c481238505360a6814925be0072434c0a11a4e3152019c08d0065063e8489051031e3a4a233c467101913062608d592066065c83b48678902107436f486585de39e2431c6c722e219a45108c5517cd217e971946690b34ef4a05867c84fb15242db427984fa09e41684851829200940d7824d1f82061a003c05d011a001a426c227281113a6274804a90970e0491848498492416a423c041241520fea5a92d4907711d44bd42138426419a403c313035207cc0be865f05e6201c152812324dd201e179865f062606a400091f1100d20ce7c481171d1900860108372839700140e5465d86061972094c465025120be2208c80905b0e144a147a380b21e8a414c5b526951e3617591b88ddf0c343c643a7873e0e9a1e2c37f0ddd057e26a815e827311fc09c42cd857e0b32048c3c5012120960028d3890430014630481f800a355a118c2dd04612076189935690370aa491d42c7858e3612408c303260508f6002823c901345cc9a94243800a090a269c29322c90b3616684d2900312148ff8557102d1fee24288170d011f1624287bd85da0c44311468784521712311c81d241107ee18881fa897f188c25f84b9029605340a781490d0e1ef417581cf00021fec3e285650fe6167c193830d1002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x521c65d8b0f0ec217cc07b91710f261c7455e401f8b7e007c3808a728b7f3c0400f845b0e0216fc60b92110ae916fe23b87750aea511ca438791159915d6a508b26899332d415e86fe89230c3414992bf056a352a1f0c75919f21c744dd40f98a1a347a03ec0c900fa052a049c125008e026a013c2ed0bc2159465a8295057a38d200fcf010126007c0138d2508b603e41e682ed257e0f84a508b0c87c30bb418585bf276a17cc2be85b70a5608cc6e185d901de1dbc4858fb3057a192c19540f981263c0400f8d2508b61fb417692bf09221d7c8b6856508ee358458e85751395024e78080271a4a116c07c83cd07c2116c04994a108f22c343ba88a91575024e22d848908ee12343af842b01250f8652f8a5b08ee50b451c88a90eea28b207cc0271a4d007e78080271a4a116c00f83cd07a20f845d58a5908ee1b64a4383090ec217cca508cbb01ca1b1c58580f7291a1e4c55b401f9e02007c69280f8895731544e9441198aa27621f0c3cd07a22efa0a6c411081d007e013801f1a4d023e29685b6804f3494013808f083e13241e88c1114de2fcc23b86d90ebe024e0ad90da811f3c0422d8d25004e1aac40a856508ee0bb424687610d8e26ac1849487276a17cc2be85b70a5a1544119800107c228d41cf814d09560c341568093011e0322255c48912ca12ac14d8cc6829b05346834a35a1b607740ed8f452916429a40ac47929421234594876111521b1c62f8ace8d570f4422d8f01181a304453789e908ee0c2465d8b23290e123407b85f30ec21e4c3638c5f1595009e6928f01004e107c26480f9902a4ca422d8477091e1d7c8b686ab01f2358451e46ab8e363462264c537095e157471484c90b1630941ac40279a4a3c040138f0121a60ddc69283f30922452c3af9167102a4ffc2be85b70aca0e7c1c983990a5a3aac89b9125005e1aac84f948b030e51fc064481588b61fb6a5087ed165222a4567402785da12443af845b004e34641868d2b051e434c608815b0fda28d2013d14b0b46454422d8a3b102a0c3419590d3115216b4077914f1f5a135c10b802718c934ae6958d18935731544d54d2b89221d7c60887ed1a960884565481589221d8c206845b00fe34ac53480f9902a03e2695c71b17f203940904a3b9a5628ea69cc2a11bee29f2695c71b1a552916a508a449a5752845944d27891210ac8a54d259e02121418886810c2e482428482331a47121418886812412142495c401d89c60072122c2451ab92e3616f8b8c90db0a5443643f1861a0fc2420c609108113262a484c890a70bf44294039871600e2690c381230534562a88d149a3352845914d159a1a053421d855d0466133c6834d1185b21a6a346c7c317ed07861838d6101fa086c36986d51b7a1a3438881e09a1f038ca4e47018ba20b9c38087609a1b0bc40a6866e9a0717846e1864d0c2208ca680cc5513cd0d0e62a89da86830d0c1a084a699ff48445874cfd819a001a54bc1ab035a0eda07cc47908b6123c3b086c70ebe45b40948df7013e0a8454b813501f2001a67dcf3f213e0764869457588b615d267cca091142304a67acb6919db2dac6c48b6099d3039455141e183c2097a673c58316cd338ea2f8ce19b86178c0124353808200fc1a98d7c99ab436c853818d20e1331e85d909103263a4a255cd3f1aba501466381830856002403b84aa848b34fc12282730829334e0ce9042995332a48334ccf80860d62666c0f706611ed62c187b49993067c0c990a89923067c0cc907691f706a40bf8c9109cd17a62c785e88f2f23ec7fc46b58f2e1ad2662c34f0749319663290d28b3f152428085b50b3d32a684e8ca89987137c12b4cb789fe0d922f4c3110bd132ce2858c7699573c4479681911e4532a683f819121a1090e12181ce994f187c3774ca38cee248a51dca3b14e1326e6e88d3f075129d62428d50947729d4a168a3a992f06ac04b4411831610422b8cc690ae12136084884c9003200481d90810322435264acc830ca9324e84290dd0322410a648c66312e5320e1d083a900864d22640c1a905d64eaa63fc4a91e29105e18781a905d631a420b857098ef16dc13e85a691d30c3c175925714a223a48d291a31e42091a474c30f03523a7c92b801511d131d6303865298db10ec4d0939f081d31a627181ce98cb427c0c98eaa98c70ab44b94b8d8436038c11c476d8eda1b6244cc5e1171a2262630c3a1184b010c1d44be7890a50525e5c52b05492e368bf92128fff133c3ff4b7797f22fd49c68b1c95c30be417d8a3a8bcb0fa42f24ab3890a38f2554c7ff230e103a54cc1231ccd1fae33081a90fd5256e745908b032642c2255c07d12b606142548358845b12a425684ab045a485a54bc47927b91b6e36d868294d7042c0848020946328c45548b8d0ba62dd2518cb771556172c55149a18876413a4bdc221051925ce2b6855b004925b612b863d049d2596a318981285a25124adc07d27120e924a1c64d0496194a487d121105a32ac88a490d8a5e14d4012490b87c21712484c01b07c64e12483c56b0bd9241611387f292070edc9cd44c3898640ca480d2d515c123fe048845491fb139c156827f03e903c600a800901e123ee08b8f908feb1fd461e480b88ca202a302c4a30c16181411948f78ad60b22479c2c9293123c62b584bf25ea0fa4305949891df) (ReplayFast.packedGroup 6 0x1c6c4038a3f24ae273a084c0870191024e00f88d70212024c13c832d0dba1d7c3b0916d0d8e1314680432da856277c62a86c70ec2275213cc56504f21b743af87610c6a351c2ba427997062e04196916d1a8e358457e40938faa116c23c809304f20fc436e427988b609e44e39329144909e623c82792652208a13cc4790faa116c13c8411091e0f3439c8a7484f31f5495f82b704f22284501409388f21f5422d81a911b6159451a827901261b7213cc2791881042646b8489027a11e422d89b70dba1d843638a19144e15945868108944f1d848f38c169433116c48049b7803e11e422d89b70eea28944458ae4936f007c23c845b136e0bb42b291b9284a285e22d8c5f18aa285c4df942d051e273a4dbc47908b626dc24687610d8e31544e98a18936f0c3c23c845b035226dc24649018616327246bc901003e235a4eac6d916dd235e22d847911ae275451b9329144d28de5278585170527563f689d51047116c51b86d9091e2cac1e680fd10462e9a51bc75f0ec245b43638d6118aa15944e749d589124ca409e48d788f2116c46b8a3713aa28ee2c28a4493ab11e459c89d5188128de22d8a3b0dba1d843638c5f193a161417b8a4f196a28da51dcb8311b6271a46bc7ed1476235a53ac7a70da64ffc906857d095e2c1a46bc45b091a1d7c8b688d69477116c51d848c8e731b1c39c804694771d7c3b0849123ce2e02480c01f08b611e44808a75091a1d7c513942d0de2122451d8a3e94eb1c743f694a11669240623c845b09121dd44808a75151e16145274a8f88b622a42c28a3694eb29d45c1490188f224043ba86f1091204f453ac8a9084a2b440778cd692031c743f6848915062dfc45489010d8a28ee0ad88ea944f29142c28a25a9422ce24ead20d22da0cb24e3cc411142286a3f6c6dd0ebe45b4262471d951e30fc2c2c3071939007e780801f0b0a1c740fd8bd08e3b1fb42c245d18ba246d416745858e3a007c2c247ed88be007c3f6471d803e1c724dbd2c90ebd24861078e4c92274e9c555485185ba086c9504767a5261b122cac313248d023e2ca808e8e9302ec05e8020803f007c78046af8522416231ac4790ebe1d843b3916d0d3e48343c591e715fd15d68f38b8e89570c5c2428749281910463af876122da1b1c9068c5f18aa26da049c75f0ec245b4363920d18be2a72023cc5f18aa271200fc04713a6007c55e81fb012611e4187845b08224ca465a86af14b60c0c3c28b468823116c62987850ec21f543638c5f15e5024e23c81fb061e116c0499329196a10448b692c9241a06a41f887851645104623c845b0d8a1d7c62f87850db22b52049c479061e10448b692c9241a0b140d48ab70125104623c845b0d8a1d7c62f87850faa2bba1f8c761287a28ea13cc30f08b64b243628be682131d7c3b0916d0d8e4834208404788f22af44e9801f061e116c5e68575008e0424a50848d0ec21d8c363869918aa104425584850d02244c2f993c08213116c5a18c5529422752049c9d7100e2d12023c47908b6024c32f82ed242209e424687610ec61b1c34c8c55138e2894110828f02120fc409280470136042c9324109a4220bb41478221061e248428d86350c6e17cc2e391ef0f26342c8bf817d0212214213cca27100e3142049c47908b6304424687610d8e315451489c50cc229d41988ca705d20884147807703da024c13c457588f2007c187845b05d606a460685750cbe123462b8a5b10e63196696856b000232fc66f814b017a21fa62bc30f090a48243a4c6810b361d225a1c4790d8a1b1c8b68761241a1e145a14575803e303422d8574984b528454e4c1188f21dd2606c1a905d60c3c22d888b181a484400780bd00021fcc10c82270296073c0a892db159d303623c845b091a1d843638be798be2b325e6c479061e116c578875f0ec245b48b392c90d8e48348bb875b0352317c62a80f70be626ec3c989ca95e311e451c4abd803e2f9c4e9845b08f22af45788a390ebe1d848b686c7241a1044586c8a9138d2bc600f89d317ce2af423c8b0d22da2bc4906845b091a1d843638c5513952c3623c845b0ebe1232578c01f17ce2af423c9259051e116c246845b0ec21b1c62f8c5513752af623c830f08b606a451c875f25921d843638c5f0ebe45b49068abd0aca2d2255ec56511162bca55bc2931a950cb6173832c938f317c62a89c6953f03f41818d0e94b71d7c3b0916d0d8e483462f8a9e9047208c2574a3b8ebe1d848b686c7241a317c4e38491136d28d646d91e70da628d251cc45b091928d623c9253241a2ca24e9d49f0ba125960d48783000231a400288fc83d30c040b881e8914f2a640104899890a0c44340861b0c2e08ca40ac48506221a0430d87498c2e23b2308ce71087210ec14a8dc30bc20bb44768cb50c220af432788990a0a1062357c4790d5e0f445788c57168d1abe23c86af0e9203f454f41c198aa02840e04791861a185445347598d8a487a380d1b704d116165e892110b0916fe2c193b4803f3c0400f85bf0eb22f445e7870108ae1ae23acc5bf1e02007c3c8801f1e021c7623b8bcd13d21d6458745bf803e298438e8f01003e16fc22e87ed8d56124445486c525aa2af23c8cbcf265216165e28585161d1d66454877515791c7600f845d0e032f44a508cfe8d57528458745bf861211745e689e90ba2)) (q (ReplayFast.packedGroup 6 0x53142e386b901c60b745fd897d041a054c11d87030e1245b437986a9055606f20a3c14713fe27048e9846918be1b148b6920d13a248443028a14828f3284564814716ca0c445e4846907da2c84242830301fa504c3f24147959232845b292110bc206fc5ee8be5028e2f520dfcc5501421b2c4be86f3037d049e17c82d70636049c39044318d8e09a4611412781c6086c093423188fe4a8a0dcc5570ad2179426785dd1111049e38286c70256049c11a8239086206e411848a388fa2fea07ac3170ad2228c07a82b50f92176490148a38966166c479487f8aae15a41eb44358e3e10d49f5487b8d522fea429c4c70d01200e969828c8fb30af4162c2c5044a21fa38ac65d141d1afe0a989488baf21ec68a41158bae045430e86be8a730844406432d865a1c5204fc2d905fe196c29c87210fb211fc16c846905fe14e4a3d885310061c7c04f80cd22da001c09b4685862a47bc93d80f90d09166618b88f108725034340859911ed1c5e0d4831705e6003c06180bd02ee31a415688ed07d205fc45943ed940a2fec1f68b208a8f10d409a43af93a21dec52041a7875e15fc0d3854687db4f4c62a414787be0fb20a2c145028e1c4a305c65b0bee0f7c38b86788973160c45142f185e212e2251c5970946182c67848c582223fa208fc11f19590c7617d82050639230e1b686e6917f0bfc36286c702b631ea458c3d70dcd22ae2ee823290bb217412c488b8b2622c23bcc2fd0ef1165614f85950539217639b8806907b16bc887482383520c4c48248078a1647340fb47e7875614141d147af801202fa3c3c5b122bd1e168628ee30ee30efc8694739a15a42c41df8ee08e3b43bc77483bf22011c6e9c082c519851aae30686288c0b03fc2ba45e191b6178222dc55105da50542cb84a30872116c03145758aea317a023c45f0c0a011c35545d78aa2343425485d68d7f186411946a181c6039455f46058912181434bc8a90279175e2c985d68c0b117c023801f0c0a52443b086c718be32741508df7157d181623c860515810f862cb83e08c0b181496a467fa56209a231ac6cf0f4219aa310d25914c9181636387610db22f4a2fed4b915a9011602293e88bc30bb465885f10bbe4af22bac0e31c89123e1758e0e88b7140c2db44118dda181414d43e191ba1e1c42e4101820218048c543bb85e2178414882211c69047e36b87ad1ec9011e644804681270a3c7b34047823e007c0238b6308b611d424687610d8e315422d8475091a1d843a586c70ebe0eec4ee40478126011c08f801f07c2122407f831107e2406c65a842487e30ba4088802304420a3c81343e1808e047c049801f08b625dc23c8a390ec21b1ca508c55139d0f361bb932a808f122409e811f0126007c02383cd08b611d424687610e961b1c3af8c550776317c4de43cd88f2280c4038bfc808f116c2478475091a011c20886ed08b611d424687610d8e1d7c8b6858518ce26ac05985970f0d011e22d8475091a1044023827189a6183c2f88c870a1a128c68f404788b611d4246876122e21b1c22d83e1008d047e13883cd023e3c02096c661062e34b40d482ef11ba4eec05d8001029651f42fe411f88b615d423a848d0ebe45b4049831105de007c2448111023e21cc31086350259047e2ba8093062235e400f811108b611d42468763081a1d7c8b683f1194603fc7f48fd90326047a2bac45b003e105ea508b1e879b09c400f83cd08b62d8c23a848d0ec21b1ca5092d515250f361388575079a116c23a848d0ebe45b417580930622007c2448111082e1bb431ac66101fe319c80d80b327aa1664212856b0c921eba20bc093003e1884096c45b08ea12343b086c70ebe45b464e8c67054202cc20b809902590f36049801f0c4211e422d83cd0ebe1d848b686c7241a230a310c1a905d60c443308597116640b433f87e711ca1faa2bac271003e123c22d8475091a1d8c206858529424aac0718a2a8923222c09e42719e0222a42ba801f04e22d8c22d8475091a1d843af916d0ee245c4363800f25aa244a138c575003e123c04984750922116c23a848d0ebe45b40d482eb04e20c5463380b303e6105c0be814b0002089c3f542718cc2165c7079499205a09c22bac01f0ae90eee1ef8df7025203941dd4575891e116c23a848d0ec61034955858501c628ba247caf10ec21b1c22d8c5f158d0f4628486a08127322404943cd8f0a2ff21ddc3eb054e22aa196c3bb07d509e60bf8696837f08340df40938126122413c813d003e116c23c83cd091a1d7c8b68489065a123c2ba83d114b61f54212914a8aeb32b45a3448f88b628ec1e6432d88b611e41e6848d0ec21b1c62f8c5522e2123c0e893a7065a124464e82a11bee284a248c45b091a1d7c8b68771001d123e22d8479079a12343b086c707e234e464e43f188b616121e6c47908b630f43c2875f0ec245b43639171241a317c9d38b3915ca3104186888b051e08849948a870e3a0c1c65d80f7107a0a1c2888621095a265429d93a484f3024c00f8489027a116c480847704f20f3423b845b091a1d7c3b092591a8e1b1c2488a16879b11dc22d83cd07a21e1438d875f0ec245b436386bf22ee317c45f43cd88b62a0423b848d288e521c3b080f70be61b1c3c988c4865b2bcc4458a9084f3116c246875f22ce0c2ca50945327fe2ccc059857d07a2) (ReplayFast.packedGroup 6 0x528453d8a431bee0a8464e8cbb199a2a121f8c4710ade1ae41f88425203603fc07e8a3f10fe1e4a22dc45d08b229ea228c9b5136250b44d34441897a226c6e84431883e31d2208c41f10f90fb62288cea877709a45144309861216fc50343af941250b44e543418eda2b6a16ec56f008d0ac60728bf283ab11c473841d381fa074c09881d903aa1c3a155d34d2351098617e8cc08433165c35241e18b2e16da0efc2b526a101c603891eb000506f674c8ea68297002c3d741478112021c010411d8f8a4442067d13b21ae455c7a08c99228d009e013856f019d045608087551ec9033e08e802705e6197c09e80cf035221cc1878c64819f009c09e81bd023a033c2b2886d0c220a549a181cd022234247f58ecd1fb6052c1df8fee819f04740de813d022a009c2b280ce822b009c2b582f30dda0c4440a8565028e35e46c8823d084a04544008999131219744c84115884a20044a440cf819e2cf408a8b40819f033c1a085f4819f312c6238a8d11f22fa461480e5019d075e16c8dfd23260c720e1c509004906f634b811c82972f8c533820712e1051e220844910a640b208ecac9023a04f40138565028e0c3c99485990352052c0de821b27064a4c3ac8988837b2cb44a4921f042a1b14474916d19b9052e5a08c2904361d9c90f4147804e04740a5814715362ba44f48aed09562b7432e8ad2828f06f40a5813d023a0c3c01381a9028e070c10d881117ca11a494991e283872c5423492c923c506f60a5811d004e12ac68488a301c652cc1558b14829704f408e830f004e06a4179871700020ab4476817f029635a4576414b804e04f408e8717061e06a400780bd00021fcc10c82f31046052c0e78151037a0ab4476817f1ad106f65f4846925b5047609e811d01de2b249948b21037a302c0e187a914ed070e16f865b03c106f6071932903f60c440888d091af233bc7a78f4d05be2c8410d81bd14ce29fc2348303293506f668481d703a621ea08ec11d0aca009a0a3c1c31895047608e8147037a2a6c573834115d906f608e81df04c2301c4088b3b037a2c520efc11d028e2a345f48b411c2611a410d82df18be03f4362916d0a8e077a0a3c11d027a348c6848ac901c60aac0a3411d804e159408e8ac8837b11a49599400823b2f2408e8469037a047460541bd98be1b148b392bb27fd04769088ac901c604740a3ca6727662f7208ec4690c0a2fea08acb3b148225242c182070a3616ca013c1470ac604740a381bd022a283c45489d101ca0ac40138a1e856303f4181865d0fc2285423f85d7144504560de811d028e278408a83bb1122274416c8a23141e37f43628751020228546e182330a56340c20f8c9f13e2020c48e4115837a283c0de8147023a278408a8a2305070bfc3e14115943e04542eb89d10e2a28520dec11d028e06f4013813c820311ec080423b915a48320dec23b037a1b148b68d61027a04744548b208477047409e814711520a0c2eb823a8507047409e88a90222342421282831682189461a90188507051c08e813d1152342422d8283037a0ebc18082e30d8a52e48b686a918310abe18585f707f10a0e5448a8d1482175c53f865d14ed08d615a8282816f02dc05a84a6838307fc0d282e30381070e5a088871851047608e81c313a203f44e08cb9141d04760a3813d0ac6070c16e811d046a0abc1f68aec855f051c0e1813d05ba047411a856307da30a407e8cb8846b03bc0fd93ed01fa044411a82e3055d08d60718f4b02a626249eb8990823b0b740a3813d0386158c11a83ed023a2bb211ac0ef0ac6104444c80fd02220b8c0de82af064a086c11a80e3034a0c0467782b085bb070c59042af95a631c456e42359512221c53b411d9852312c5a080e701fa2144360811c8387051c09e8a05159225f40a982dd0ac64ca407181bd0d961b243798707046a0abc0e180a117ca05cc5ea4147828e17846238a1d0862051c2f285e1188e32845c28a1d18460a3c110830d04d2352c36244319676358421886d28beb27a462145e5828e32845c285e51886308c50e8ae705ba039c99c93ed0bea2cec10d91d68beb0a4c9c745e5828e265c5738a1d02e6308a2f0c147143a0b8c61194b901fa03fc59d92111865172649e821b129110ce147822109b214ec6ea85030ddd041e18581070c0249547b243af965a06fe17194b8834f2a345a08171133905ce2e780e9243e46bc9fd4147940a04f40b981a7061e32d40df8147180e27a45904147828e06fc11dcb4101fa0b8ca5c8c28834f05cc0a381bf034e39c423883af04760fb66b086d30d8e06f21d7ca8d0ef62fa20d3c1bf034e2c841a0cd610dae1eb44f4940115110aae234857484c329045198811151108ee1d78b14837f04f44548172837b09a462a8bd4834f051c605417395924fb49cb897c828f32840a3817313c20c4450780e5034e274418180fd037a285424286810be64dfa0dec0fd06064dd20d3c805051e48442128a1507e2239a0b9c1bd05c62c840db8bf0819f118407e83030fc204740b984330d761af42fa85fb22da069c3a5813107d602d405b80cf068105ce23080fd06061f8408e84330d761af4361916d0e1a069c3a5878f0262098413183eb0b9202d405b821d02e60d020dec697028f28140a38471194206f455386b905c62b7407f94b915a506f60a3813d08e2))) (q (q (ReplayFast.packedGroup 6 0x1a1a02ec0190d7e2742028c0191815011e6738a468033014402e847700321db46088ac48033011c00c85670ac63044308401980ba03a400c80cd24a611dc3b682e708be304400c81d1015618d407080dd0a4a001c3ca82ce819b3044565805d01ea304406689ba81eb011c608856f159903a66088c891541007e0d48313055a09fc0d48313055a213c2a14019803e304400c401f88f203a407a876d003e03bc56292d501c61b140ad8f8081d303d40e2801f07e22fdc0748acc838b007c22f8c110f6a2b2a07ac01f00bb01745fc80e9159d0176780805d008e03d40c0856f038a304422f8c2523ce1b4c33b8a9484f302b40d482eb0ab6073c634818106220b243408ed5087211141e541c5862207542cd827881eb011c2e88623090a0cc4028845f01ea26fc17188d5061103d60e2805d008e174407a833108e253142e380510dba1d843b1874b0d3212ac56b85c70c6e146c49d41c5838a011c2e88623090a0cc402889c315be03fc17185fc86630cc42e842cf859e26f22e8c051182226ec2e88acc8c23117c4e282e3061218060728ad883ab06a4175800118c5017602e86010032011c00f8623090a0754563460180ba0cc602383310c45017600f8c1100322b3441a805c838b01440e2433188e61dd20e2cc11008e07141988ac6836306c426b85b68b0b031405c448d856a520223acfcf1fb606347df445d9f7a3eec0ca8fc68683038c67441c588ea071422e848d0ec245c464e82a10cd507161a083f1107e03fc028845f191252842c281c515562a7400c80b307c10d0641f84750c0201441a0845d1201180641f805107e21fb457945fb842225aa2f0cce716d912e63308317082e34b43a4856b0fb200048c044338626504216ac2e9086508de16a8236834b0c040d244ab88ca3782248c56727d9092e17e824a882f02a420b423188f208c2244c4791145118e091882288b30064519401f845e007a229c31311f90fb621c8c6c875f118c44a434382462422008c663002103a616f845901d20c2623c85e109190b1692c879484d3082c499424b86160c1c527424383f205fc16640cd88f2117c24687b50ebe45b48bb87610d8e117c17184ab290602740668007a2da196c1858145000d07862cb81e109ae23ca11fc34316b1079e22983ec800f45dc003906283734b8c39885070751060633083171a5a0bbc0c080010fd5060617781a9015a06bc20b8c69058a0082028c047091208bc00f8051027a0bbc0d4830f10e602b4000824280a3011c78089d300a2158c0c08977061106060288563045e007c0c0828f08f2117c246875f0ec2496436381e6830301442b1830880a3122409e822f003e1f5402840ab88ba0b9c25c4051808e08bc00f84890922122409e822f003e12240dc8425022223ac80d83af00a2150442e915b227e17ec23887250ad2111430080ab1f8a0e0c7574051845e007c23c848911d60444212830f00a2117c24687610d8e09a40c084a919b20d34a4c8829199506066c8860122b5014618782e9065611c433787250ad2177411f824b0492110c1f480d903020cd402841b9845e007c1d781b90bf518060cd819f20e24de47574051835e051c06480bd00a200821d7c45f08f20ebc2464177817a05da0d7c1af01760ecc0538096858b02f41624181817a0602134c83b12f21db4134891e8bf7117c23c848d0ec245c49d383088beb0cd404d45e5992617944704181a72207dc0c082cc8bcb1ff464945e1a3b61d822dfc381227116ce32282548b3316646488c6a8b3343746698e848a8f36d4664933f21b913663cb8e928777136468240ab818e4f2c05583ba811f023c0fe44c9a01a0fd489844ab85c6117c09543af8ec21b1c3af916716ee12ac22c8269075d105e0d482ef28f90eee02183ca86670a7488442dd895a12a4315401f803e00640eac45f0b09007e780801f03aa0fc4199845f12ee105a0eac019003e075416e8c01118e01720eac019003e011c0ea8a0308be11e4246876122e20b3c60041d594062ff40ea8203091223aa0f3c3bb1861007e78081e70992007c2b1833388be11e424687610ebe52842a383330f022c722a3c479091a1d84363875f29421bf4199cb270666305a264c01f06631214904855f0bd1079e0f38018861311e422f848d0ec21b1ca508b2f04d2275a0f3c3310612079a25cc63502550c2622e8479091a1d843c084b883cf0c240f3856f003d079e60781e7182d0c2623c845f091a1d7c3b091670d8e117c2559401061209a45f944ab97f209a45064331895611741838cbb01ee0cc425cd4a110b60172255c01f090a188c183845f1976528407b8331164d129e29581fc83cf117c3da414da37e05320d2c1a503fe079a22dc6fb03d111466e1860d10ee05d42c78ce1004a14c432640b585ca12e202ec45f060e11e465d9453091a017405a876122e21ca435643f18ac6011a00cca2f07e23c04228804703aa006422e8479052a0ba424684c90ec1006623c8295152200643af86d914f511461f8886f1e0100668b6867714860c3400c43f19e0229c41f884511152117ca5084ab14851146023856f08f211441868221051e117c246875f0ec2352c36389b504d229f2228c47908be528424684510e0228f21f8c04709120fc423c845b091a1d848f384a68957362451e44a788f2116c24687610d8e) (ReplayFast.packedGroup 6 0xad414380f7050a07c413281ed0aee165c155816523822382155c6ed0e4a17f48e9830b1a1d05960b285eb00820322132c0f70f1a1ae436592390d8a1b3c8b687a122ee1ab41f0919705561a7a0f6c31306560ad414288a903da23943c6817f04ca12442cb85910b520ee414382ed05760ae409d842b0d1e0ffc1bb808f082214dc2de92ff090e084c1e383d3074a1d042c2872d183a42b4211c19b21d10ffe09d831306560ad4143828502fe22a40f688e50f1a07c4132859105da1244215868f05760ae4a1883ff0b6a194a201d4b90d250ffe07785a90c8a108c20183ff042621341e383350e06225c0cd90f51dce3cd40b590e8912f3b5c789904702d64112381d0b5215e0564794468f8c9e194444b853707fe108a215c7c50af608ac047842a8457242c115810e84cb0cac15a8287050a0bb409d93ed01ee2374908826523821bb43b3846b0c09099634782ab10520994452870291bb15f447391c111b9239e6de85fc91cb0c4c9d841ed83da4c6a360c6b90d824d9c36548e18e021c94450871691bb36f437d48038626200a2d3c549287e169a0aec4d502b9235e0718aca918f3e7c4638fae828b05144a589291d39233e5858b5317560be423848cda1aa264c86448c786f63e5a459c8b3118e45341bc912a918f0dfc1bd9122916744d488d83852281228e87290f106fa3a2a008c66f0022241a215c42b220917e62cd85d10bf21ed244cc0e50e29130e26190848f9315a43e44895a1ce43ec1c291028e370bbc38d489185de058438dc71b039d2176363945680630b9c42e80309113120420e82c890eb168c02394028b4b0b64130409f8b4a027a32dc583280236f481e88750f4d00c623f865b00611f9e29d87e70a81221e80f8eb1022e3eda441c92b0b06261243fc2ef044a176c128487d86fe3ab243dc33b10b121e683394651d5239da2dfc38b0b7d15c62b886368a7b05d429e862890ef0e549aa43d7862a0f5c4bd887890e7095c110829c90df0a74432829e90db39d494283b4905b425c85283f51fa51d5e1cc8540876b0ed4487882d0ead218e5af87d317b1217623f919e86e34d0c12b84e106e1216e807900906f240023eece591cba0e1472f47b79b122daa3c0c47d11a51b6e12787b70539178638c8c1a8ae32f442c18a608a33146428e8980876b243c1da838706f23a8a1dace9b07024462023c0470bc2293a165c2cb1105025e0d580a5012e0ed42b846378c6e1b6c09d8b5c8db72f5c36d828317d51b6e5eb86db242219d458b46db8e322f7a0d6c483057e06a40d686db26dd17de2fb82ff27b51d8623787dc8a4f1d8438485270f01214e10382030d8110d601386ec864727dc26289ee81cf03f419184352975037607388f4813b1b640a98702800f1ca46a189110f2a027406e800690a312a476f414580fe24644a5403185ce4e9c4888d430f2a00c48b68145026a33f409b46358c6a081c32e484fa062064c736484582762d9a067c47d01fe233a00cc019019d20fe00c92ba8b9300642e441a78032069a013c019004d1f1600c87c48fd300643f4483b8032218a0acc01902b120d600c8d089047006497b481580323262408c0191661203600c89ac900b006454543d580320f523fec01918891fb600c8c4887b700641ed47eb803230623f2c01914811f3600c8a9a8f6b006458447af80322cf23d6c019167d1ea600c8b408f2f00645d4479380322f523c7c01916591e0600c8b708ef7006453b47758032309a3b6c01918511d9e00c8a148ec700645d9476180322dea3afc01918651d6600c8c368eab006461c475180322d423a3c01910891c9600c89c08e2f0064561471580322b4a387c01915b91c2600c8aa68e070064574470180322baa37dc01915d91bce00c89d08ddb006451046dd8032283a36cc019143d1b5e00c89908d97006449e46c3803224c2360c01912391afe00c89488d7300644cd46ad80322672352c01913111a7e00c899887b300641ec43d380320f4a34cc01918111a5e00c8c048d2700645f8468780322c8233bc01916c919ae00c897c8ccb006453f4663803229b232ec019151118de00c8be28c6b0064621462580322b22311c019180d186e00c8bb88c230064626460980322a322fec0191445174600c8bba8b9f00645d0459b80322eda2adc01915690a8e23f82fd01fa45a490682a3207d14e66658369074114d624a8454897f3e547d3837b1f39007e2b08001003d11e60d492ec88ef002c0048417017d117e30d8d4c87e3391409541f9859a07e2198c6d708fe38c218ec4d723d10b26237849883af198c332802482eb0fc429a82c90a6e108409d8c7908ae05d41988a73148e0bf429c8a6e82eb233429a853707e2108463c813b08be05d45b581d717ed05d60ba8b67063a2fca0bac30708ae081c4068b6105ce0c1c6fb86c50d8e45b439086a90f9a2d8c8f4817488e30b649868dfc863b0b6c18e91930df9117e1f8813b066314dc4a88983066225fa1f8c42118f90cc629a82c90eca4e9c3d0869f0f9a248c17c805485930b24167430988de12fa167c31726dd0b26477940e838b137429d4039805e133401c41bd8d261d1a0adc019140904762368c7281eb00646049319159103a60de80e9228a0e1c89340e98716447a070c0190af60472066c0cd131a173449d40cd8b96173c4a040ab8c12)) (q (ReplayFast.packedGroup 6 0x8cc337822905660a1414380770455091e02f85b6832f1f842ba847f08fa2b920b9c2d1097d0456013846f00be12642218841046614ac2db405f80be009a06ec0e31131017e12385b50aba158c08a85d900be162c641405f848e16d423781150cda131c2ae85d90926017c0628563027622242b293e5263e0d44077934701ba1dbc46a88cd02e620b489c91311e760d2c88b40dd918e0d6c06e832301fe1b4c5a7882b174d0456123805f018a16d463e846f0cde193432a82b3056e142437181f318ed017e12385510aba16d444493e500be4c7c07781650ede04543268277022240e47ac4115a7ca091c02f85b511124c7c0b2876f01de157463e85650afa16a42ec82bb09264fb419481150b423d7c7b581971ca50ca67bd8f771ec2316472b405f8aba16d423782470932110c9f283a90b16176494f884100be0a5a123c5b5084222242b293e508de091c2b1805f0cde03bc16993ed263e0ca43b7833701ba03dc23483f0866f10842b293e50b520374234812b0d8a1b248b6840d06463d547ad8f4b18b2046a191d039111e03fc1918b4f0ef22582194c4210ac650d444483b5268e10842b1943527ca15949f6833701de222419482d111aa03fc09b4329826e31746528643116612fc10b88d503360fd489942d185a23e841bc8f9885a30dfc1684137826e0ca21adcf4f1eae3d6c7aa88151ded0cb664f8b11139a21a451e4329a01e3ff41bd900485a30e147c940dd96962e4c55780dd1729091e1948889084217642ef86490c7615949f2827d048e158ca1a844112ba0b4414484f512890ca644484210bb2177c98f8649057615949f2846f0afa197c13e8025048e158ca1a888b0882000408a83b50652022c009801506090ca6237865f00160034182c3b707ce14d2168c02310d904564b0892712be25a448a811504020434994894e8577177c42a42b99e0e3fb47f988151fdd0a9e1538209055b08144b142a798fa1b3417d8471175e119c5c942a3974a2e8c3d889ea83ab171c0ea932708d22e4a140c47b0bed04360868af505fa1f0c582410d82761ed206ac27300ee1cc406a82a71e3a4a9c139807702de41cc289851102ca043212fc7c30f2d043607b810d01ae103c23984810ba21ed4411920d0daa1c44131825f0bf2086c2ad829505461d4206acf1d254e09cc03b86e30f7e47ec140885f088e11242408d9901aa4724156813d004e12a418782e9052a34b4168937927ce505a156c29b004e12a425a85ef0c990a06139807705010a9e78e827300ee1214153845f0e610a9e2428077029a0a0606b810c82e70d6c0b983f5202a0dfc806427b803e04f213ad0bb220216c4886409385d2024a135c4690e961b1c6fb80e507be0a9c19642658cd618940a9815a843301d421441ed8a3614745cc809f1781060632f8da5217616549f28296825b07b409d84b9030204b45e787d716b104b60f6813b082e198418b8d2d0e9212e40c082ef025a471423c809908d208645b5898305fa303c16c82110fed086620b8661062e34b43a484b903020bbc09691c50a4611e20f6c4170cc20c5c696874909720604177812d238a11e404c8d430d31017602e87cc83ab4b745c641b1804e1a620d1c1b70ee90686181871303464a4a0bbc807262905ce8a4915906fe44f20b2d43b0b7e21f475040cd819a09944d1413790b60e141bf8ffa822703f407f8b12803f04ec00f8113115204dc41886fa826f04dc3d381650be61d6a09bd1e70225007e089802702ca17cc454860f0c3e007c3c681370d8211ac0bb8173217505de56586050ebd04de00f830f06560b4c3c681650c3e187430c8113115208642cb920907c20a040fe84730166030c23581370d96181436b413788d604dc3b386050e4904de09b870f0e2e03fc0508ecc826f038c62f815325b21b14154916d026d007e18781650c3a1864330826b003e165c194902d0361007e013816504ea007c30788a904ea009c3608373113617942a0839f19a905ce10687250db2465c2e6851b0c61044e01386b9004e22a40b2811302ee007c0b986ec803f059418782eb035229442a180c30a1231a40ea801f23d105de002817d034205cc37682eb035209ea0b9c1b527d9044e45480270e02038c0b2817304ea044c3768153271d044e0b2827505d606a40e7800104f6031c0898d8682e7009c0b986ed05d606a43fc41739152009c3808173272e1ff20b9c8a9004e1c040a98173097a210c06285b503ed05ce45480270e020a4c0b987ec80d3209403481931041059609d8027057222a40b28293055a0c1437681a900020bac35c830f03da18446b482bb02ee495a182c7ed0d7205cc38042ad8276059414982b911520ab40138701004e1fb435c86ed02e705cc3ba42ad86520c3c0d482ad060a25921ffc46f004d0ab60bf831303520bac00082ad05490dce2a3937d058b130c6d1818d06e505de1948177018a139c6d38c8d0332207a15dc3131df2468c15d817f03ae139a15dc1f3018a151a15cc66702ca0a4c45480ef0af604ec3e282b90e2a038c7dc42b9852622a433387c50af603bc0728fb884cb199c066898b0ba624fa0f6c1a905d60c4c00082ad02ca198419c881d07d2030c634416582ca22a409d802703da1c0413283390df5099616293a683db04ec01380e312221a620b2c8a906261e3409d832b05da) (q (ReplayFast.packedGroup 6 0x126493180c50b0a003c3dd82330612053c1918fa9110625fa0a7c18d029d0c8e4bf88830f0d0c267bc8f7b1eda3bec9078f7c8467009c9f2813b111215941a083370b4a2352114cc8301ce231c19b88cc822b009c9f280ef0ade0bcc44493c50ad60c242b2813b04f2045428286390c8a14bc28380e70646498c0638585039e4c6c0888233216608a419b87ee8647236419b90b2822b045413cd34903c6333c024800b801600249e680c8822b03bc19192ff0a1e194c21080e726aa09e408a432381de0c8c073842119290cfe7f0900d0b5e405a19bc8d70682084410b432d985630bc5ba809f10c508b6196822d21610cb62d885ad21fd0a9e1538f8686531c74431432382e61a8446b83cf19b50c864ab8959055e254a18dc2c51092331a17cc96f12aa027c4ca42f191821e2a176cb73183630b434e8c2a85a317845b942bb8c6e11a43ef812b16fa0a849bb42799ba2085a116c5ab216d04ce22583e3192e0082075c6cb153e1afa02ec2bb0c4618942d481fb0622198401382d1003e209c41a811102661cc46728015001203ac02e82eb04f2471410a822d23d10176a0d848905da2a7c02e42ed81c63d2a099c1fb05a2007c41a848908d648e454f8d0f0d8a0aa48b692db026622dc02e42d183f60c441688835022235e417687e509122a7a176c2071f9a05c434342d7860e343a168c5f109a603e464342bb862232d431142b78df6038c18180fd115a5272156c70b10090a9e7c28efd02b23e2a151c57b042e03347c742619d123fb408b8f8484bf1c2c312424791465084743838121c508de44990a28457149c5b540838106039a0b2c3a902ca039a107d4b101cd07b603c842883ab0e941da80e682930cfc073412788fe160ca00848b04061eac37c881a81cf039c5a6813b0b9d039e0a4822b172207b4168825f01ce0bc45ce810d85ee1f0a073c1ed0ade075409382fd01ce26a45168a55041e202a073cab103aa082417e82d101ce11c447a82ed021908ae0728b9c82930b640ea81270292205c4d482fd04120c8439086c70fbe03944f6414983da0bcc1dc825f05a2223415f876b2786171c0a4810d08d2075411587210d8e1c14a2b8099039e054411b824704121dc4862424783da097c17993c303aa16a40938a2d27ca092412385411ada249a115c1ed05a2097c0a48cbd021907b616c81d503da0bec10483210e4245c49d38ba483db049c52941d583aa07b4115812704be1d948bd82d9054611c41308ba68547120c20e8197054d08ae0ea8127057608aa0f6c1d5024e0aec0f6822b94be2ec417d847083db07b40ea825f05fa31f4213921105b2043418d87210d8e0ab42eb82a318aa158c11542ad8632233a0f6c24703aa0bf40f68471175d07b60ea83af1739075609381d503da0adc1568a58856f0adc0938a5d048e0bf42c48a54856f0adc17d8201040a259c12382d70b1227b216bc25f05b2230c08692d71aa90ade09382bb056d07b609382bb03da0ade52f820512d107b612f81ed03aa049c3b282d9021a0adc52e8a550f9e31c45168a57083a114215bc20504be1d9408682d905ae107415b42d784be1d940868483032e0a9c15bc95f18e22e7a153c60d1552104a0f6c1d5177a0b6c5d5825f05762efc3b2810d024e29646388bb5083a0a9a0eac1270576097c0f6805f27ca29645df8acb04021d944f9856f021a07549e241ed824e0aec12f81ed0aca0adc08682d713ee080452f42d798fa484421342b7824e0a8c16b8201036e2952151c56505b206dc4f641ed824e0aec12f8a59177e08044f98149021a03f44308baa824f07b415b820f05a20c5c12f88bd05fa07b416b81b50f86345c176810d024e0a8c1788ab085db48445d342b784be0b4445e82fd056d0b4615d82fd0f862ec20f6c2bb06320b444fb81a905fa00b43eb8bc30aca0bcc2b78bbf17360bb400089690a8208440f6859521690bb615d825f27ca20bc55d42d1862e097c168888d05e226e43e587210d8e487c4f642d185a21c843c542d18d8e479c4fa812d1572487c5d742bb85fe1f0c5ce42b78f862eaa12fc0270c360b6c15d879704be0adc2e880270c362acc17e8589048d097e08682f904bd0aee68b8762856f0bfc12f42478b36091c09d8b54848f1f4c5d6422b955e487c5c94197887652a20c2c4810f7104563ee81151f2a0e2c7cc411587120e1c7d3405f822a199c0d893e5030a04ec14b846f111204442b2805f0b6e12bc44e93ed0ac61544295806305660b4c15b90b319e2502c11582871fe1061602f81850c9616da0c2c667036211bc02f81850cde19142db418580be16dc333811503624f9407782ed056e0b4c1598421111204442b2805f0a6214ac9be856306a233c40c2819728fe091a114c21704520a1e07f80fd128d091e1198739050e08ac10b8ec3077e3e0a115c22b207203fc07e8083065a2bf2119c1131fb63efc7a882471f9d065e3338115036218fc29582b300be0adc67881850a6210842b1835127ca15949be926d05da22240888799032e044c23a896a84573efc0c68fce845333447ab419781de0444114824b04660a1c11583bd0ede40e40cb42879f0e419c8458247831a085a119d0ed1f06438c7f583f511a908aea1083bf06f2031c772422989ea42c485790ad06f2043208ac55d0aa209dc013846f022a091c29586450c96) (ReplayFast.packedGroup 6 0x123c46d87d5068e0d74129864f01b6113441a8dcd0d8a45b48bb833686bb11ac1a5c5c705ce19a43ca879f22da0c9437e823b0f1d0d1e322863f0a56094c8bf82a50687516c683421f84a602542ed8111089a3724152421d895e108446f8549038612da0d2c083193d02de0d2821d043e02da19bc755274618220e1c5bb03850cbe15f9270865b0f443414329982e22f45394323a19642640c69060863b424c861818d20ad02161bb808486370ddc28f431786ee0f52184c37707b50c161bb834686030ddc1b142f986ee0d82179c37706b90bc61bb835e85db0ddc1e940e78712039a165c38701cd0b1e1c280e685830e0c07342bb8702039a153c37f01cd09e61be80e6849f0dec073424d86f2039a116c38b01cd045608a9138801f08b40074249870a323a123d40d10f508ce2da831c838b141c0e2422987fe3432107c4db28ed07ee3b0802683d74f9401341d38602074a0f4c47b0c15073618b84a2835b0024197418183ae12c20bac1d70aa505ce9aa949701d104ce17e87c317dd0486011925c80f304cc20e8485093204cc355841d090a183421d89a1081e01e496381330c1a05d40f58765024207ec14b41378cd607a40ad412f85ce1964097872881db052c02480ec82430484099c1fb0279048620e86ab0c1a1144090864d0bc64f94242849908da47a2090d4190d5605d428092f8822b40541fa9158807f144c03d886a806f419c745819921610066102821114f100563a481f6801b003400a808a801f442c87e85af2169002e01380190ade159432f82f307fe045400580c7092a19bc2ac8037001e4a34062803f039e0104099842706861b84073808b00de0482099d205004e0e5420d934f108a0a9c07285e0807f197c17983ff004e159408a800b003212542b7866f0ab200dc007928d000204ec03f8a97035a4854476803f083608a201fc2cb0352168c54b80e7084e0d0c20083fd0a2a01b4126803f02430ac40b94037873e1502007c01900160bcc1ff80270cde4a342b780c7027604542b2800f035a073c90283291ada1c744b5400f806e0bcc013800b018a04ec08a85650b4606a4007829d221a06042d89100806f0bcc1ff8027003219bc2e3800b018e04ec03f81150aca00dc0e781a9035a04cc20d81210ade159407281cd065a146c17c81370d3a263a099c11505e60ffc01380190cde125400580c70002197c2b78037039e2a5c90a88ed059615940d681a9251a031409d80e7084e10041fe851500da04cc01f851902e607362b7856501ca0cb417983ff0cde171c2b282f110ea254a01bc2f307fe19bc0059205041d00660138565022a002c03f813b18fa15bc17983ff0cde171c24c8481045215ac66780c7018a111464b81970242036c0e680190a8214ec77c8dd5010e051ca1481f70c66036407b8036824308cc09086bb0d7a45b43a584ab11ea13145bc423382421af420686c70e462d8c6fe87f1130d08a61848e010575083e880883d2175006617980270aca04540058c7d039a01fc32f813b003203dc942811119960e84007850b006f00dc8ae413786420be201bc047006e33dca3940198002006403792ff085204dc7ff900d1fc23f4c784834b202904de0fb8f2501fe00dc4978a811506146c8ab40198742039c09b8895053e0a743758018839b02a404480410086008c0e780e726aa150411981a9026e00662d180a5003102564198ff080231f9c074400b80160044074856b022a159404a85050a7507261ff899f004d0256005801100fb0e8c107401180160ffc01382f30cbe004406484950cde15642b580910002115490a923f004a02fc04a8a9900f902560138565002204ec1ff82f301920734054866f0002125432f809108aa516c08a856b242a17b42ac8025012a48fc00580bf039208a4127886f0ade0264123831b05f2260419085a50d3a082449b4247804e18dc176884508c21c643fa422984460b1c03ec40100f902fe289850703a902562b582f3001e1f6436d4011802202fc04a8001017606a42b7811507fe0bcc054841718d21564481866e802308a404a80bd000202ec013813b0352002c08a802108c6092414c80110222106c203824701cd00461ff82f3018631a43378011259e17b2124c095017a02ec0108463045202fc01382f3027615bc08a83ff0cbe18cc2ac834302220a7436d825304921362120ce911fea045c7c64229817e025400080bb0ade0ffc32f80ef08ee516ca0f8454817f1254013401185e60af41118010814b03fc01b409587fe0bcc3378095014a02fc03a804907fe002c05280270ade197c24a80010ab20edc22a921507ce106c0a2c14501cd029608a83ff05e6049405281ab039e1fcc337824100210256024800b022a009c2b283ff05e6197c1608229012a12543378455242a0f9c20d84010a820752114c049017e01d4114800b03aa0b0413c85dd004e15941ff856b058215bc08a865f0a8214ec20d84b306090c2607282ec84f3009c1ff856b0ade045432f85ed267616f41db85348093006c00a80be80170bcc2b7822909ca01240f1800b06b108ce0548783029508a61ff82f30cdd053e09d8026822b009c179856b278a15bc13c802705e60ffc08a8871278a191c0a780e981d20eac073414f804e22242b293e5278a15bc07782f307fe04544388647027608a497f829718fa))))) (q (q (q (ReplayFast.packedGroup 6 0x40435c86bf01fe08c4085c8a91a1e1b2a080c013016203fc07c8107060e009c08086110f5222a40a9410188ea004c2578100820f11d400984af016204dc361860901fe040207cc475002612bc09b80fd01f21b0c3048101810604fa07cc475002616dc09b825b2712044407e80b103b602cc07c86ad02721b543a981010d4903e60b88fcf0c963f4a058c4750b6e14c425781370dae1994058883502224e2440881e5018a076a058c1370cca1b5c23a88db1152059c3b382e10e1d004e23a81370afa042c00981b1106a02c414a80f904d60c1c0a981070e1e4e0c408410788f6041c68787cc820f05c408341538df608c468741079aa63d9207cc6bf0d5a172408386d6816311d40858013022220d4058821f05d232d415e80f90a6e0b7411b8173200e40341268ffe81f311d41ae81dc816304dc00993bd036209ec2da841e802711d40858137061a236c95f8293115203e4009835501ee008c09093a902a6069431f80b0834b04dc01384410d721b5c36186cb08d632120a9c137004e1bb4406872504620b5a058d0b3004e02c40718f630892054c1858231293a1ae2058c13704f21162009c30d257e0a4c07c861311b647dca538d950026002406482c3016103e615a848d01f20a12085c13708ea069418692bf0526185415a848d050a042c8fb41a58afa11d42da81a5093a103414a835d0c9d06962a48475004e069410f8295196a15e4a1f84e319c506962be81a527da073220fc4bd24c637420d2c475036209ec173844d0b6a116c326841f0349116e0d882e708d611e2206c4910ace07360d8813704f607342fe86f327061c920e6c1cd08b21f3422d8476839b0b840a981cc834b06940d0427b8d7e1ab420686ca83431e3c3b693830e2904de23a827b026e04f43ea80dd0362373436286cf22da1e8423b846304f611d409b813d0faa03740d88dcd0d8a45b423b82e7061e196410d81a08863107c78f843086bb0d740d844798b8e19a43ca879f22da0c9491c84778df635843e6422b804e08aa23ac05708ea11dc3d484790da608ea23cd1e7036111de23a81b123ce1b4c6b0868688eb009c34c813d00d20a3c17482210dfe1f4402b805080d3009c0344353804e1c0435c82e1086902a61a980a9019110b616d82ff063e1a6c390842d1a5d0c6e999831a88df20d446244678b6e162c0ea446396061e3a1b1c36305f111862708cce88bf03fc5b743df87be1d7221dc3e3172d10962d1843a80630c2c018440d88fe2a7a201c46d073a0e7c24c80c7088a46ea181c303195d0fde0d086c487d71544031427983fe1b2a138c7e50cba27a4304426b8d861f9422c93830c1107868e68546839b18248e887e48237119407283df08f603fc18584c529360fe43e086d30daa17fc363874b081a1d4c09483eb02360fdc13584d1006a09e418286910ba904de0e6854d03c1015e09e8057036204dc4bb883505ce100a02bc13d026e06c4333805704e2117a02bc7c5084a015a22fc13701de037441a81111eb911762d0845c88a3236c09e4137836204f424292090bd2157c2b0813683831afc0db86a4826f1214a0a9211241215f41738079026e07043c785cb0f5d070607e81c129721dea0e0c0fd29721e4c36e81c10d4904de173846b0cce20ec33486f70f3e0c946fb878f026e1dea224c5fd0d5a054c37d4059832601649ac87a286e713f41b9444780ce32da21dc83f21bd10e618e824d064510ae5b78b6b0ba62a92209c0fd15f910462db821903a9103e5e789f90f622d621fec873053d0fc68928eab01ce453a1f0c3f107c20b2c1638e8e87e3439474580e721f90f86743822d21d10f6e74990ef059644021eac64b0b650f4e24092e310be2e5a1e8c34101de28c47c7432d865a1a021e7c0e30c010ef68a5912905960b1c1268eaf22b6351489f43b7887210ec927840e876b36243bd4385a1fa439412790f085bf03f416f80e50f1d0b7e013891104bf03f43d640f5804e037407a87c501de15ec7dc40f5804e037412f80f50e021f3437e86c522da0e146b0870f00f21fa207ac0dd004e097c16f8df70d9e1e8407a425f92221dd2034c62304be1a6202bc57b01ba03bc7d8403b80d2015c01d43af88421b7a170c1ff05c10eae15992d085c3054c82141d384360b840e943a989ee16bc1bb43a5862606a46f943a389021074a3542a381de0a8a1c5c4c922910e267a18f0907ea3cea1c3c18d01990e1665687cc870722ac0fd43819162163c19d437f86fe2d82156c65d055a11621bfc14916b10df60cb8481078e50d21bdc00b18fd0dde1bb82f885e301841b182f086f3065c5cb4377a4660c221b9c01704ba1e221b1d233062d0d5e004835685bb19141dd41e582e2020c73041dd8c9e0b7468241db83ca076c0ee81d91fa9076e78181db1e1507967e68fe503ca3c121b0cff121e60fd4883435f84420bbc00081a9082e0c4c00e81ce868f224c68d91ba8687331c19bc69f0d5a27a435f42538686094a10fc337196a0a5415e8d370aaa087c29b835e843f087c09d88db0d0d087e14a8cb505d60afc19b88db0aaa04ec0d882bd1a6e0bdc247821f00fe0d1c1afc6550ca6070c2db434781fa14ac15285db115a094c06d8e16843f159c07e876b043e036c1a381cf269e1944226823129390d1e68d887f179603a219bc2eb196a04ec0d88295057a) (ReplayFast.packedGroup 6 0xefc019423181f20f2c222810684571a24372817a843f0bb48d5916e824b03e4092919a800f100c003421d87a6001a10dc37d000d080e1bc800683ff0d1c00341e58702001a0eec3af000d076e10e800683a70e8c00341cd8652001a01fc03f000d072e433800683834f0c00341b19162001a0cbc197000d06160c28006834f222400341a58a7a001a0d1c2c9000d06861678006823b047400341739116001a0b8c8df000d05be465800682cf18a4003415b98f2001a0abd36f000d055645e800682a71b3400341518dd2001a0a0c765000d04fe3dd8006827b31f4003413b8dbe001a09cc6e7000d04de8dd8006825f12040034127883a001a090c41b000d042e21080068213120c00341078932001a080c497000d03e6236800681eb11fc60140eb86f60f72070c0070676152445840dda0da19f205ec29f001d02ee14e8274816f125400340b1800e29ac21d409d83ee02b48e2810906261cc2049c13b000d01a627b836280bb019c27f817a80af14048e7405198b6001a013c007090214442898418802701bc2144007827a004c00f830f00ae0144003802700ba1c0430887ad1ad2086c0b7937080bb04f4009801f061e015c028800724a61bec09f87a88027198c0d8805700a2001c0da80130d2e01a402b80130d2e48e4362916700b901a63a3865b0df5015e049806900f2001c02b88db00a2009c5b58701116a1d62049c09300d201e404e88b5086e1faa04ec00700ae01a446d807900a208aa049c06900f2001c02b88db00a21c2444f870e80d30144034405780a2015c01380e100ae014414d405780ae004c34b8079106a044404e901f0b62404a028c13d115202c402880130d2e009c05b80bd0176081c0498634817b004c34b851b0c4502ee02b90dc816f009c35c82e7038102c605880b7022201e4028810723ce1b4c11d8686816f001c17792be816322a4009869705be02c480980b58b623fa2058c057203d025e0628dd080a3001c1778013004e01440d780bb012d0146003812d027a1f5400f82df061e06a402b8051017a37cc7698e651fd2407c0cf833680a3001c09e830f003e105c0d482ef000218cc74f81cb0fc5001e003813d003e009c02884350f5a0b8c0d1405180a2362434940518c460144003813d003e027416f8027115a208c09a86d322e24e9c34c409d80f211ba028c0130d2e056c106866a800f001c028865d004e024e1da880480a3001c0ad805700261a5c013866b00a24ff43f6405182b6004c34b87290f2a1bd433588d102aa055c0a082e300ae0c1c097879d122215fc2c080db016e4ff40a88051000e027404987ae80a3328433b4007994219dc0ad802700a22014058860905ca001a058c027100a0c4465a883108b101460ad80130d2e080c028831100f232d42378c87024203747c0405182b60b8c0098697016211ac05a80508163004c34b8027020e1844080830d052603fc09386150eb101de2d590de80bb5004028405780ae141c09e80b100ba007c14994a7030e347c45480f109b10176058813d00ae4e241878cb500ae141c39880eb00ee0344058862d027a004c34b802701e21b046d8820d05be1bb402e82aa81d7015c2838731001248849c480b1027a009c3ea9257190202b411940b180ae141c0098ed880af04f407a80eb00ae02c426b80c50026294407c8295256e203c19c86b504d503e60588057018a2944175832b0622167c35a866281eb03ac228805681d702c426b80c50026489429d850301d607dc013813d0d6a1bbc15640eb802602c426b853b0966031491281f70a820e7c07a87ff01d503d60098697106a044419f40eb8d6a09c202bc05701d604f485d8293052a03d2075c13d294a009c0758829067103ae009869710a619ac10685fd101a0c3c00f82df026d02c609e8027016203e4085801f05be04dc075861100f211bc0888fd91cca064c35c40eb816203e4085801f05be04dc07581390f5104fe173865904360fdc91c4139996a0ada075c01f0c5a004c34b807900ba32d424480ea826f009c6b491770da645c434c872902b5042e0588137021504060098697004e040209bc4d30526004c41f9240821702c407c8027021601e42378835022234cc65a8fd91cca064c36586c30d7e074c35c410b816203e40838013196a20fc2d1842521563acc0c9827a81f30c9c1878311061a03e2083c0130d2e009c12f81018c221f6c40240f9998e1b0c009883f0b461ad40248e2305be4082058c0b101f20c44186834281f303e400980270d721a7c38586cb05aa0cdc26b80131b2103e666380b180261a5c013832701620b1426e92251b22040407c88a9055a081c212410180261374912854300ad03e613880130d2e081c84290df0b06069a058c327002601a4147833709ae364202bc013004e3c3a009c13d00ae11d400985b70162087c14a82e9196a22a415e81b108d60d2c1dd40b188ea004c25780f9010602c408081b111b6491437d87cd08fe234c0d04101816204dc0138101100a182422c830b08fe343a080c475002616dc298816701f2040423a80130b6e14c40b38353016217f4392847f05ad04060ff8265208502c607b80fd08ea02c43c8868681f302c423a80f901ee03f43c886be81f31ab423f830b004e1ae407c86bf11a61a9207cc02702161ae2058c013004e02c407c8107060e)) (q (ReplayFast.packedGroup 6 0x4a65b5846b05ce19a43ca879f22da0c9491c84c51549047e014853704fa00540a8861504ee13844644119852603d60b884df03b501d61858331098900a603a82dd08ae10f40e580290a6e017c00a8093095e09f42be8431023e12a427084df09c61584074853902a2169c03f80c501121b8c06385f307560a5c3de863312da036c07a8b6b02324cbc09a40f585fa03d408ccc1702322ca207ac0f50ce5047e25781cb00be068c92d40f590ba1e9a03ac02900be18b407a85f3095e15f403a847302520bf408f81c105fa1494362916d0d52483459c41c198820fe4618411f885a19e43d38289023e1b1c4714129802a12bc2be809300be2dac09481c1026904a65808b790f022e0a03ac015027601d40ee40f582a2171c01480f50252017c31684af0afa10b416c825905132cdc08d8b2e81eb05442e3802901ea04a602f80931b522daa07ac1510b8e00a402f80f50da636a4a398c4081eb1b1c6d48129186100a6014807580be024c257857d00ea068c07a8b6b0512310416c8c7118610a2616c82599ac2047c36986c71bee307a07ac1a300ea12bc2be809300be03d421681c188fe047c0e040f58346024c23580f5170603fc17394b916f103d617e81a301ea01d20d1c01510ae14dc13e84af0126065c226815100a2142c670829681eb068c07a88d31841068e29b856701fa15d416d8015095e51cc06786d322e219a42e381511a9e2b6c2e182ef06e2232203ac015095e15f4049805f00ea2ca409ac42d061611fc12c916d22ce131409a867303462bf212cc6c50dfa2bea03ac01516d62d2417e82d900ea1b146fb8b2e80eb11fc8b69167098a04d433981a3166d00a604c8015032e14dc02f807500fe00a404980c501120774257827d043a4fe416e925b0b4e10c41d5843d09be1ef414b8147238e036c12c828905ca0b8c5b5894d0ef2275a172c0a113b10b8e05087b313910a2657b8b1b0f662c6212cc2590512046607e811885134cbc5f642599222028450541dd80be12bca1f944924b618ac26f8150805300540e580750132077422281370052044403f853700be16a404980c5095e224c2c2857d04b206ec4f28a03193e273408f8a1284b315f42398259219e03fc7ee8fe302b23c1212cc1c11a22300a0e0cb6b16de234c57e4075813214dc00a8165019212bc0e08075039610a20e0c0150a6e0594074805f095e1384a24858a834b14dc65984ae834703dc2f98184828300540d14127a26e450c163911c821713bc2909235002d029607f841305fa1f0c02a8c1e802b0054325810b024e02941728141229e3aac0738259224905060558259015102ae16582c71d6102a674e822d2259029600a810b0c960a6c06f82c2802b049c085830d292e0b8c00a934702890056085830d061e049ca4b863f0c8a05041718327026e112c1d884d7018a02ac068828903d6341c25380250ae61404054800d034a00540e080a5221d0a2607782ea81570a2405587fa85d7070417580ff11a90c9e063830f824e042c186949705c60512186c10b05c60f840938877061905060a0810b05c60c3c1f0431181fe03f459941418216049ca4b8140861f0504172c12710ed097680982c7203d0506171810b05ca050413541c19fde3fb41268fea82830c3431f82e505c6042c093830f028207040a2807f06220a2416c90ed210e327c12e8b2a8623042c1718127028a211c1d383d511aa0baa0e0c63f05c60c420a0c12701fe0c3c186863f0c8a0b940858327028212340e082d9065205245f08dfd0d8a22fc310432997a6307c3519100864f044c0a480fd16550c4687683f521c50c3e07f830d0c7e191417280930216049c2098b5b16de0a24246814901ca07045c086fd0d921d341f7842b279e1abc94e944a861b042c17182c285d73e1c7c1824d1f090b96171810b028a049c085934685c7037c17182e502160a6a171d2a5041e0b8c26c42e98a024ad2172c12702160962135c26b20150b8e0938023021648f416b42e195b2046c5794253a2fe094a0afd16f2362057a16ec12f0242041a160c2dd058243c411690f485830b0415d90fc85bf0f04a1a42d785be39d4988829a859f0b3c65442c385ae0b0a16fce7505be0b5e16b824d058e450a16fce7505874494161914e859f0b3c21c82c7054e414a14dc2e105360b7c15d8eb085c3453c89b82c11d550b7e153829a85bb3a2c74482a71d1d0b5e89282d5a23a0a9c896423b853a0b541c24237847608da15ac29f05690b5614e82b4847708ec12682c721950b3e0cd8438859324d4102820b13650b0e1279136856b0ad412682c721e90ade82290ad21d60e1c84342b5a1d20a9c87142ad8b620922155c4db06ae46ca13cc62f04f109661b7825909520d5a0d0c1a10b3908de11b90d08537450c1168ea48437086c1de829580864f22147c29f12f60a72142c093050a30ec627889f170d0a165ff827b822a0e2c2d884ec8437086c1de87350191086e757821b045a020c061828500ea4db41de92fd239a46cc86a91571de2428483481bb04f5086e1428e09018601d404d83bd04361cda142d13f0576452a13dc5af244d09e62dc8372806713540dd803284e350e45b34269949609a44d741a182ce0684973426ba0060934809426580fe4b34116888684bf12f4151423ba17e430c15390bc846f431c12790be8067) (q (ReplayFast.packedGroup 6 0x158c60b40f78142158c07b803f025618b421392110ace05544f2814915c2047c09981b71402080414e90ba82672c742c48b26814304d409980a1007e04ac6c482d901ee18b4213921123ce480458e4135825602846c4804517f10286099804501422f4460b8565026a2832050c133008a02840e682fb0d1904ce0228b6d026602845b54133808a2db401f812b0cce04cc5b04149a4222d840db8af88143055401f8565025618b40a48b59148e08fc362830722da1aa45b192110bae50d45b080ef053202820a4c03f01ee04ac31684270aca0b640958155007e18b490885d7286a2b84077829902922f140db8b0e82930284500883914d102860a480e51f050116022812b0126158c67682ff0f861ecc5fb4045814201140498b60808b0284022812b1b12024c5b5413381ca18b42e5939311761e6c3a683ef058e44048a993a11f59028617f87c305fe011402a8bf6808b0ffc2b2813305ba053ca1a804505fe02845e28777140102862b283ff02660b740a79435050601161bf8b6113b62d6407280a11f36011477541338256024c0a682d9050204ca0a6cb61055e2d8a09ac2fd0eed03de10d803f0256024c09a80f905ba158c07b41358126086c01f8197025604d409781c919da0bf416c87c3063e1e945fc4135826a024c10d803f02562d8c5e382fd01ee1ddc2b28a02826b024c10d803f026a2db445c8bf8826b04ac34e8093043600fc08c812b825604c600a8029043504ae095809316d104ae0958c1502aa29c417d8bf5026219d45924131a42204e435b8bfe82570c645fa828316d1047e539858914d103de07b8c0316c61ecc60040f781ee04663788b6c81ef1bc444f8c1681c70bf42c48bf8816730fc1418b7e812b109c10d409180164baa038cc2d0f862e2a031c2130e06108c0cd821f077e3b9a01fc09101260424014803f0a5a16d414f81670d06091c159806300e2159c9f68007031e0a8a038c02902120244049803f0a660a7c29685b502ce1a0c15980630af60f4412380ef02aa19c42d482a300e2040404a83f30c2e133c152854502324fb40c782b7072e031405990b71e6e43dc847904d0416040a059c0b30efa1cec3a2830921e213dc17940b38b0e128427c8884812b0acc08481e50222038c04a80c7065d01c6084803f0b6a091c048802901260a7c29981e501de16a416e810702220e7c1c982411102098473184f706ed018e1ff83ea807f042404880ef01260554014803f0242018c09c81110532216420f8217050e3d42031c5b70b2609f400081090122024c0aa867b00c603e42af85670ac607f40c082f50b86079a031c071007e0554031839b09c2078c07b835880e302440498029053d018e01f802902aa02442db8593020201c4090827d00c64bfc6ba81d480c703bc20f82a3042e018c7a88235050d00fe2db85930212024404981550052054c09e8107032e046401f80e924220534931829904bd01c60aa837500e2048416e815302320e82038c155031600a4048809326820dd408480ef00e204440f2836d0aba137c22080b281eb2dac57e842f16dd038e08481e5289250fc92d862702cd0246049809101c60484299855f09c2158408f807f0aba03d4094c9e5193d047e2db81d5026203f6a3f84288123000408480e30242024c0aa86610052079414e81290b1e164c2da8025044a02440ab82b304a616f407e811f0192040447f411f8002052c2088113878e0d6207ec121251a0e5406280c70212055442c802901260a7408885a900be04ac08980fd0e7203fc08f412b8ace510c09a40918252163c2c98025044a0e0c2da810902aa079442c802901260a7407181210222000433085a90cf6070c2e0812b05de15e408083c70302024409880c5072a510c02f8135897a0a1a098c411019104ae084832d1bde3412094c029012604240f2829d01c605540b386830b6e0af4159852d073e0e0c8de8e3704a203b468d80c8823f0a1c2098205147d038e049810901c615840f280290665038e0848107027a054c014922b287e038c0b3813902ae16d492d82bd056600fc27183ed04ad038e084810708ae054c09e809302aa00a42f9811f01c604a44f2812b0d8a1b1c8b6870d0e422da417e8c1302aa033c5ff9211164a0c0c07e826309360764538412982aa0424083813d08ae024c4f2812b0d9e1e849ca8b6b05fa0b2423840e381c62444508411f82a6039407a411988c247840f180f78296032207ac15501c627743eb8a1081c72d840718a63114229ea071c8691789033609092fe8167033410b8fb51efe3bfc7d588151f45017e7f58ecd1fde3fb40b58f06805300a40b7817300f214dc00a803f99e64784665402981ea00042578029023200540cb805f0522047c2e384df0c7a00fc0e581d305ba061492d843f08ae069407b826f04e606a422981f305a602cc0718129079e04ac36286c922da1c1c09a8239055204c209ad17715e504a63d98837159d038e5b583411a5100fe08f85c700520a4408c805f01c600fc5b58aad05ce20da01fc0e3023e18f42e3802905220b6401f8ae5026a51cc23586d0807f0b6402f812908fa0bf401f4129906e3102071c11f0b8e00a414884af0afa046402f812908fe344201fc0e3095e00a429b801501fe526c70b845700fe041c0b2803f034a08642058802826b017c31682e115c5) (ReplayFast.packedGroup 6 0x7c02f805d003a433c1dc82ed0e7e488c86a90c9018a0f14795401d818a0034012805f003e008402e83a117fa01fc00e80630f7e3ccc88190f302b243ea00ec0870246318403f806d1aea060c08a819b01720d841368267003901b61d08063867a2004449800b01260b441ef8c9f05ce2e2200fc06d0be60034012805f0736017403f8021018e04dc1d6844525de024c00f833b00c601dc1088207008e292403a8a4e80db0034012805f0736005402e807f0042031c09b83ad0126007c09c85a300c601dc1088207008e500c5264063802a0b442328c9f05420b640238b87171607a45be405f84360054213405d800e086c020c0150a810096020802480af00a4296853301e90106020839f002a010e02285408083008401280df02420b0a012c12f02750036012800d012601041cd80568083010c00680410126086c1a6802904fe0a74062805c8087003402085671126010c01284bd00da023c0454041835e024c0068021004a031402b839b069a051c02081f700ba017c03183e30439018e088800f06220ae47ed405f818a0084012800d0126015c02081f7069a01746b8839b018e1b8c06a8415053a0a5c0f5805f05660afc03184e9014a0d6c15880711fbe403c2d6901080e301c47f185ab1fc901c62d785b12039018e0f581cf10a1017e0f581f71ae24714428405d83ee0c4c1214057818a010c10d808b002a45d494e806d25fa0eac1fe84bc8083010400681af028e0c4c02b839b069a00942498800808303e4010800d008606bc1cd834d028e021c09183e900ba024c01286b31d060444020829d097a224c00585e7114a0a12020c0f90042003402181af07360d340a3808702460fa402e81111d061acc0208093004a017c2218141018e03141d5925f03660bdc038838b04f604541c48311032a20547e8405f81f200840068043035e0e6c1a68147010e048c1f4805d02223a0c3598093004a018c02f8ed480c7044425e829700bf088c4a180d880bb04bc1f180b10a9e0144303877e808300341a68493001a06bc0a3804102220c4c02b839b004a200202bc0051daa34b44494041818a024c006839b00420104276802503a20ee402e831303de015c449800b12e613ac03d805f01c60c04178873d02f2018a03dc0a51fbd018e079817b1e45017e0528fdc80bb00341cd802109da0d3401283b9092607cc0d4889300af410c6548cab05e20c8c0c8907c808300341a683e90a12473a006c0930019009e07f8412803f005414e8111004d003600f8021004a00341d08015053a0484088808f004f031c06280bb0622017a00fc00d010e048c0d7814701120c4c113801d003e096c0068021004a0e84090801503a20ee401384bd19520a7c1178585014e010402b916f0e561c9c031832300ba420a031c1912109015e0a7831c8083066c0c6820d02be424a013c0c702fe007c18981af001a008401283a10242005403f83b9026e25cc0fe87c90896152c01380410b0a015c09482d080af02f403b822f041a066c0af912c8083055c8e74027828e089c1d081210dc6472c06c80ef1a16009c0f880b904ea018a013c31328b900360108025001a086c16b8015084e04bc020884700da0cd497981370896106401386e30a9635c41098255003e0ad2020c021004a08dc16780410116510c10d801501260e9411d402589ae009406281f701a2141c18981f8804b09fc1f480568043047c0a9834d00f604740a4802102aa00941d8814d071a03e41a6834f02c24bfc69f81af012d05860a68e6a81a7034c1f34155823a047c03d814902a60534289854682a7047c03d811d0292054c1188513072a151a0a9c11f00f608c41ca8121260a03220a8c0f905b9053e0c8907a829314141c781370762243476c411d80f6047c08e838f072608c2069c29d01ae034c0ef83fc823b047c010928b09820e54400407b818e01ea053c21f063a06440cd907a80f701ec05383c901d1029e08f80a700f60e342af8466814f047c03d80c702a2047c01080ad00f6024c06380f901d213cc1a683c3014e025c97f8deb0292030c138826903ee142c0f68429059a1174472831081eb07f429d407b823e0e4c1c785051a8a008426b80250a9a152407a807b1a7e0d243e340f59a8a0b1204bc12f20e60da40eb88a68043008408f814f029a013c2a3407181ea084416c865700e1008608f814f012e047425483670096346c10a813708960ecc01080e926f2051c931822301b2054c11e402189520dac025850b002a00845ab93ed0b6e07ec42840219a3604dc1d9844b042a024c14f829d02c208f413793610041054e1378110823b0474271802482a3048497f8546829f14141c784dd004a04761d88d1b026d025e08f814f02a2025c64d811d088a04ea00cc7c300310546449944301d1025e2b689730b16144c04b81f6829f047c1ca812125fe374208ec1ff0722047208fc14f2992047c0f0414f823e47342f2411fa39a525c6a28505025e047c26e82c4823f047c29f414d80de4c5a0a4c8791bd616842d8884e8247048c2fa4135826a39a4821819f209504d609a8e8f033639fa09ac19924d504ce0b28121058104aea20871f0c6e11fc8b4869b0ae2103c6a38b0e823f005409d40f7802a056a03bd0d300ee4372071c06700ca3f32050c4ad22d50116049804501ee2db4050812b01c6)))) (q (q (ReplayFast.packedGroup 6 0x43e412690ee802f005c0628017003a4c4c00c8d450b6d006600b801d00de40ac10d80150a8200640119101221a0b1c87740238436005c00e80150a824c4c049828b02ee34fc2f286b5051e24b408689248043447489b90cd1e7a00cc776401d808a006410d80410585006614a80178436000c00b85170536006400e8eab058e3a7428b829b002a109c97e83f3080a3adc8e691d5098239f48ba82791d69007600180e7045a44944579155003a02bc8a9401d845a039c89292fd20ce067400a842707e6473413c909e8033005c28b829b0436000c254801901ce08b489289fd04c9006628b829b0a1e144c28584b5005a3aac6458eb31cfa3adc16385ab1d3a007475a84cb0c5e042c00c91dd0981007625484b5002a179c213835107fe0f0420040178436005400b80431d61005e10d801d229e005c95292cc802f086c0a288af22aa473484f91b3224a00bc0018083259a005c1ed80f10dca163411791d902ba419a00ec003003a00840a282cb2366045c94e8f9a80430aec001821b254a005408b92c31f49007616580a9003a1a2c132401d859602a410d8015084e38e414d802d025e0fec1e34003a026007480180030042008c80582bb041e3992011c0210006007415590028043000c00e9003203e08b41538e65029a402a00fc06106c5000e00e90030006406a00ec021004603e400e90211db603dc174401d8042008c01480071cca00bc7f48151003a016400f900a8053008419e82cb04d63514732401d80b60074011401382a203a400983a0804300ac01480208057407c76882ad1fd100a605a901e8043031c12e901f1cca008401783b9243646ac176402380423fa4011821b018e3b440148397055a407a014c021018e3b441df80c51e1a024c7f4900b004b05ac2fd8b588047008419e802304ba351413540239fd20e541cf900b203e20542d88f0d0492030476840219cca0b2c0178fe90042005409080250726008c805808107523b6c81040259cca0cf480f81d50072007a011c393201634848108091046500867f48e65005e0b2c19e80e90c0644242c68fcb18de13540cc8ed101863c3408283cc8007008c1a6838d07360e6466280b71a6234d40898399203e0e3480580230772404c1cd8e6500b600847ae802b004a0f9400180850d4e1d0c05a82ec804b112c1cc901f071a402c27880230772404c1cd8e6500b601a481080b70202048469893f307ce409425a84bb242a068481185a9099618bc18d82ec80470e6c73280211eba00ac1c6900b0732407c278901326863f2c0ce884a80430134294804d016e34c469a945b078d007e97f8fd8802319fc8bb400fa5524a64223400d82620252002c005014212d4256800d001e0044027834f11263b5400f81870312246a00fc165000a089417784bb096a12b400f891700ba05d403981ef0139007e14e8849261e23ec22785c4802307540668010801f00140508598801b00140508546800b0014006800300420594007801f00464a9c30180ef253a0a440dc40238006442200fc00d00060084002807d02ca003c29789730049003e00f8003000a0034010807d069e059426d809301f237540078023053a00a4449804b015a0d7c064804905ba4dcc3014029801a000c010816500fa136c00f8dd50589009644982c4803f000c00f821a80470a7c4fd818e803f0034010800300ae0592002c21b00070034010800303aa003400c8003000a024c01f8121002a03e405b808f0b6e159c63b850d006e4e7444982150ac60f049f3803b01a61152002c003001a166405b8019002a024c007829f053a0484001800d000a224c056835f019201241f381250ed2151a00cc003001a008414d4003808a000c00682c5002a1d5c00680bf1db1000e26e8015004a15040909225038a1d5c10a800d1a3604dc1d98053038e15bc0648093001e007c14f802310de08f400182f70032011c014845f2041014e68d84dd002a00942a081c50eae08540b4800d0192024c00f814a804b0034010805725fa0512011c4e300960a7414f823d04de36c200fc00f053e0a74189800d007608848c0802100fa04840ea84d7256e0a340118f1b0589003e007800d0042009400f805302fe05f40918ed900b9007e0068021003e14340be81231db601760ea88090269014e1898dd1031e10cc0fa84dd0a060b32012c00d00c6017c02e8021077200943b9805b00cd00963b980530049018e03184d71ba9019e85790b100d242da031c00f001a00840ea81351daa224c110818905de032400580ed1a39017e006801f1a26124a02ec00d00420ee47458e8900ba3a4427b8e7f0b5e0bb45b3873f24461c64179405d9d123a2c73f801f093e394440a8edb1d1d007e6e8935b031d003e006802100ba003c85b8e7f215e007c858400f801e3a243b9819f033243d40e2904680bb3b6c01bc00d004207546e8834d0925003e0128053006e04cc0078bfd0e322d9a029c95b075202040338e72806f07148f9803700a60ea2012ce91033e06640c9910b209a0714847401f80b600761dc8068801b003403f802500be007401f801f0126092c07f8cf70d5100a63db8b68803f009400e805f0052158c049803f003e1f4c3db80b2803f2dbc60f87b318410076006801d0126007c1088207148d007e02e801d00ee003400f80f9027e041a00ec021004a) (ReplayFast.packedGroup 5 0x3404981b10222009c001401785fa1f0c5f9401385fa1c643e18c1e801b1f4c38c800901f20b745f74009800e004c00494970019002600483f1015602a2009c21b001a101c00b400f800e0322006c007028a00260068009000e0a6a006c21b299a005a004d251247a002404d821b0202005421382df005a4a5400b4007801a086c04380c7018a003c0098397073a00640038eef226e4494880808d00c200d4953801b213e33ec0878111028613fc065825b0455001e006821b00260e5c1ce80c71de6001c894401b832e086c04982dd076e0144320829c8033003400e800d2295004e006914b001a456c006821b011203140199213001e031c00c801b0722011400985b10561004e10d8ee3218a00a412480130b52008a00dc21b074200bc86684f1003e056402283b923c201dc075815b239d00667c0803b102a0e447d24007877e001a007c00d018a3d12006c00f004200341cf800f229e0e6c8928e1d1c3600dc0908089010e031c08080b7021e3bbc00d80d7007211541dc941e801f031c01b800f001a0e6c090839f010e0314087801901960184012912d1dea00d41df808d003e00ac18b4037818a00da01dcf9b1f6e0ab47634037801e000c032800d07360e7c0448087018e026c01b914f224a3cfc77784f100720ee401d873d05f100ee8a790d302f21a5449c948f213e419c271874f0a1a16dc0754039806a133486983050e5e1ccc358869528da523c0da93f920cd00de0328019004a44b477a8035077e0234178801f062e03ec015c4a50379009627888150f0a007a00ccf471e623aec1568f38801f00341ca839b073e44dc866911d22860ab4015400d801e005c73a800d067a00941268127007a3bb401b8006801f4a1400b400d804a005c73a800d01be0b52006c20f002e39d4012800f018a005488e8f3900c200641ec873f2446150400683f308120d9427d912e803316a42a0400f802e009473a83b91026006400a80171cea0ee4409911d084e0fcc82f905d218a01ac04592a7212a0634007825b24ed009601280df2249009600b8e75226e434c00a824f229e417c83380c71dde008489b824f229e06ec081909f09ae51ba010c0c51e7d001e04c833d000e0e7c00b8019049a417c95390cd213641940c680c50041001e10d8093000e031489f90db004a3d1201bd1371dda0efc88e401d802e00dc1ce9129003a080c00180c7000e3bcc1df9260806f0314019d15b1e8a007486d802f902a44fa015c0c71dd9007600b83970722031c00e402984920ab403b4023806a0ab41df91851e621cbc04686b1014606d42bb813d068900768a5912922b6436c1568ef28033)) (q (ReplayFast.packedGroup 4 0x48400a813d05fa000c3e18bdb05b2510439086c705fa1f0c00780150026005c4908819105e1f7c04c80db0012048409e80030126284456c812d0002224438d8a7b02c64d0c104800d053a1ce200ac01705fa0b643e18019002a006a00cc2fd00061f0c00b8bc500160bf43e1809f1242284a009c00f002e069c03c80190422004a00cc2fd00aa003c03c81a7002e0b6400c801b8006024c0958bec80330bf42388079034e005604f8c308027000c3eb89a5013e25d2007c00f002e0bf416c8d170f8600540058019013e004a00cc00317a5005616c80031a2e005404f8bc6802b0bf402a8c408027248450d400f800e1f5c00940078212000c005814107ba003c08880070452152406e4007800e024c077829909b1003e003800b0212000c19d809101c213840ea821901fa003a006c009024204bc11082ef0126187c18a88650d0a34ec0d5824514d60f5a001c00d0126000c008cb6b122203945b0400380120544001800d000b024c5b14003800604f400680930232000c2b18569001600340498009000a2dcc5ba89dd03d60d040778aa3000e06b40b6939912a5001607f813d0016199c0068093023606fc4f34003800600240498563002a001c002800d00320c84005800d0126277c5b7801117050066006809301fe2d8a001c5570ad2) (q (ReplayFast.packedGroup 2 0xc2c26286d30d8e31544f1800b16d6033c5b94009800e0014000800301262d645b68469061600c4378949b16d62da40f58aa0800f00141f980010126001c0084005800a0004049800916c6048403c813d19e90016000809316ce000c0498009000a0b741ff8b6b16b2024c0188b6c80030bf402a8009001e) (ReplayFast.packedGroup 0 0x8a000c0498001000a001c00486371716)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31956 : (runProg 6 (evenMask 217) (s31956,get4 s31956 0) p31956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h39 h44 h64 h72 h76 h79 h80 h84 h88 h103 h104 h106 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31956 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4366,Z7356,(R u1 Z3 1)⟩,⟨Z1203,(R (R (R Z5481 u39 39) u103 103) u106 106),Z1203,Z1203⟩,⟨Z2220,(R (R Z5826 u39 39) u103 103),Z2220,Z2220⟩,⟨Z3018,(R (R Z6598 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z149 12),Z4532,(R (R Z7571 u44 44) u88 88),(R u12 Z149 12)⟩,⟨Z1406,Z5573,Z1406,Z1406⟩,⟨(R u109 Z2409 109),Z6008,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3260 u128 128),(R (R Z6821 u88 88) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u12 Z522 12),Z4716,(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),Z5662,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2602 113),(R Z6202 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3547,Z7054,Z3547,Z3547⟩⟩,⟨⟨Z981,(R (R (R Z5394 u39 39) u84 84) u103 103),Z981,Z981⟩,⟨Z1825,Z5741,Z1825,Z1825⟩,⟨Z2794,(R (R Z6446 u64 64) u128 128),Z2794,Z2794⟩,⟨Z3830,(R (R (R Z7237 u64 64) u88 88) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4414,(R (R Z7394 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u93 Z1281 93),Z5501,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2285,(R Z5842 u106 106),Z2285,Z2285⟩,⟨Z3046,(R Z6632 u44 44),Z3046,Z3046⟩⟩,⟨⟨(R u14 Z267 14),Z4572,(R Z7612 u44 44),(R u14 Z267 14)⟩,⟨(R u29 Z1468 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2495 49),(R Z6056 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3341,(R Z6849 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z5326 u84 84),(R Z7742 u104 104),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5682 u39 39) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2650,Z6260,Z2650,Z2650⟩,⟨Z3615,(R (R Z7094 u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨(R Z1014 u28 28),(R Z5414 u84 84),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1865 u104 104),(R (R Z5763 u39 39) u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2836 u103 103),(R Z6484 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3879,Z7259,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4447,(R Z7510 u88 88),(R u65 Z64 65)⟩,⟨Z1342,Z5527,Z1342,Z1342⟩,⟨(R u109 Z2317 109),Z5862,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3087,Z6696,Z3087,Z3087⟩⟩,⟨⟨(R u72 Z380 72),Z4620,(R (R Z7645 u44 44) u88 88),(R u72 Z380 72)⟩,⟨(R u93 Z1491 93),Z5619,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2518 113),Z6096,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3437,(R Z6905 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5350 u84 84),Z7785,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1729,Z5701,Z1729,Z1729⟩,⟨(R Z2679 u84 84),(R Z6360 u28 28),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3690,(R Z7154 u44 44),Z3690,Z3690⟩⟩,⟨⟨(R Z1119 u54 54),Z5438,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1956 118),Z5787,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2933 113),(R Z6524 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4274 u84 84),Z7310,(R Z4274 u84 84),(R Z4274 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4488 u106 106),Z7533,(R u1 Z101 1)⟩,⟨(R Z1383 u28 28),(R (R Z5551 u39 39) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2334 45),Z5976,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6766,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4660 u106 106),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1507 29),Z5640,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6140 u104 104),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3496,(R (R Z6971 u28 28) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z926,(R Z5376 u84 84),Z926,Z926⟩,⟨(R Z1788 u39 39),(R (R (R Z5725 u39 39) u103 103) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u118 Z2773 118),Z6410,(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3759,(R Z7203 u88 88),Z3759,Z3759⟩⟩,⟨⟨Z1161,Z5459,Z1161,Z1161⟩,⟨(R u109 Z2121 109),Z5806,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2985,Z6562,Z2985,Z2985⟩,⟨(R Z4312 u84 84),(R (R Z7336 u44 44) u88 88),(R Z4312 u84 84),(R Z4312 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4374,Z7364,(R u65 Z19 65)⟩,⟨Z1210,(R (R Z5485 u39 39) u103 103),Z1210,Z1210⟩,⟨Z2225,(R (R Z5830 u39 39) u103 103),Z2225,Z2225⟩,⟨Z3029,(R (R Z6604 u44 44) u104 104),Z3029,Z3029⟩⟩,⟨⟨(R u72 Z180 72),Z4542,(R Z7579 u28 28),(R u72 Z180 72)⟩,⟨Z1410,Z5578,Z1410,Z1410⟩,⟨Z2435,Z6024,Z2435,Z2435⟩,⟨Z3319,(R Z6830 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z554,Z4726,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),Z554⟩,⟨(R u29 Z1568 29),Z5667,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2612 113),Z6222,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3568,(R Z7061 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5398 u84 84) u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1834,Z5748,Z1834,Z1834⟩,⟨(R Z2810 u39 39),(R Z6454 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3857,(R (R Z7241 u28 28) u44 44),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4422,(R Z7490 u28 28),(R u1 Z36 1)⟩,⟨(R u93 Z1293 93),Z5508,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2293 u76 76),(R Z5846 u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3050,(R Z6646 u44 44),Z3050,Z3050⟩⟩,⟨⟨(R u72 Z285 72),Z4588,(R (R Z7622 u64 64) u128 128),(R u72 Z285 72)⟩,⟨(R u29 Z1473 29),Z5605,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),Z6066,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,(R Z6857 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z5331 u84 84),(R (R (R Z7753 u44 44) u64 64) u128 128),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u80 Z1644 80),(R (R Z5686 u39 39) u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2654,Z6278,Z2654,Z2654⟩,⟨Z3620,(R (R Z7107 u28 28) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u93 Z1070 93),Z5421,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u104 104),(R Z5769 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2840,(R Z6494 u28 28),Z2840,Z2840⟩,⟨Z3883,(R Z7268 u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4454,(R (R Z7515 u28 28) u44 44),(R u65 Z68 65)⟩,⟨Z1348,Z5536,Z1348,Z1348⟩,⟨(R u109 Z2321 109),Z5866,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3094,(R (R Z6706 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4628 u39 39) u103 103),(R (R Z7653 u44 44) u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1495 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,Z6108,Z2522,Z2522⟩,⟨Z3454,Z6918,Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5358 u84 84),(R (R Z7801 u44 44) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5707,Z1736,Z1736⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6368,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3707,(R (R Z7169 u64 64) u128 128),Z3707,Z3707⟩⟩,⟨⟨(R u118 Z1131 118),Z5443,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1969 118),(R (R Z5791 u39 39) u103 103),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2949,Z6534,Z2949,Z2949⟩,⟨(R (R (R Z4282 u39 39) u84 84) u103 103),Z7318,(R (R (R Z4282 u39 39) u84 84) u103 103),(R (R (R Z4282 u39 39) u84 84) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4502,(R Z7546 u44 44),(R u65 Z115 65)⟩,⟨Z1389,(R (R (R Z5559 u39 39) u103 103) u106 106),Z1389,Z1389⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5984 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3181 u64 64),(R Z6795 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4670 u106 106),(R Z7691 u28 28),(R u14 Z478 14)⟩,⟨(R u93 Z1527 93),Z5644,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2558 113),Z6156,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3505,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R Z932 u84 84),(R Z5381 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1800,(R (R Z5729 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u118 Z2777 118),(R Z6418 u104 104),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3771,(R Z7208 u44 44),Z3771,Z3771⟩⟩,⟨⟨Z1170,Z5464,Z1170,Z1170⟩,⟨Z2156,Z5810,Z2156,Z2156⟩,⟨Z2994,(R (R Z6568 u64 64) u128 128),Z2994,Z2994⟩,⟨Z4326,(R (R (R Z7342 u64 64) u88 88) u128 128),Z4326,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4386,(R Z7373 u104 104),(R u65 Z23 65)⟩,⟨Z1219,(R Z5492 u106 106),Z1219,Z1219⟩,⟨Z2237,(R (R Z5834 u39 39) u103 103),Z2237,Z2237⟩,⟨Z3033,(R Z6616 u104 104),Z3033,Z3033⟩⟩,⟨⟨(R u65 Z227 65),Z4552,(R (R (R Z7587 u28 28) u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1443,Z5586,Z1443,Z1443⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6034,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3326,(R Z6835 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z5313 u84 84),(R (R (R Z7731 u28 28) u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1583 93),(R Z5673 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2616 113),Z6238,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3575,(R Z7083 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z993,(R Z5403 u84 84),Z993,Z993⟩,⟨Z1848,(R (R Z5753 u39 39) u103 103),Z1848,Z1848⟩,⟨Z2817,(R (R Z6462 u88 88) u104 104),Z2817,Z2817⟩,⟨Z3866,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4432,Z7495,(R u1 Z40 1)⟩,⟨Z1316,Z5515,Z1316,Z1316⟩,⟨(R u45 Z2300 45),(R Z5852 u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6658,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4594 u106 106),(R (R (R Z7635 u28 28) u88 88) u104 104),(R Z298 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5609 u39 39) u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2510 113),(R Z6076 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3375,(R (R Z6873 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z5335 u84 84),(R (R Z7769 u44 44) u104 104),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5693,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,(R (R Z6290 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3639,(R (R (R Z7117 u64 64) u88 88) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R u93 Z1083 93),Z5428,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R Z5773 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2859,(R (R Z6502 u28 28) u104 104),Z2859,Z2859⟩,⟨Z3927,(R Z7275 u44 44),Z3927,Z3927⟩⟩⟩,⟨⟨⟨Z87,Z4466,(R (R (R Z7521 u28 28) u64 64) u128 128),Z87⟩,⟨Z1355,Z5542,Z1355,Z1355⟩,⟨(R u109 Z2325 109),Z5870,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3101 u128 128),(R Z6737 u28 28),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4640 u39 39) u103 103),(R (R Z7661 u88 88) u104 104),(R u65 Z434 65)⟩,⟨(R u93 Z1499 93),(R Z5632 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2530 49),(R Z6122 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,(R (R Z6931 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z883,(R (R (R Z5365 u39 39) u84 84) u103 103),(R (R (R Z7814 u64 64) u104 104) u128 128),Z883⟩,⟨(R Z1759 u106 106),Z5712,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u118 Z2762 118),Z6390,(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3716,(R Z7177 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z1148,Z5449,Z1148,Z1148⟩,⟨Z2044,(R (R Z5795 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2964,(R Z6542 u44 44),Z2964,Z2964⟩,⟨(R Z4292 u84 84),Z7323,(R Z4292 u84 84),(R Z4292 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4510,(R (R (R Z7551 u44 44) u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1393,(R (R Z5563 u39 39) u103 103),Z1393,Z1393⟩,⟨(R u109 Z2363 109),Z5992,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,(R Z6806 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4683,(R (R Z7697 u28 28) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1533 93),Z5649,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2578 49),Z6178,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3528,(R Z7016 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z941,(R Z5385 u84 84),Z941,Z941⟩,⟨(R Z1814 u103 103),(R Z5733 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u118 Z2781 118),Z6426,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3795,(R Z7220 u44 44),Z3795,Z3795⟩⟩,⟨⟨Z1193,Z5468,Z1193,Z1193⟩,⟨(R Z2162 u44 44),(R (R (R Z5818 u39 39) u103 103) u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2998 u106 106),(R Z6576 u44 44),(R Z2998 u106 106),(R Z2998 u106 106)⟩,⟨(R Z4342 u106 106),(R (R Z7346 u28 28) u44 44),(R Z4342 u106 106),(R Z4342 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4394 u106 106),(R Z7381 u44 44),(R u65 Z27 65)⟩,⟨Z1254,Z5497,Z1254,Z1254⟩,⟨Z2241,(R Z5838 u106 106),Z2241,Z2241⟩,⟨Z3038,(R Z6624 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z247,(R Z4564 u106 106),Z7599,Z247⟩,⟨(R Z1462 u76 76),Z5592,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6046,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3333,(R Z6841 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R Z5319 u39 39) u84 84) u103 103),Z7735,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1606,Z5678,Z1606,Z1606⟩,⟨Z2645,(R Z6248 u88 88),Z2645,Z2645⟩,⟨Z3595,(R Z7088 u44 44),Z3595,Z3595⟩⟩,⟨⟨Z1001,(R Z5409 u84 84),Z1001,Z1001⟩,⟨Z1858,Z5758,Z1858,Z1858⟩,⟨Z2828,(R Z6470 u88 88),Z2828,Z2828⟩,⟨Z3875,Z7251,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4440 u39 39) u103 103),(R Z7503 u88 88),(R u1 Z44 1)⟩,⟨(R Z1330 u28 28),Z5522,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2313 109),Z5856,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3080,(R (R Z6670 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4608,(R (R Z7641 u28 28) u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1487 93),Z5615,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),Z6088,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3403,Z6887,Z3403,Z3403⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z5343 u84 84),(R Z7776 u44 44),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5697,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2675,Z6352,Z2675,Z2675⟩,⟨Z3645,(R (R Z7136 u64 64) u128 128),Z3645,Z3645⟩⟩,⟨⟨Z1101,Z5433,Z1101,Z1101⟩,⟨Z1924,Z5781,Z1924,Z1924⟩,⟨(R u49 Z2895 49),(R Z6510 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z4262 u84 84),(R (R Z7291 u64 64) u128 128),(R Z4262 u84 84),(R Z4262 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4478,Z7527,(R u1 Z91 1)⟩,⟨Z1359,Z5547,Z1359,Z1359⟩,⟨(R u45 Z2330 45),Z5958,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6754,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z455,(R Z4650 u106 106),(R (R Z7671 u44 44) u88 88),Z455⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5636 u106 106),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2550 113),Z6130,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,Z6949,Z3488,Z3488⟩⟩,⟨⟨Z904,(R Z5372 u84 84),(R Z7821 u44 44),Z904⟩,⟨(R Z1763 u106 106),(R (R Z5717 u39 39) u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u118 Z2769 118),(R Z6402 u88 88),(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3735,(R Z7181 u44 44),Z3735,Z3735⟩⟩,⟨⟨Z1154,Z5453,Z1154,Z1154⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5799 u106 106),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2973,Z6554,Z2973,Z2973⟩,⟨(R Z4304 u84 84),(R (R Z7331 u64 64) u128 128),(R Z4304 u84 84),(R Z4304 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4523 u39 39) u103 103),(R (R Z7567 u28 28) u88 88),(R u65 Z129 65)⟩,⟨Z1400,(R Z5568 u106 106),Z1400,Z1400⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6000 u104 104),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3237,(R Z6811 u44 44),Z3237,Z3237⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4705,(R (R (R Z7704 u28 28) u64 64) u128 128),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1554 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2588 49),(R Z6190 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3540,Z7039,Z3540,Z3540⟩⟩,⟨⟨Z960,(R (R (R (R Z5390 u39 39) u84 84) u103 103) u106 106),Z960,Z960⟩,⟨Z1819,(R Z5737 u106 106),Z1819,Z1819⟩,⟨(R u118 Z2785 118),Z6438,(R u118 Z2785 118),(R u118 Z2785 118)⟩,⟨Z3821,(R (R Z7230 u88 88) u104 104),Z3821,Z3821⟩⟩,⟨⟨(R Z1198 u88 88),(R (R Z5473 u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2212 u44 44),(R (R (R Z5822 u39 39) u103 103) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3006,Z6588,Z3006,Z3006⟩,⟨Z4354,(R (R (R Z7352 u28 28) u64 64) u128 128),Z4354,Z4354⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4368,(R (R Z7361 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1205,(R (R Z5482 u39 39) u103 103),Z1205,Z1205⟩,⟨Z2222,(R (R Z5827 u39 39) u103 103),Z2222,Z2222⟩,⟨Z3023,(R (R Z6599 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u12 Z161 12),Z4534,(R Z7572 u88 88),(R u12 Z161 12)⟩,⟨Z1407,Z5574,Z1407,Z1407⟩,⟨(R u109 Z2411 109),Z6014,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3261 u128 128),(R Z6823 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z524 15),Z4720,(R (R Z7712 u28 28) u44 44),(R u15 Z524 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5664 u39 39) u103 103),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2603 113),(R Z6206 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3563,Z7055,Z3563,Z3563⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5395 u39 39) u84 84) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1828,Z5742,Z1828,Z1828⟩,⟨Z2796,(R (R Z6448 u64 64) u128 128),Z2796,Z2796⟩,⟨Z3848,(R Z7238 u28 28),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4416,(R (R Z7396 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u93 Z1286 93),Z5502,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5843 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3047,(R Z6638 u44 44),Z3047,Z3047⟩⟩,⟨⟨(R Z270 u8 8),Z4576,(R Z7614 u44 44),(R Z270 u8 8)⟩,⟨(R u29 Z1469 29),(R Z5601 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2497 49),(R Z6058 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3351,Z6850,Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5328 u84 84),(R Z7746 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5683 u39 39) u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2651,(R Z6262 u104 104),Z2651,Z2651⟩,⟨Z3616,(R Z7095 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z1042,(R Z5415 u84 84),Z1042,Z1042⟩,⟨(R Z1866 u104 104),(R (R Z5764 u39 39) u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2837 u103 103),(R Z6486 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3880,Z7262,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4448,(R (R (R Z7511 u64 64) u88 88) u128 128),(R u65 Z65 65)⟩,⟨Z1344,Z5530,Z1344,Z1344⟩,⟨(R u109 Z2318 109),Z5863,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3088,(R (R Z6700 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z4623 u39 39) u103 103) u106 106),(R Z7646 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1492 93),Z5620,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3439,(R Z6906 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5354 u84 84),(R (R Z7786 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1730,Z5702,Z1730,Z1730⟩,⟨(R Z2680 u84 84),Z6362,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3691,(R Z7156 u44 44),Z3691,Z3691⟩⟩,⟨⟨(R Z1120 u54 54),Z5439,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1957,Z5788,Z1957,Z1957⟩,⟨(R u113 Z2934 113),(R Z6526 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R Z4276 u84 84),Z7311,(R Z4276 u84 84),(R Z4276 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4490,Z7536,(R u1 Z102 1)⟩,⟨(R Z1384 u28 28),(R Z5552 u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2335 45),Z5978,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6770,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4662 u106 106),(R Z7688 u28 28),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5641,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6142 u44 44),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3498,(R (R (R Z6981 u64 64) u88 88) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z927,(R Z5378 u84 84),Z927,Z927⟩,⟨Z1789,(R (R Z5726 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u118 Z2774 118),Z6412,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3760,(R Z7204 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z1165,Z5460,Z1165,Z1165⟩,⟨(R u109 Z2122 109),Z5807,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2987,Z6564,Z2987,Z2987⟩,⟨Z4314,(R Z7337 u88 88),Z4314,Z4314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4378,(R (R Z7369 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1212,(R (R Z5486 u39 39) u103 103),Z1212,Z1212⟩,⟨Z2233,(R (R Z5831 u39 39) u103 103),Z2233,Z2233⟩,⟨Z3030,(R Z6606 u104 104),Z3030,Z3030⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4546,(R (R Z7580 u28 28) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1411,Z5579,Z1411,Z1411⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6026 u64 64) u128 128),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3320,(R (R Z6831 u28 28) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z558,Z4730,(R Z7719 u28 28),Z558⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5668,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2613 113),Z6226,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3569,Z7064,Z3569,Z3569⟩⟩,⟨⟨Z988,(R (R Z5400 u84 84) u106 106),Z988,Z988⟩,⟨Z1837,Z5749,Z1837,Z1837⟩,⟨(R Z2811 u39 39),(R Z6456 u88 88),(R Z2811 u39 39),(R Z2811 u39 39)⟩,⟨Z3860,(R Z7242 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4424,Z7491,(R u1 Z37 1)⟩,⟨(R u93 Z1299 93),Z5509,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5847 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3051,(R Z6648 u44 44),Z3051,Z3051⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4590 u39 39) u103 103),(R (R Z7629 u64 64) u128 128),(R u72 Z286 72)⟩,⟨(R u29 Z1474 29),Z5606,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2507 113),Z6068,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,(R (R (R Z6862 u64 64) u104 104) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R Z5332 u39 39) u84 84) u103 103),Z7757,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5687 u106 106),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2659,Z6280,Z2659,Z2659⟩,⟨Z3632,(R (R Z7111 u44 44) u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u104 104),(R Z5770 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2846,(R Z6496 u28 28),Z2846,Z2846⟩,⟨Z3884,(R Z7269 u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4458,(R Z7516 u28 28),(R u65 Z69 65)⟩,⟨Z1349,Z5538,Z1349,Z1349⟩,⟨(R u109 Z2322 109),Z5867,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3098,(R (R Z6708 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z406,(R (R Z4631 u39 39) u103 103),(R Z7654 u88 88),Z406⟩,⟨(R u93 Z1496 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2524 49),Z6114,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,(R Z6920 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5359 u84 84),(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5708,Z1737,Z1737⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6374 u44 44),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3708,Z7174,Z3708,Z3708⟩⟩,⟨⟨(R u118 Z1139 118),(R (R Z5446 u39 39) u103 103),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1972 u104 104),(R (R Z5792 u39 39) u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2958,Z6536,Z2958,Z2958⟩,⟨(R (R (R Z4284 u39 39) u84 84) u103 103),(R (R Z7319 u64 64) u128 128),(R (R (R Z4284 u39 39) u84 84) u103 103),(R (R (R Z4284 u39 39) u84 84) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4506,(R Z7548 u44 44),(R u65 Z116 65)⟩,⟨Z1390,(R (R Z5560 u39 39) u103 103),Z1390,Z1390⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5986 u28 28),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3182 u54 54) u64 64),(R Z6799 u44 44),(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4671 u106 106),(R Z7694 u28 28),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1528 93),Z5645,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2575,Z6162,Z2575,Z2575⟩,⟨Z3506,(R (R Z7000 u64 64) u128 128),Z3506,Z3506⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5382 u39 39) u84 84) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1801,(R (R Z5730 u39 39) u103 103),Z1801,Z1801⟩,⟨(R u118 Z2778 118),(R Z6420 u104 104),(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3773,Z7209,Z3773,Z3773⟩⟩,⟨⟨Z1172,(R (R Z5465 u39 39) u103 103),Z1172,Z1172⟩,⟨(R Z2158 u44 44),Z5813,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2995 u106 106),(R Z6570 u104 104),(R Z2995 u106 106),(R Z2995 u106 106)⟩,⟨Z4328,(R Z7343 u28 28),Z4328,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4388,(R (R (R Z7376 u64 64) u104 104) u128 128),(R u65 Z24 65)⟩,⟨(R Z1224 u8 8),(R Z5493 u106 106),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2238,(R (R Z5835 u39 39) u103 103),Z2238,Z2238⟩,⟨Z3034,(R Z6618 u104 104),Z3034,Z3034⟩⟩,⟨⟨(R u65 Z232 65),Z4553,Z7591,(R u65 Z232 65)⟩,⟨Z1446,Z5587,Z1446,Z1446⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6035,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3327,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z562 u76 76),(R Z5315 u84 84),(R (R (R Z7732 u28 28) u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u93 Z1590 93),Z5674,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2617 113),Z6242,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3589,(R Z7084 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z995,(R Z5404 u84 84),Z995,Z995⟩,⟨Z1852,(R Z5754 u106 106),Z1852,Z1852⟩,⟨Z2818,(R (R Z6464 u88 88) u104 104),Z2818,Z2818⟩,⟨Z3868,Z7248,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4434,(R (R Z7500 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1327,Z5516,Z1327,Z1327⟩,⟨(R u45 Z2302 45),Z5853,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z6660,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z300,(R Z4596 u106 106),(R (R (R Z7636 u28 28) u44 44) u88 88),Z300⟩,⟨(R u93 Z1484 93),(R Z5610 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),Z6078,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3382,(R (R Z6880 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z5336 u84 84),(R Z7770 u104 104),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5694,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2666,(R (R Z6291 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3641,(R (R Z7121 u28 28) u44 44),Z3641,Z3641⟩⟩,⟨⟨Z1091,Z5429,Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z5774,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2862 u54 54) u64 64),(R (R Z6504 u28 28) u104 104),(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩,⟨(R Z4254 u84 84),(R (R (R Z7277 u44 44) u64 64) u128 128),(R Z4254 u84 84),(R Z4254 u84 84)⟩⟩⟩,⟨⟨⟨Z88,Z4468,Z7522,Z88⟩,⟨Z1356,(R (R Z5543 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u109 Z2326 109),Z5871,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3103 u128 128),Z6750,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4642 u39 39) u103 103),(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),(R u65 Z441 65)⟩,⟨Z1500,(R Z5633 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2531 49),(R Z6124 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,Z6946,Z3462,Z3462⟩⟩,⟨⟨Z894,(R (R Z5366 u84 84) u106 106),(R (R (R Z7816 u64 64) u104 104) u128 128),Z894⟩,⟨(R Z1760 u106 106),Z5713,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u118 Z2763 118),Z6394,(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3719,Z7178,Z3719,Z3719⟩⟩,⟨⟨Z1149,Z5450,Z1149,Z1149⟩,⟨(R Z2051 u39 39),(R Z5796 u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2965,(R Z6544 u44 44),Z2965,Z2965⟩,⟨(R Z4294 u84 84),(R Z7325 u44 44),(R Z4294 u84 84),(R Z4294 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4512,Z7553,(R u65 Z126 65)⟩,⟨Z1394,(R (R Z5564 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2382,Z5994,Z2382,Z2382⟩,⟨(R Z3233 u64 64),(R Z6807 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4687,(R (R Z7698 u28 28) u44 44),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1535 93),Z5652,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2579 49),Z6182,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3531,(R (R (R Z7021 u44 44) u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z954,(R Z5387 u84 84),Z954,Z954⟩,⟨Z1815,(R Z5734 u106 106),Z1815,Z1815⟩,⟨(R u118 Z2782 118),Z6428,(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3799,Z7221,Z3799,Z3799⟩⟩,⟨⟨(R Z1195 u88 88),Z5469,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2189,(R (R (R Z5819 u39 39) u103 103) u106 106),Z2189,Z2189⟩,⟨Z2999,Z6578,Z2999,Z2999⟩,⟨Z4346,(R Z7347 u28 28),Z4346,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4402,(R (R (R Z7382 u44 44) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),Z5498,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2273,(R Z5839 u106 106),Z2273,Z2273⟩,⟨Z3042,(R (R (R Z6626 u64 64) u104 104) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u14 Z255 14),Z4565,(R (R Z7604 u64 64) u128 128),(R u14 Z255 14)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5593,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u49 Z2490 49),Z6050,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3335,Z6842,Z3335,Z3335⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z5320 u84 84) u106 106),Z7739,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5679,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2646,(R Z6250 u28 28),Z2646,Z2646⟩,⟨Z3596,Z7089,Z3596,Z3596⟩⟩,⟨⟨Z1002,(R Z5410 u84 84),Z1002,Z1002⟩,⟨Z1859,Z5760,Z1859,Z1859⟩,⟨Z2831,(R Z6472 u88 88),Z2831,Z2831⟩,⟨Z3876,(R (R Z7256 u64 64) u128 128),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4442 u106 106),(R (R Z7505 u44 44) u88 88),(R u1 Z45 1)⟩,⟨(R Z1333 u28 28),(R (R Z5524 u39 39) u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2314 109),Z5857,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3081,(R (R Z6672 u64 64) u128 128),Z3081,Z3081⟩⟩,⟨⟨(R u72 Z329 72),Z4610,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R u72 Z329 72)⟩,⟨(R u93 Z1488 93),Z5616,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),Z6090,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3432,(R (R Z6900 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5345 u84 84) u106 106),(R Z7778 u44 44),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5698,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2676 u84 84),(R Z6354 u88 88),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3649,(R Z7138 u44 44),Z3649,Z3649⟩⟩,⟨⟨Z1107,(R (R Z5435 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1931,Z5782,Z1931,Z1931⟩,⟨(R u113 Z2921 113),(R Z6512 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z4264 u84 84),Z7307,(R Z4264 u84 84),(R Z4264 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4481 u39 39) u103 103),Z7528,(R u1 Z92 1)⟩,⟨Z1360,Z5548,Z1360,Z1360⟩,⟨(R u45 Z2331 45),Z5960,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6755,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z459,(R Z4651 u106 106),(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),Z459⟩,⟨(R u29 Z1504 29),(R Z5637 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2551 113),Z6134,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3489,Z6950,Z3489,Z3489⟩⟩,⟨⟨Z906,(R Z5373 u84 84),(R (R (R Z7822 u44 44) u64 64) u128 128),Z906⟩,⟨Z1765,Z5719,Z1765,Z1765⟩,⟨(R u118 Z2770 118),(R Z6404 u88 88),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3739,Z7182,Z3739,Z3739⟩⟩,⟨⟨Z1155,(R (R Z5456 u39 39) u103 103),Z1155,Z1155⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5800 u106 106),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2976,Z6556,Z2976,Z2976⟩,⟨(R Z4306 u84 84),(R (R Z7332 u28 28) u88 88),(R Z4306 u84 84),(R Z4306 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4524 u39 39) u103 103),(R Z7568 u88 88),(R u65 Z130 65)⟩,⟨Z1401,(R Z5570 u106 106),Z1401,Z1401⟩,⟨(R u45 Z2394 45),(R Z6002 u44 44),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3255,Z6812,Z3255,Z3255⟩⟩,⟨⟨(R u12 Z516 12),Z4706,(R (R (R Z7705 u28 28) u44 44) u104 104),(R u12 Z516 12)⟩,⟨(R u29 Z1555 29),(R Z5656 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2589 49),Z6194,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3542,(R Z7041 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z962,(R (R (R Z5391 u39 39) u84 84) u103 103),Z962,Z962⟩,⟨Z1821,Z5738,Z1821,Z1821⟩,⟨(R u118 Z2786 118),Z6440,(R u118 Z2786 118),(R u118 Z2786 118)⟩,⟨Z3823,(R Z7232 u88 88),Z3823,Z3823⟩⟩,⟨⟨(R Z1199 u88 88),(R Z5474 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2217,(R (R Z5823 u39 39) u103 103),Z2217,Z2217⟩,⟨Z3008,Z6592,Z3008,Z3008⟩,⟨Z4358,Z7353,Z4358,Z4358⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4370,(R Z7362 u104 104),(R u1 Z8 1)⟩,⟨Z1206,(R (R Z5483 u39 39) u103 103),Z1206,Z1206⟩,⟨Z2223,(R (R Z5828 u39 39) u103 103),Z2223,Z2223⟩,⟨Z3026,(R (R Z6600 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R Z164 u8 8),Z4538,(R (R (R Z7577 u64 64) u88 88) u128 128),(R Z164 u8 8)⟩,⟨Z1408,Z5575,Z1408,Z1408⟩,⟨(R u109 Z2420 109),Z6016,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,(R (R (R Z6828 u64 64) u88 88) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z525 15),Z4722,(R (R Z7715 u28 28) u44 44),(R u15 Z525 15)⟩,⟨(R u29 Z1566 29),(R Z5665 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2604 113),Z6210,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3564,(R Z7056 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5396 u39 39) u84 84) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1830,Z5743,Z1830,Z1830⟩,⟨Z2802,(R (R Z6450 u28 28) u88 88),Z2802,Z2802⟩,⟨Z3854,(R Z7239 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4418,(R (R Z7397 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u93 Z1287 93),Z5505,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5844 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3048,(R Z6640 u44 44),Z3048,Z3048⟩⟩,⟨⟨(R u72 Z276 72),Z4580,(R Z7616 u44 44),(R u72 Z276 72)⟩,⟨(R u29 Z1470 29),Z5602,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2498 49),(R Z6060 u28 28),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3352,(R (R Z6855 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5329 u84 84),(R (R (R Z7747 u64 64) u104 104) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5684 u39 39) u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2652,(R Z6264 u104 104),Z2652,Z2652⟩,⟨Z3617,(R Z7100 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5417 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1867 u104 104),(R (R Z5766 u39 39) u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2838 u103 103),(R (R (R Z6490 u64 64) u88 88) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3881,(R (R Z7264 u64 64) u128 128),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4449,(R Z7512 u28 28),(R u65 Z66 65)⟩,⟨Z1345,Z5531,Z1345,Z1345⟩,⟨(R u109 Z2319 109),Z5864,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3092,Z6702,Z3092,Z3092⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R (R Z4624 u39 39) u103 103) u106 106),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5625 u39 39) u103 103) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2520 113),Z6102,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3451,Z6907,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5355 u39 39) u84 84) u103 103),(R (R Z7797 u44 44) u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z5703,Z1734,Z1734⟩,⟨Z2681,Z6364,Z2681,Z2681⟩,⟨Z3694,(R (R (R Z7157 u44 44) u64 64) u128 128),Z3694,Z3694⟩⟩,⟨⟨(R Z1121 u54 54),Z5441,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1960 118),(R (R (R Z5789 u39 39) u103 103) u106 106),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2942,(R Z6528 u28 28),Z2942,Z2942⟩,⟨(R Z4278 u84 84),(R Z7313 u44 44),(R Z4278 u84 84),(R Z4278 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4492,(R (R Z7538 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R Z1385 u28 28),Z5553,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5980,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6778 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4666 u106 106),(R (R Z7689 u28 28) u104 104),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 Z1509 29),Z5642,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2556 113),Z6146,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3500,(R Z6983 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z930 u84 84),(R Z5379 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1791 u39 39),(R (R Z5727 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u118 Z2775 118),Z6414,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3763,Z7205,Z3763,Z3763⟩⟩,⟨⟨Z1167,Z5462,Z1167,Z1167⟩,⟨(R u109 Z2128 109),Z5808,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2990,(R (R Z6566 u64 64) u128 128),Z2990,Z2990⟩,⟨Z4318,(R Z7339 u88 88),Z4318,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4380,(R (R Z7370 u44 44) u104 104),(R u65 Z21 65)⟩,⟨Z1214,(R (R Z5487 u39 39) u103 103),Z1214,Z1214⟩,⟨Z2235,(R (R Z5832 u39 39) u103 103),Z2235,Z2235⟩,⟨Z3031,(R Z6608 u104 104),Z3031,Z3031⟩⟩,⟨⟨(R u1 Z195 1),Z4547,(R Z7582 u28 28),(R u1 Z195 1)⟩,⟨Z1412,Z5580,Z1412,Z1412⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6028 u64 64) u128 128),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3321,(R (R Z6832 u28 28) u44 44),Z3321,Z3321⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4731,(R (R (R Z7722 u28 28) u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1580 93),Z5671,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2614 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,(R (R Z7067 u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨Z990,(R (R Z5401 u84 84) u106 106),Z990,Z990⟩,⟨Z1846,Z5750,Z1846,Z1846⟩,⟨(R Z2812 u39 39),(R Z6458 u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩,⟨Z3861,(R Z7244 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4426,Z7492,(R u1 Z38 1)⟩,⟨Z1304,Z5511,Z1304,Z1304⟩,⟨(R u45 Z2297 45),(R Z5849 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3052,(R (R (R Z6651 u44 44) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4592 u39 39) u103 103),(R (R Z7633 u28 28) u88 88),(R u72 Z289 72)⟩,⟨(R u29 Z1476 29),Z5607,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2508 113),(R Z6070 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3372,(R Z6863 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5333 u84 84) u106 106),(R (R Z7758 u64 64) u128 128),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5688 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2660,Z6282,Z2660,Z2660⟩,⟨Z3633,(R Z7112 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u93 Z1077 93),Z5426,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R Z5771 u106 106),Z1871,Z1871⟩,⟨Z2847,(R Z6498 u28 28),Z2847,Z2847⟩,⟨Z3885,(R (R (R Z7271 u64 64) u104 104) u128 128),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4462,(R Z7518 u28 28),(R u65 Z70 65)⟩,⟨Z1353,Z5539,Z1353,Z1353⟩,⟨(R u109 Z2323 109),Z5868,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u128 128),(R (R Z6710 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4632 u39 39) u103 103),(R (R (R Z7659 u64 64) u88 88) u128 128),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2525 49),Z6118,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3456,(R Z6921 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5361 u84 84),(R Z7806 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,(R (R Z5709 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6378,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z3710,Z7175,Z3710,Z3710⟩⟩,⟨⟨(R u118 Z1140 118),(R Z5447 u106 106),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2041,(R (R Z5793 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2959,(R Z6538 u104 104),Z2959,Z2959⟩,⟨(R (R Z4288 u84 84) u106 106),(R Z7320 u88 88),(R (R Z4288 u84 84) u106 106),(R (R Z4288 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4507,(R Z7549 u44 44),(R u65 Z117 65)⟩,⟨Z1391,(R (R Z5561 u39 39) u103 103),Z1391,Z1391⟩,⟨(R u109 Z2357 109),(R Z5988 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u118 Z3202 118),Z6800,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4672 u106 106),(R Z7695 u28 28),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1530 93),Z5646,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2576 49),Z6170,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3512,(R (R Z7008 u64 64) u128 128),Z3512,Z3512⟩⟩,⟨⟨Z934,(R (R Z5383 u84 84) u106 106),Z934,Z934⟩,⟨(R Z1812 u103 103),(R (R Z5731 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u118 Z2779 118),(R Z6422 u44 44),(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3793,(R Z7215 u88 88),Z3793,Z3793⟩⟩,⟨⟨Z1187,(R Z5466 u106 106),Z1187,Z1187⟩,⟨(R Z2159 u44 44),Z5816,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2996 u106 106),(R Z6572 u104 104),(R Z2996 u106 106),(R Z2996 u106 106)⟩,⟨Z4332,(R Z7344 u28 28),Z4332,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4389 u39 39) u103 103),(R Z7377 u44 44),(R u65 Z25 65)⟩,⟨(R Z1225 u8 8),Z5494,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2239,(R (R Z5836 u39 39) u103 103),Z2239,Z2239⟩,⟨Z3035,(R Z6620 u104 104),Z3035,Z3035⟩⟩,⟨⟨(R u65 Z233 65),Z4556,(R (R Z7596 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1452,(R (R Z5590 u39 39) u103 103),Z1452,Z1452⟩,⟨(R u80 Z2468 80),Z6036,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3328,Z6839,Z3328,Z3328⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5317 u84 84),(R Z7733 u104 104),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1592 93),Z5675,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2626,Z6244,Z2626,Z2626⟩,⟨Z3591,Z7085,Z3591,Z3591⟩⟩,⟨⟨Z996,(R Z5407 u84 84),Z996,Z996⟩,⟨Z1853,Z5755,Z1853,Z1853⟩,⟨Z2820,(R (R Z6466 u44 44) u88 88),Z2820,Z2820⟩,⟨Z3873,(R Z7249 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4437 u39 39) u103 103),(R (R Z7501 u28 28) u88 88),(R u1 Z42 1)⟩,⟨(R Z1328 u28 28),Z5517,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2304 45),Z5854,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6662,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u15 Z314 15),Z4600,(R (R Z7637 u28 28) u88 88),(R u15 Z314 15)⟩,⟨(R u93 Z1485 93),Z5612,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),Z6080,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3384,(R (R Z6882 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z5338 u84 84),(R Z7774 u104 104),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5695,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2668,(R (R Z6292 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3642,(R Z7122 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z1095,Z5430,Z1095,Z1095⟩,⟨(R u109 Z1917 109),Z5775,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u118 Z2867 118),(R (R Z6506 u28 28) u44 44),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨(R Z4256 u84 84),Z7280,(R Z4256 u84 84),(R Z4256 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4470,(R Z7524 u44 44),(R u1 Z89 1)⟩,⟨Z1357,(R Z5544 u106 106),Z1357,Z1357⟩,⟨(R u109 Z2328 109),(R Z5907 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3104 u128 128),Z6751,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4644 u39 39) u103 103),(R (R Z7667 u44 44) u88 88),(R u65 Z446 65)⟩,⟨(R u29 Z1501 29),(R Z5634 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2532 49),(R Z6126 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,(R Z6947 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z895,(R Z5367 u84 84),(R (R (R Z7817 u64 64) u104 104) u128 128),Z895⟩,⟨Z1761,Z5714,Z1761,Z1761⟩,⟨(R u118 Z2764 118),(R (R Z6398 u64 64) u128 128),(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3722,Z7179,Z3722,Z3722⟩⟩,⟨⟨Z1151,Z5451,Z1151,Z1151⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5797 u106 106),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2968,Z6546,Z2968,Z2968⟩,⟨(R Z4300 u84 84),Z7328,(R Z4300 u84 84),(R Z4300 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4514,Z7555,(R u65 Z127 65)⟩,⟨Z1395,(R (R Z5565 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u45 Z2383 45),Z5996,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3234 u64 64),Z6809,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4688,(R Z7699 u28 28),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R Z1552 u78 78),Z5653,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2586 49),Z6184,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3536,(R (R Z7026 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z957,(R Z5388 u84 84),Z957,Z957⟩,⟨(R Z1817 u103 103),(R Z5735 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u118 Z2783 118),Z6434,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3800,(R (R Z7227 u28 28) u88 88),Z3800,Z3800⟩⟩,⟨⟨(R Z1196 u88 88),Z5471,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2209,(R (R (R Z5820 u39 39) u103 103) u106 106),Z2209,Z2209⟩,⟨Z3003,Z6580,Z3003,Z3003⟩,⟨Z4348,(R Z7349 u28 28),Z4348,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4408,Z7384,(R u65 Z29 65)⟩,⟨(R u29 Z1266 29),Z5499,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2274,(R Z5840 u106 106),Z2274,Z2274⟩,⟨Z3043,(R (R (R Z6628 u64 64) u104 104) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u14 Z264 14),Z4566,(R Z7606 u104 104),(R u14 Z264 14)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5596,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u49 Z2491 49),Z6052,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3337,(R (R Z6847 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z5322 u84 84),(R (R Z7740 u64 64) u128 128),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5680 u39 39) u103 103) u106 106),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2647,Z6254,Z2647,Z2647⟩,⟨Z3613,Z7092,Z3613,Z3613⟩⟩,⟨⟨Z1005,(R Z5411 u84 84),Z1005,Z1005⟩,⟨Z1860,(R (R (R Z5761 u39 39) u103 103) u106 106),Z1860,Z1860⟩,⟨(R Z2834 u103 103),(R Z6478 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3877,(R Z7257 u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4444 u106 106),(R Z7506 u88 88),(R u65 Z62 65)⟩,⟨Z1335,(R Z5525 u106 106),Z1335,Z1335⟩,⟨(R u109 Z2315 109),Z5859,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3082,Z6690,Z3082,Z3082⟩⟩,⟨⟨(R u72 Z332 72),Z4616,(R Z7643 u88 88),(R u72 Z332 72)⟩,⟨(R u93 Z1489 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2516 113),Z6092,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3433,Z6901,Z3433,Z3433⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R Z5347 u84 84),(R Z7780 u44 44),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨Z1712,Z5699,Z1712,Z1712⟩,⟨(R Z2677 u84 84),(R Z6356 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3651,(R (R Z7144 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R Z1117 u54 54),(R Z5436 u106 106),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1935,Z5784,Z1935,Z1935⟩,⟨(R u113 Z2927 113),(R Z6518 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R Z4266 u84 84),(R Z7308 u88 88),(R Z4266 u84 84),(R Z4266 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4484 u39 39) u103 103),(R (R Z7530 u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1380,Z5549,Z1380,Z1380⟩,⟨(R u45 Z2332 45),Z5968,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6756 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4652 u106 106),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1505 29),Z5638,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2552 113),Z6136,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3491,(R Z6952 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z907,(R (R (R Z5374 u39 39) u84 84) u103 103),(R (R (R Z7829 u44 44) u64 64) u128 128),Z907⟩,⟨(R Z1786 u39 39),Z5721,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u118 Z2771 118),(R Z6406 u28 28),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3756,(R (R Z7187 u64 64) u128 128),Z3756,Z3756⟩⟩,⟨⟨Z1158,(R Z5457 u106 106),Z1158,Z1158⟩,⟨(R Z2056 u8 8),Z5802,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2979,Z6558,Z2979,Z2979⟩,⟨(R Z4308 u84 84),(R Z7334 u88 88),(R Z4308 u84 84),(R Z4308 u84 84)⟩⟩⟩,⟨⟨⟨Z139,(R Z4526 u106 106),(R Z7569 u88 88),Z139⟩,⟨Z1403,(R Z5571 u106 106),Z1403,Z1403⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6004 u44 44),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3258 u128 128),(R (R Z6817 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4710,(R (R Z7706 u28 28) u104 104),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5657,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2590 49),Z6198,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3545,(R Z7042 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z979,(R (R (R Z5392 u39 39) u84 84) u103 103),Z979,Z979⟩,⟨Z1822,Z5739,Z1822,Z1822⟩,⟨Z2787,Z6442,Z2787,Z2787⟩,⟨Z3824,(R Z7234 u88 88),Z3824,Z3824⟩⟩,⟨⟨Z1200,Z5475,Z1200,Z1200⟩,⟨Z2218,(R (R Z5824 u39 39) u103 103),Z2218,Z2218⟩,⟨Z3009,Z6594,Z3009,Z3009⟩,⟨Z4362,(R Z7354 u104 104),Z4362,Z4362⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4372,(R Z7363 u44 44),(R u1 Z18 1)⟩,⟨Z1208,(R (R Z5484 u39 39) u103 103),Z1208,Z1208⟩,⟨Z2224,(R (R Z5829 u39 39) u103 103),Z2224,Z2224⟩,⟨Z3028,(R (R Z6602 u44 44) u104 104),Z3028,Z3028⟩⟩,⟨⟨(R u72 Z174 72),Z4540,(R Z7578 u28 28),(R u72 Z174 72)⟩,⟨Z1409,Z5576,Z1409,Z1409⟩,⟨(R (R Z2433 u79 79) u103 103),Z6020,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3317,(R Z6829 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z531 15),Z4724,(R (R Z7716 u28 28) u44 44),(R u15 Z531 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5666,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2605 113),Z6218,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3566,(R Z7057 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5397 u84 84) u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1831,Z5747,Z1831,Z1831⟩,⟨(R Z2808 u39 39),(R (R Z6452 u28 28) u88 88),(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3855,(R (R Z7240 u28 28) u104 104),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z35,Z4420,(R Z7489 u88 88),Z35⟩,⟨(R u93 Z1292 93),Z5507,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5845 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3049,(R Z6644 u44 44),Z3049,Z3049⟩⟩,⟨⟨(R u72 Z277 72),Z4584,(R (R (R Z7617 u44 44) u64 64) u128 128),(R u72 Z277 72)⟩,⟨(R u29 Z1472 29),Z5603,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2505 49),Z6062,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,(R (R Z6856 u44 44) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5330 u84 84),(R Z7748 u44 44),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u80 Z1638 80),(R (R Z5685 u39 39) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2653,Z6270,Z2653,Z2653⟩,⟨Z3619,(R (R Z7106 u64 64) u128 128),Z3619,Z3619⟩⟩,⟨⟨(R u29 Z1057 29),Z5419,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1868,(R Z5768 u106 106),Z1868,Z1868⟩,⟨(R Z2839 u103 103),(R (R (R Z6492 u64 64) u88 88) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3882,(R Z7266 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4450,(R Z7513 u28 28),(R u65 Z67 65)⟩,⟨Z1347,(R (R Z5534 u39 39) u103 103),Z1347,Z1347⟩,⟨(R u109 Z2320 109),Z5865,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3093,Z6704,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4625 u39 39) u103 103),(R (R Z7652 u88 88) u104 104),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),Z6106,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,(R (R Z6916 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5357 u84 84),(R (R Z7799 u44 44) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5704,Z1735,Z1735⟩,⟨(R Z2705 u54 54),Z6366,(R Z2705 u54 54),(R Z2705 u54 54)⟩,⟨Z3696,(R (R Z7162 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨(R u118 Z1128 118),Z5442,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1967 118),(R (R Z5790 u39 39) u103 103),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2946,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2946,Z2946⟩,⟨(R Z4280 u84 84),Z7314,(R Z4280 u84 84),(R Z4280 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4494,(R (R (R Z7545 u64 64) u104 104) u128 128),(R u1 Z104 1)⟩,⟨Z1388,Z5554,Z1388,Z1388⟩,⟨(R u45 Z2337 45),(R Z5982 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R Z6794 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u12 Z475 12),(R Z4668 u106 106),(R (R Z7690 u28 28) u44 44),(R u12 Z475 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5643,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2557 113),Z6154,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3501,(R Z6986 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z931 u84 84),(R Z5380 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1799,(R (R Z5728 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u118 Z2776 118),Z6416,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3764,Z7206,Z3764,Z3764⟩⟩,⟨⟨Z1169,Z5463,Z1169,Z1169⟩,⟨(R Z2133 u106 106),Z5809,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2993 u106 106),(R (R Z6567 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩,⟨Z4322,(R Z7341 u88 88),Z4322,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4382,(R Z7371 u104 104),(R u65 Z22 65)⟩,⟨Z1216,(R Z5489 u106 106),Z1216,Z1216⟩,⟨Z2236,(R (R Z5833 u39 39) u103 103),Z2236,Z2236⟩,⟨Z3032,(R Z6614 u104 104),Z3032,Z3032⟩⟩,⟨⟨(R u65 Z226 65),Z4550,(R Z7584 u28 28),(R u65 Z226 65)⟩,⟨Z1440,Z5585,Z1440,Z1440⟩,⟨(R (R Z2459 u16 16) u64 64),Z6030,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3325,(R Z6833 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4732,(R (R (R Z7729 u28 28) u64 64) u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1581 93),(R (R Z5672 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2615 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3574,Z7082,Z3574,Z3574⟩⟩,⟨⟨Z992,(R (R Z5402 u84 84) u106 106),Z992,Z992⟩,⟨Z1847,Z5752,Z1847,Z1847⟩,⟨Z2815,(R Z6460 u88 88),Z2815,Z2815⟩,⟨Z3864,(R Z7245 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4430,(R Z7494 u44 44),(R u1 Z39 1)⟩,⟨Z1307,(R (R Z5513 u39 39) u103 103),Z1307,Z1307⟩,⟨(R u45 Z2298 45),(R Z5851 u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3054,(R (R (R Z6652 u44 44) u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z292,(R Z4593 u106 106),(R (R Z7634 u28 28) u88 88),Z292⟩,⟨(R u29 Z1477 29),Z5608,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),(R Z6074 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3373,(R (R (R Z6868 u44 44) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5334 u84 84),(R (R Z7768 u64 64) u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5691 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2662,Z6286,Z2662,Z2662⟩,⟨Z3635,(R Z7116 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u93 Z1082 93),Z5427,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1879 45),(R Z5772 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2850,(R Z6500 u28 28),Z2850,Z2850⟩,⟨Z3886,(R Z7272 u44 44),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4463,(R Z7519 u28 28),(R u65 Z71 65)⟩,⟨Z1354,Z5541,Z1354,Z1354⟩,⟨(R u109 Z2324 109),Z5869,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3100 u128 128),(R (R Z6712 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z429 u13 13),(R (R Z4636 u39 39) u103 103),(R (R (R Z7660 u44 44) u88 88) u104 104),(R Z429 u13 13)⟩,⟨(R u93 Z1498 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2526 49),Z6120,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3458,(R Z6925 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5363 u84 84),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,Z5711,Z1751,Z1751⟩,⟨(R u113 Z2719 113),Z6386,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3715,(R Z7176 u88 88),Z3715,Z3715⟩⟩,⟨⟨(R Z1142 u88 88),Z5448,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2042,(R (R Z5794 u39 39) u103 103),Z2042,Z2042⟩,⟨Z2962,(R Z6540 u104 104),Z2962,Z2962⟩,⟨(R Z4290 u84 84),(R Z7321 u28 28),(R Z4290 u84 84),(R Z4290 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4508,(R Z7550 u44 44),(R u65 Z118 65)⟩,⟨Z1392,(R (R Z5562 u39 39) u103 103),Z1392,Z1392⟩,⟨(R u109 Z2358 109),Z5990,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3207 u128 128),(R (R Z6805 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4680,(R (R (R Z7696 u28 28) u64 64) u128 128),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1531 93),Z5648,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2577 49),Z6171,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3527,(R (R (R Z7015 u64 64) u104 104) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z936,(R Z5384 u84 84),Z936,Z936⟩,⟨(R Z1813 u103 103),(R Z5732 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u118 Z2780 118),(R Z6424 u44 44),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3794,(R Z7216 u28 28),Z3794,Z3794⟩⟩,⟨⟨Z1192,Z5467,Z1192,Z1192⟩,⟨(R Z2160 u44 44),(R (R (R Z5817 u39 39) u103 103) u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2997 u106 106),(R Z6574 u44 44),(R Z2997 u106 106),(R Z2997 u106 106)⟩,⟨(R (R Z4340 u39 39) u103 103),(R (R Z7345 u28 28) u104 104),(R (R Z4340 u39 39) u103 103),(R (R Z4340 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4392 u39 39) u103 103),(R Z7379 u44 44),(R u65 Z26 65)⟩,⟨(R Z1226 u8 8),Z5496,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2240,(R (R Z5837 u39 39) u103 103),Z2240,Z2240⟩,⟨Z3037,(R Z6622 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z244,(R (R Z4560 u39 39) u103 103),(R Z7598 u44 44),Z244⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5591 u106 106),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u80 Z2474 80),Z6038,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3331,(R Z6840 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u12 Z567 12),(R Z5318 u84 84),(R Z7734 u44 44),(R u12 Z567 12)⟩,⟨(R u93 Z1594 93),Z5676,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2628,(R Z6246 u88 88),Z2628,Z2628⟩,⟨Z3594,Z7086,Z3594,Z3594⟩⟩,⟨⟨Z999,(R Z5408 u84 84),Z999,Z999⟩,⟨Z1854,Z5757,Z1854,Z1854⟩,⟨Z2822,(R (R Z6468 u44 44) u88 88),Z2822,Z2822⟩,⟨Z3874,(R Z7250 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4438 u39 39) u103 103),(R Z7502 u88 88),(R u1 Z43 1)⟩,⟨(R Z1329 u28 28),Z5520,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5855,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6666,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u15 Z317 15),Z4606,(R (R Z7639 u28 28) u88 88),(R u15 Z317 15)⟩,⟨(R u93 Z1486 93),Z5613,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),Z6086,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3385,(R (R Z6883 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z5339 u84 84),(R (R (R Z7775 u64 64) u104 104) u128 128),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5696,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2671,Z6350,Z2671,Z2671⟩,⟨Z3644,(R Z7124 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z1096,Z5431,Z1096,Z1096⟩,⟨(R Z1920 u103 103),Z5780,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R Z6508 u28 28) u44 44),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨(R Z4258 u84 84),(R (R Z7282 u64 64) u128 128),(R Z4258 u84 84),(R Z4258 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4472,Z7525,(R u1 Z90 1)⟩,⟨Z1358,Z5545,Z1358,Z1358⟩,⟨Z2329,Z5956,Z2329,Z2329⟩,⟨Z3105,(R Z6752 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4648 u39 39) u103 103),(R (R Z7669 u44 44) u88 88),(R u65 Z447 65)⟩,⟨(R u29 Z1502 29),(R Z5635 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6128 u28 28),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3465,(R Z6948 u28 28),Z3465,Z3465⟩⟩,⟨⟨Z896,(R Z5370 u84 84),(R Z7819 u44 44),Z896⟩,⟨(R Z1762 u106 106),Z5716,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u118 Z2768 118),(R (R Z6400 u64 64) u128 128),(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3733,(R Z7180 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z1153,Z5452,Z1153,Z1153⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5798 u106 106),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2970,Z6548,Z2970,Z2970⟩,⟨(R Z4302 u84 84),Z7330,(R Z4302 u84 84),(R Z4302 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4522 u39 39) u103 103),(R (R Z7556 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1396,(R Z5567 u106 106),Z1396,Z1396⟩,⟨(R u45 Z2385 45),(R Z5998 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3235 u64 64),(R Z6810 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z512,Z4692,(R Z7701 u28 28),Z512⟩,⟨Z1553,Z5654,Z1553,Z1553⟩,⟨(R u49 Z2587 49),(R Z6186 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3538,Z7037,Z3538,Z3538⟩⟩,⟨⟨Z959,(R Z5389 u84 84),Z959,Z959⟩,⟨Z1818,(R Z5736 u106 106),Z1818,Z1818⟩,⟨(R u118 Z2784 118),Z6436,(R u118 Z2784 118),(R u118 Z2784 118)⟩,⟨Z3801,(R Z7229 u88 88),Z3801,Z3801⟩⟩,⟨⟨(R Z1197 u88 88),Z5472,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2211 u44 44),(R (R (R Z5821 u39 39) u103 103) u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3005,Z6586,Z3005,Z3005⟩,⟨Z4350,(R Z7351 u28 28),Z4350,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4410,(R (R Z7387 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u29 Z1267 29),Z5500,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2276,(R Z5841 u106 106),Z2276,Z2276⟩,⟨Z3044,(R Z6630 u44 44),Z3044,Z3044⟩⟩,⟨⟨(R u14 Z265 14),Z4568,(R (R (R Z7611 u64 64) u104 104) u128 128),(R u14 Z265 14)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5597,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u49 Z2494 49),(R Z6054 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3339,(R Z6848 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z5325 u84 84),(R (R Z7741 u44 44) u104 104),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5681 u39 39) u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2649,Z6258,Z2649,Z2649⟩,⟨Z3614,Z7093,Z3614,Z3614⟩⟩,⟨⟨Z1008,(R Z5412 u84 84),Z1008,Z1008⟩,⟨Z1864,(R (R Z5762 u39 39) u103 103),Z1864,Z1864⟩,⟨Z2835,(R Z6480 u88 88),Z2835,Z2835⟩,⟨Z3878,(R Z7258 u44 44),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4446,(R Z7508 u88 88),(R u65 Z63 65)⟩,⟨Z1337,Z5526,Z1337,Z1337⟩,⟨(R u109 Z2316 109),Z5861,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3086,Z6694,Z3086,Z3086⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4618,(R (R Z7644 u88 88) u104 104),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1490 93),(R Z5618 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),Z6094,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3434,Z6903,Z3434,Z3434⟩⟩,⟨⟨Z830,(R Z5349 u84 84),(R (R (R Z7781 u44 44) u64 64) u128 128),Z830⟩,⟨Z1723,Z5700,Z1723,Z1723⟩,⟨(R Z2678 u84 84),(R Z6358 u28 28),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3689,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3689,Z3689⟩⟩,⟨⟨(R Z1118 u54 54),Z5437,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1937,Z5785,Z1937,Z1937⟩,⟨(R u113 Z2928 113),(R Z6520 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨(R Z4268 u84 84),(R Z7309 u28 28),(R Z4268 u84 84),(R Z4268 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4486 u106 106),(R Z7532 u44 44),(R u1 Z100 1)⟩,⟨(R Z1381 u28 28),Z5550,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5974,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6758,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4654 u106 106),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u14 Z466 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5639,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6138 u104 104),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3495,Z6953,Z3495,Z3495⟩⟩,⟨⟨Z908,(R (R Z5375 u84 84) u106 106),(R (R Z7839 u64 64) u128 128),Z908⟩,⟨(R Z1787 u39 39),Z5722,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u118 Z2772 118),(R Z6408 u28 28),(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3758,Z7202,Z3758,Z3758⟩⟩,⟨⟨Z1160,Z5458,Z1160,Z1160⟩,⟨(R u45 Z2084 45),Z5803,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2983,Z6560,Z2983,Z2983⟩,⟨(R Z4310 u84 84),(R (R Z7335 u88 88) u104 104),(R Z4310 u84 84),(R Z4310 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4528 u106 106),(R (R Z7570 u88 88) u104 104),Z141⟩,⟨Z1404,Z5572,Z1404,Z1404⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6006,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R Z3259 u128 128),(R (R Z6818 u28 28) u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4712,(R (R Z7708 u28 28) u104 104),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 Z1557 29),Z5661,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2591 49),Z6200,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3546,Z7050,Z3546,Z3546⟩⟩,⟨⟨Z980,(R (R (R Z5393 u39 39) u84 84) u103 103),Z980,Z980⟩,⟨Z1824,Z5740,Z1824,Z1824⟩,⟨Z2791,Z6444,Z2791,Z2791⟩,⟨Z3829,(R Z7235 u88 88),Z3829,Z3829⟩⟩,⟨⟨Z1202,Z5476,Z1202,Z1202⟩,⟨Z2219,(R (R Z5825 u39 39) u103 103),Z2219,Z2219⟩,⟨Z3011,Z6596,Z3011,Z3011⟩,⟨Z4364,(R Z7355 u44 44),Z4364,Z4364⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31956 ok31956)
