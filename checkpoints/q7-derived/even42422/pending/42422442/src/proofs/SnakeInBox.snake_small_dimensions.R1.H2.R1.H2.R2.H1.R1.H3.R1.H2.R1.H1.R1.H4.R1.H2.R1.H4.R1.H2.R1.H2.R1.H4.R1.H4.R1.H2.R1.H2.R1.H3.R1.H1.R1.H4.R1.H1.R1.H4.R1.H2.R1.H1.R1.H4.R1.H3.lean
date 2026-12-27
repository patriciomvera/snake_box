import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s31008 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810733698323603484) (lf 90117) (lf 90117)) (node (lf 91276186993368266130636814) (lf 9371954881531346681884) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472097415308) (lf 1130538755796418572) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852564533) (lf 882786896194338836) (lf 7852564533) (lf 7852564533))) (node (node (lf 13624254603) (lf 963865988708352046) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957927) (lf 7896026214343152943150) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 891803996086911014) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058410180837560) (lf 891813892295540772) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 810733704834072708) (lf 1008911880586788928) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058205) (lf 7527136373262611120182) (lf 12685058205) (lf 12685058205)) (node (lf 778319) (lf 138004547862608) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 140753461166128) (lf 3490079) (lf 3490079))) (node (node (lf 8412526040113556504708) (lf 1144037463741677664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 1144026463994495052) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 9076536751577721241612) (lf 6912794663) (lf 6912794663)) (lf 3391835))) (node (node (node (lf 1597587) (lf 85767142006812) (lf 1597587) (lf 1597587)) (node (lf 4362477615) (lf 8264952087519248678956) (lf 4362477615) (lf 4362477615)) (node (lf 1513254010252525640) (lf 1130533258372415502) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 66528440148023) (lf 828753600967917590) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13758472325) (lf 918833290969448500) (lf 13758472325) (lf 13758472325)) (node (lf 9076626847213796245654) (lf 918829986730311726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 118757658394672) (lf 6510288969) (lf 6510288969)) (node (lf 141304358953151) (lf 9076689887159191650340) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 117659959222406) (lf 1008916274136809507) (lf 117659959222406) (lf 117659959222406)) (node (lf 12819292335) (lf 963870381587415094) (lf 12819292335) (lf 12819292335)) (node (lf 17248821469) (lf 6124985639985762959368) (lf 17248821469) (lf 17248821469)) (node (lf 3424565) (lf 140753864425588) (lf 3424565) (lf 3424565))) (node (node (lf 319525) (lf 7379481341585722294300) (lf 319525) (lf 319525)) (node (lf 44535120453641) (lf 9372063005305799114848) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 8707836057283482812428) (lf 16040943787) (lf 16040943787)) (lf 3309923))) (node (node (node (lf 11074183301) (lf 810742494416699427) (lf 11074183301) (lf 11074183301)) (node (lf 64324987412501) (lf 7527172396562072010796) (lf 64324987412501) (lf 64324987412501)) (node (lf 14161584277) (lf 137998776008726) (lf 14161584277) (lf 14161584277)) (node (lf 140204310421719) (lf 882787995705966614) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11745222791) (lf 864791188510081078) (lf 11745222791) (lf 11745222791)) (node (lf 1414164371881738282) (lf 819754093462863924) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 778315) (lf 138004548485228) (lf 778315) (lf 778315)) (node (lf 3187075) (lf 1098969576328527910) (lf 3187075) (lf 3187075))) (node (node (lf 12684861589) (lf 1008918479804039244) (lf 12684861589) (lf 12684861589)) (node (lf 1153027620231151800) (lf 918839882334961728) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 140746615554056) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 1107994367903793222) (lf 3195205) (lf 3195205))) (node (node (lf 11745452171) (lf 7527091322972686172188) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 891797947497889800) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324303) (lf 9076536752677232869390) (lf 69826438324303) (lf 69826438324303)) (lf 3178869))) (node (node (node (lf 13355835527) (lf 1116987276527599660) (lf 13355835527) (lf 13355835527)) (node (lf 134702859460757) (lf 9371909854331165917228) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254343) (lf 891802896575283236) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147481) (lf 8707610890496253411364) (lf 8121147481) (lf 8121147481))) (node (node (lf 7748434236364146507923) (lf 1144014371850010678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150015983770) (lf 918833285265195060) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 140750642962500) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162383) (lf 130854232637488) (lf 3162383) (lf 3162383))) (node (node (lf 417827) (lf 139646433083459) (lf 417827) (lf 417827)) (node (lf 13758963909) (lf 7896125307828606435400) (lf 13758963909) (lf 13758963909)) (node (lf 16443613413) (lf 6051171644292049518604) (lf 16443613413) (lf 16443613413)) (lf 3457359)) (node (node (lf 1062952877763674276) (lf 8265042150715703230492) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 1130493675819008012) (lf 44535388872717) (lf 44535388872717)) (node (lf 1949932) (lf 972855590743834638) (lf 1949932) (lf 1949932)) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 819744752848519196) (lf 1138821) (lf 1138821)) (node (lf 96218744414351) (lf 7084333445201925619756) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806735) (lf 1130493675953225742) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662517) (lf 140747421122580) (lf 16443662517) (lf 16443662517))) (node (node (lf 1155085) (lf 1008901984982138926) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 7379562416274619760686) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 1062940781927301158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 25502318700) (lf 1071957877390688292) (lf 25502318700) (lf 25502318700))) (node (node (lf 450583) (lf 1116998271643877440) (lf 450583) (lf 450583)) (node (lf 4362592303) (lf 9150449851752004452406) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 138005219033168) (lf 17114587351) (lf 17114587351)) (node (lf 3227943) (lf 108863999836230) (lf 3227943) (lf 3227943))) (node (node (lf 6912532487) (lf 6715389547731715719196) (lf 6912532487) (lf 6912532487)) (node (lf 1035945575462789314) (lf 9150593979034708475980) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 891789696731316236) (lf 16577781959) (lf 16577781959)) (lf 3539291))) (node (node (node (lf 1409392645) (lf 963856087936163868) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 7527091331768779194412) (lf 3691421747) (lf 3691421747)) (node (lf 7718232147) (lf 140754333843470) (lf 7718232147) (lf 7718232147)) (node (lf 69826975162423) (lf 101165136478230) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 95118293049477) (lf 963869282075574307) (lf 95118293049477) (lf 95118293049477)) (node (lf 136901614297269) (lf 963865983540903982) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101272279) (lf 138004682096688) (lf 15101272279) (lf 15101272279)) (node (lf 9445881521099197104318) (lf 1098968476817162276) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5972860937) (lf 1117002666804314179) (lf 5972860937) (lf 5972860937)) (node (lf 1441187619047702576) (lf 8265105215404137693238) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876645) (lf 828752500516749320) (lf 876645) (lf 876645)) (node (lf 3359035) (lf 9076689904751377694788) (lf 3359035) (lf 3359035))) (node (node (lf 3288637449) (lf 8264925057125391384604) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852101) (lf 1130481580922486792) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 6051207674188580175886) (lf 7315742765) (lf 7315742765)) (lf 3228009))) (node (node (node (lf 1105927) (lf 864785697394393132) (lf 1105927) (lf 1105927)) (node (lf 11363716799950764785684) (lf 9150485875051465343020) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14564237461) (lf 1130512368188047382) (lf 14564237461) (lf 14564237461)) (node (lf 140204310323383) (lf 972859988790345750) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1171593) (lf 918834384642531382) (lf 1171593) (lf 1171593)) (node (lf 1548443) (lf 7379562419573154644020) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 891820488761327684) (lf 1810635) (lf 1810635)) (node (lf 3260675) (lf 1153029267886997542) (lf 3260675) (lf 3260675))) (node (node (lf 157236471185422) (lf 1117004870861127756) (lf 157236471185422) (lf 157236471185422)) (node (lf 614467) (lf 9371864829330008408128) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1062950676256882696) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 1153040265150922822) (lf 3162439) (lf 3162439))) (node (node (lf 26941055131685) (lf 9150404801462079504412) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760746303624) (lf 972862740790706184) (lf 118760746303624) (lf 118760746303624)) (node (lf 69826438094895) (lf 101164599607310) (lf 69826438094895) (lf 69826438094895)) (lf 3162487))) (node (node (node (lf 7305658333200028598407) (lf 1144021519279570988) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424759956) (lf 6715425586424339398702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 1130522264732368932) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554745) (lf 1153012775078117412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 29139004465171) (lf 918839888039215168) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362575901) (lf 9371864822732938641460) (lf 4362575901) (lf 4362575901)) (node (lf 1810637) (lf 972886381565771846) (lf 1810637) (lf 1810637)) (node (lf 3408153) (lf 107757508788272) (lf 3408153) (lf 3408153))) (node (node (lf 1466531) (lf 1117010363385823267) (lf 1466531) (lf 1466531)) (node (lf 15369609413) (lf 1008916274136858696) (lf 15369609413) (lf 15369609413)) (node (lf 16443547813) (lf 675616913140924428) (lf 16443547813) (lf 16443547813)) (lf 3162451)) (node (node (lf 1062952877763625100) (lf 7896125283639350624284) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12248998395249496195084) (lf 137998104920076) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7986913395) (lf 9076861011850404134926) (lf 7986913395) (lf 7986913395)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 878307490923020316) (lf 1138823) (lf 1138823)) (node (lf 855780147877691534) (lf 8264925065921484406828) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100948774286038799349235726) (lf 137998239137806) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443547829) (lf 828752501456273430) (lf 16443547829) (lf 16443547829))) (node (node (lf 42334217805837) (lf 1144009973803499566) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 8265006131814288850990) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 12349300784) (lf 1777753) (lf 1777753)) (node (lf 208914994790460) (lf 7969876235535350530084) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 47832446984211) (lf 1144019866924638272) (lf 47832446984211) (lf 47832446984211)) (node (lf 516151) (lf 8265042165009354391606) (lf 516151) (lf 516151)) (node (lf 1585320401457315920) (lf 1130534364192292972) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457327) (lf 140750777417798) (lf 3457327) (lf 3457327))) (node (node (lf 127005338427527) (lf 774704903049543708) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 1117010363385823310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 991305) (lf 140746883989516) (lf 991305) (lf 991305)) (lf 3440993))) (node (node (node (lf 78582687194285503361908741) (lf 1008913529384468508) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 12148170899) (lf 9371765739143089799212) (lf 12148170899) (lf 12148170899)) (node (lf 1990867) (lf 85222083657748) (lf 1990867) (lf 1990867)) (node (lf 136905775538391) (lf 140747555078166) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1171471) (lf 1008905283517022260) (lf 1171471) (lf 1171471)) (node (lf 1116998273120780468) (lf 8265105211006091182126) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136904298930391) (lf 138005219033136) (lf 136904298930391) (lf 136904298930391)) (node (lf 141304358969537) (lf 8781623046772594769956) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 153937533632520) (lf 1144024269602144328) (lf 153937533632520) (lf 153937533632520)) (node (lf 175926223028272) (lf 9371954895824997842998) (lf 175926223028272) (lf 175926223028272)) (node (lf 942115) (lf 747672308155727880) (lf 942115) (lf 942115)) (node (lf 3350935) (lf 1098986069003206724) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 7379508363183486566428) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 747682759421771784) (lf 4899512329) (lf 4899512329)) (node (lf 13429720636300764741676) (lf 738668407435853838) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3309933))) (node (node (node (lf 4764917767) (lf 918841537910636588) (lf 4764917767) (lf 4764917767)) (node (lf 134702322573461) (lf 9150503889449974857772) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269854691524) (lf 747687708499165220) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9372063017957968363702) (lf 9076861016248450646038) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1543675923) (lf 963870386754863158) (lf 1543675923) (lf 1543675923)) (node (lf 1564827) (lf 8265006135112823734324) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 972885282054144068) (lf 1827019) (lf 1827019)) (node (lf 3416479) (lf 140748629082150) (lf 3416479) (lf 3416479))) (node (node (lf 1581213) (lf 117658683621454) (lf 1581213) (lf 1581213)) (node (lf 1663171) (lf 1144019866924728384) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 7969876220142187741192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293511) (lf 1071975465952673872) (lf 3293511) (lf 3293511))) (node (node (lf 59926403915789) (lf 864776895597117468) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291179273090748661770) (lf 1130534357481406472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718439) (lf 101164599869454) (lf 17114718439) (lf 17114718439)) (lf 3424633))) (node (node (node (lf 13490004103) (lf 819750793317302307) (lf 13490004103) (lf 13490004103)) (node (lf 1499191) (lf 810743595673223214) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 1130538757407031332) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303956283577) (lf 90165322580004) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29139004465157) (lf 105564055650368) (lf 29139004465157) (lf 29139004465157)) (node (lf 499765) (lf 1144013269854961716) (lf 499765) (lf 499765)) (node (lf 6510338135) (lf 1130534361642156102) (lf 6510338135) (lf 6510338135)) (node (lf 3440925) (lf 140750776483888) (lf 3440925) (lf 3440925))) (node (node (lf 88255274414894044026257412) (lf 1144031964036055126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 47834058006599) (lf 9150548940839411433544) (lf 47834058006599) (lf 47834058006599)) (node (lf 909415) (lf 6125057699778824273932) (lf 909415) (lf 909415)) (lf 3293523)) (node (node (lf 61026184060971) (lf 963856087936253980) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306960629957) (lf 891797947766325260) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 7231862348601457147924) (lf 16577880275) (lf 16577880275)) (lf 109964249595939)))) (node (node (node (node (lf 1204363) (lf 918823944650850332) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 7379508371979579588652) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 891797947900542990) (lf 53331750412365) (lf 53331750412365)) (node (lf 69827109511271) (lf 8707601875600417259542) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 13758472331) (lf 864790095440904244) (lf 13758472331) (lf 13758472331)) (node (lf 135801968320663) (lf 7896107279136445759534) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 108862053597232) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884026638398) (lf 7969885242734605287460) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100065692762246) (lf 109964249645128) (lf 100065692762246) (lf 100065692762246)) (node (lf 1040447) (lf 7896125297933001785398) (lf 1040447) (lf 1040447)) (node (lf 193520556769360) (lf 1130537662861443182) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277107) (lf 135252279214160) (lf 3277107) (lf 3277107))) (node (node (lf 1035927981061849222) (lf 9371720694350722990108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528773) (lf 1144050653250650190) (lf 4899528773) (lf 4899528773)) (node (lf 16040960235) (lf 8707754992490189996044) (lf 16040960235) (lf 16040960235)) (lf 3162467))) (node (node (node (lf 13221568645) (lf 1144003926019784732) (lf 13221568645) (lf 13221568645)) (node (lf 16308920467) (lf 7896071249239915102252) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 85222083919892) (lf 16309182611) (lf 16309182611)) (node (lf 140204444672183) (lf 972878684648833046) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5301723143) (lf 1144013272338382900) (lf 5301723143) (lf 5301723143)) (node (lf 516157) (lf 9371954891426951331886) (lf 516157) (lf 516157)) (node (lf 16711885001) (lf 138001998348358) (lf 16711885001) (lf 16711885001)) (node (lf 17249018049) (lf 9076897052742051069988) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279055281468375052) (lf 963882476215304259) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953559225) (lf 7896107289032050409536) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 9002758780282980319240) (lf 1990885) (lf 1990885)) (node (lf 3506497) (lf 9076861041537218084932) (lf 3506497) (lf 3506497))) (node (node (lf 90068884478223274941366282) (lf 9150395794262824747036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973286921) (lf 101165472743432) (lf 5973286921) (lf 5973286921)) (node (lf 15906676909) (lf 738668409583337486) (lf 15906676909) (lf 15906676909)) (lf 3260783))) (node (node (node (lf 11208302727) (lf 963864884029186092) (lf 11208302727) (lf 11208302727)) (node (lf 101716973625493) (lf 1116987273641574444) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269451923604) (lf 101166076878884) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9372058511608756486326) (lf 7231871364596804927524) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10134659219) (lf 1008913531129298998) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 7896107282434980642868) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 1071964473856475204) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 107764488110128) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 123158389325902) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 9150593972437638709312) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852630117) (lf 1153030365385375752) (lf 7852630117) (lf 7852630117)) (node (lf 3391821) (lf 140753326932048) (lf 3391821) (lf 3391821))) (node (node (lf 130304812884133) (lf 9371810766343270563868) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 698136016963354636) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773452463) (lf 1153029266276384782) (lf 140203773452463) (lf 140203773452463)) (lf 3375485))) (node (node (node (lf 5033271307) (lf 864786790463569966) (lf 5033271307) (lf 5033271307)) (node (lf 11437260579116744491030) (lf 9371756733043346669614) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441649815) (lf 101166211096614) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284664) (lf 1098968476816900132) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339626117) (lf 963875884313002048) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559221) (lf 9150593965840568942644) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 140754334302278) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 1062968266563715120) (lf 3359007) (lf 3359007))) (node (node (lf 810742502000967812) (lf 1117015860944044099) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98530627489893313900199942) (lf 9372062992111659581512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986864231) (lf 7305649320498383061004) (lf 7986864231) (lf 7986864231)) (lf 3424599)) (node (node (lf 25841409253391) (lf 8265105201110486532124) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 1130533258238197772) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121131123) (lf 140747420860436) (lf 8121131123) (lf 8121131123)) (lf 878296495806578716))))) (node (node (node (node (node (lf 286725) (lf 810737553593761820) (lf 286725) (lf 286725)) (node (lf 91277957943850287122169894) (lf 9372062967922403770396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784583) (lf 140754333827084) (lf 52232238784583) (lf 52232238784583)) (node (lf 13724918087124272316468) (lf 1153029266679037972) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624270987) (lf 963865983540813870) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 8264961095818015064110) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 1130512369261789222) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 101166076264484) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 1008911876090257472) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 864791189248278582) (lf 12684992669) (lf 12684992669)) (node (lf 1040479) (lf 130852286480464) (lf 1040479) (lf 1040479)) (node (lf 3522847) (lf 107764488208452) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 1144050655733727352) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 8265105227498765598796) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 747674507178983436) (lf 16577847527) (lf 16577847527)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 107212853329948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477613) (lf 9150395803058917769260) (lf 4362477613) (lf 4362477613)) (node (lf 1513262256791076936) (lf 1130534357884059662) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 69826975260759) (lf 747680006884605974) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11611119757) (lf 918833285130903604) (lf 11611119757) (lf 11611119757)) (node (lf 9076653869361651826838) (lf 8265060175009817395246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 138003205521456) (lf 8120967257) (lf 8120967257)) (node (lf 9445881521099734106334) (lf 1153030367264423972) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1543675913) (lf 1008916274136809539) (lf 1543675913) (lf 1543675913)) (node (lf 17114325175) (lf 1008906378532208694) (lf 17114325175) (lf 17114325175)) (node (lf 17248821465) (lf 675614716265152520) (lf 17248821465) (lf 17248821465)) (node (lf 3359031) (lf 891820483728162884) (lf 3359031) (lf 3359031))) (node (node (lf 3288653833) (lf 7527055294175667142684) (lf 3288653833) (lf 3288653833)) (node (lf 5973286983) (lf 698134917183275016) (lf 5973286983) (lf 5973286983)) (node (lf 15772246187) (lf 1153040261258608652) (lf 15772246187) (lf 15772246187)) (lf 3342691))) (node (node (node (lf 13221666949) (lf 810742501865848876) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 900814488709169196) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482329) (lf 101165472858134) (lf 16443482329) (lf 16443482329)) (node (lf 140204310421687) (lf 1153029266813255702) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 95667109314694) (lf 878307492667850806) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564861) (lf 8264961099116549947444) (lf 1564861) (lf 1564861)) (node (lf 190221820510282) (lf 138004682702958) (lf 190221820510282) (lf 190221820510282)) (node (lf 3195139) (lf 140748628820006) (lf 3195139) (lf 3195139))) (node (node (lf 14832345229) (lf 1117004865827602467) (lf 14832345229) (lf 14832345229)) (node (lf 1597507) (lf 7896125303430559924288) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 891813890416492552) (lf 1892547) (lf 1892547)) (node (lf 3227973) (lf 140750776565830) (lf 3227973) (lf 3227973))) (node (node (lf 15772016811) (lf 819740899323330588) (lf 15772016811) (lf 15772016811)) (node (lf 118760746303684) (lf 1130512367248523272) (lf 118760746303684) (lf 118760746303684)) (node (lf 69826438324271) (lf 1153011674090078222) (lf 69826438324271) (lf 69826438324271)) (lf 3195253))) (node (node (node (lf 11208417415) (lf 1116999921515298860) (lf 11208417415) (lf 11208417415)) (node (lf 134702322458773) (lf 9150593961442522431532) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 1130512369127571492) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131097) (lf 8781397866791225835556) (lf 8121131097) (lf 8121131097))) (node (node (lf 1220629) (lf 1144014369366499382) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 7896125296833490157620) (lf 1548349) (lf 1548349)) (node (lf 1843421) (lf 140754334285892) (lf 1843421) (lf 1843421)) (node (lf 3244303) (lf 135252279214128) (lf 3244303) (lf 3244303))) (node (node (lf 1351843) (lf 139651063988302) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 9150503904843137646664) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 1152999579327774732) (lf 15906676933) (lf 15906676933)) (lf 3178833)) (node (node (lf 1062944631225090188) (lf 9150485866255372320796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 747682759690207244) (lf 59928820162573) (lf 59928820162573)) (node (lf 17181819116) (lf 1107963581578215438) (lf 17181819116) (lf 17181819116)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 878301993364799516) (lf 1204357) (lf 1204357)) (node (lf 131403384971431) (lf 7527055302971760164908) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556239) (lf 747682759824424974) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712114405) (lf 9076861015148939018260) (lf 16712114405) (lf 16712114405))) (node (node (lf 24740957888523) (lf 1008901980485607470) (lf 24740957888523) (lf 24740957888523)) (node (lf 135802505339063) (lf 7527136368864564609070) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 1130533259983028262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208914994790460) (lf 140749837729828) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 712727) (lf 1116998268757762112) (lf 712727) (lf 712727)) (node (lf 532543) (lf 9371810780636921724982) (lf 532543) (lf 532543)) (node (lf 139653010940118) (lf 17181139024) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326247) (lf 972886383511928902) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120685952352403462) (lf 7084324429206577840156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963880284776317062) (lf 9371954907919625748556) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 76971183046668) (lf 16577781927) (lf 16577781927)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 1008892084880695324) (lf 4630618117) (lf 4630618117)) (node (lf 7717953587) (lf 819749695416352812) (lf 7717953587) (lf 7717953587)) (node (lf 5839151123) (lf 738675560972320788) (lf 5839151123) (lf 5839151123)) (node (lf 69826975031351) (lf 891795194289455126) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112710479093893) (lf 963869287243235380) (lf 112710479093893) (lf 112710479093893)) (node (lf 136902151184567) (lf 1008901980485697582) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384969) (lf 134150821412912) (lf 14564384969) (lf 14564384969)) (node (lf 9408965512754617893054) (lf 1107975676206120996) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 153933104447496) (lf 1117002671837872200) (lf 153933104447496) (lf 153933104447496)) (node (lf 1441187619047702576) (lf 9150548930943806783542) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942181) (lf 738665111048454152) (lf 942181) (lf 942181)) (node (lf 3391803) (lf 1153030369411907652) (lf 3391803) (lf 3391803))) (node (node (lf 401445) (lf 9150368772665060474908) (lf 401445) (lf 401445)) (node (lf 5436416069) (lf 1130485978969063432) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 7305586271203111387150) (lf 7315693645) (lf 7315693645)) (lf 3260777))) (node (node (node (lf 1543626759) (lf 878307491996762156) (lf 1543626759) (lf 1543626759)) (node (lf 11363716799950764670996) (lf 918828887218683948) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16443449493) (lf 137998776270870) (lf 16443449493) (lf 16443449493)) (node (lf 140204310192311) (lf 1107967979624726550) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1155209) (lf 918841538581725238) (lf 1155209) (lf 1155209)) (node (lf 2056381) (lf 7527136372163099492404) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 1130512371275055172) (lf 2056413) (lf 2056413)) (node (lf 3293443) (lf 891803991053746214) (lf 3293443) (lf 3293443))) (node (node (lf 157236471513110) (lf 1144026466477916236) (lf 157236471513110) (lf 157236471513110)) (node (lf 680003) (lf 963875879145553984) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1107986672530669576) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 9076861042636729712710) (lf 3211591) (lf 3211591))) (node (node (lf 26941055082509) (lf 9371765730346996776988) (lf 26941055082509) (lf 26941055082509)) (node (lf 118760746287240) (lf 1130522262853320712) (lf 118760746287240) (lf 118760746287240)) (node (lf 13503516619794991923246) (lf 972855590743572494) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3211639))) (node (node (node (lf 1122313) (lf 810743593928343587) (lf 1122313) (lf 1122313)) (node (lf 9002839869819446395028) (lf 7084360467899201519662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1062939682415673380) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303956299993) (lf 101166076002340) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1946329093) (lf 918839882200670272) (lf 1946329093) (lf 1946329093)) (node (lf 532541) (lf 963869282075787316) (lf 532541) (lf 532541)) (node (lf 1810589) (lf 1130522267014070342) (lf 1810589) (lf 1810589)) (node (lf 3424537) (lf 140750642249776) (lf 3424537) (lf 3424537))) (node (node (lf 1351717) (lf 1117010366271782998) (lf 1351717) (lf 1351717)) (node (lf 13758931077) (lf 1117002666804363336) (lf 13758931077) (lf 13758931077)) (node (lf 15369543845) (lf 828744804203675660) (lf 15369543845) (lf 15369543845)) (lf 3195219)) (node (node (lf 1433647) (lf 8265060165114212745244) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 101165472776204) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679251) (lf 1153052356020912142) (lf 7852679251) (lf 7852679251)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 900809546141335580) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260774) (lf 9371729710346070769708) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 138001058480142) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117027414004498612) (lf 7231862349700968775702) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9887797121270128132100) (lf 1144009971319988270) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 100617327796375) (lf 9150449847353957941294) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 16845832240) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089087) (lf 8781532974780047196196) (lf 2089087) (lf 2089087))) (node (node (lf 5838921751) (lf 1144021520621748288) (lf 5838921751) (lf 5838921751)) (node (lf 8523341879) (lf 9150485880549023481910) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 1130537662727225452) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506479) (lf 118759604551760) (lf 3506479) (lf 3506479))) (node (node (lf 819750800901554310) (lf 7895981168451274506268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 1144031961552699470) (lf 1646665) (lf 1646665)) (node (lf 1621361843396968520) (lf 1062950676525318156) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 1116982328255512604) (lf 9463472261) (lf 9463472261)) (node (lf 16308936883) (lf 7379562415175108132908) (lf 16308936883) (lf 16308936883)) (node (lf 1728659) (lf 101165472841748) (lf 1728659) (lf 1728659)) (node (lf 136905775538359) (lf 882806692101259286) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3154239499) (lf 1008905279020490804) (lf 3154239499) (lf 3154239499)) (node (lf 136351858475188) (lf 9150548926545760272430) (lf 136351858475188) (lf 136351858475188)) (node (lf 136903762043081) (lf 17181138992) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249067233) (lf 9076861023945032040484) (lf 17249067233) (lf 17249067233))) (node (node (lf 1286299) (lf 112155421147171) (lf 1286299) (lf 1286299)) (node (lf 175926223011888) (lf 9372062982216054931510) (lf 175926223011888) (lf 175926223011888)) (node (lf 106994141370981130044981282) (lf 828753600028393480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 1107993268392165444) (lf 3375425) (lf 3375425))) (node (node (lf 3154485291) (lf 810733700068573212) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 1130494775062216712) (lf 5973352521) (lf 5973352521)) (node (lf 15906726093) (lf 828752500919402510) (lf 15906726093) (lf 15906726093)) (lf 3162479))) (node (node (node (lf 4765048839) (lf 107213927071788) (lf 4765048839) (lf 4765048839)) (node (lf 103916265447589) (lf 9371864818334892130348) (lf 103916265447589) (lf 103916265447589)) (node (lf 990910679371776148) (lf 1130494776941264932) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9372063017957968232630) (lf 1153052356557783062) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 5570207763) (lf 963870381587324982) (lf 5570207763) (lf 5570207763)) (node (lf 2056383) (lf 9150449850652492824628) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 1130522266879852612) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 8781623047872106397734) (lf 3449251) (lf 3449251))) (node (node (lf 1843357) (lf 117653516173379) (lf 1843357) (lf 1843357)) (node (lf 1728707) (lf 8265105220901695832128) (lf 1728707) (lf 1728707)) (node (lf 893029) (lf 1153029265873731592) (lf 893029) (lf 893029)) (node (lf 3342663) (lf 1108004263508508752) (lf 3342663) (lf 3342663))) (node (node (lf 95119232770189) (lf 7896071240443822080028) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 1130537656016338952) (lf 15772262603) (lf 15772262603)) (node (lf 16040911023) (lf 1071957875914293262) (lf 16040911023) (lf 16040911023)) (lf 3449251))) (node (node (node (lf 13490004101) (lf 819750800632234030) (lf 13490004101) (lf 13490004101)) (node (lf 65424633258023) (lf 7896017207143898185774) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 140754334023716) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641107641) (lf 972867685371478052) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99516339626131) (lf 105558351306816) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009373) (lf 8265105214304626065460) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 1130537660177088582) (lf 6510338127) (lf 6510338127)) (node (lf 3473693) (lf 118753162035248) (lf 3473693) (lf 3473693))) (node (node (lf 99517413499013) (lf 1144031961552699459) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687948871) (lf 9371909869724328706120) (lf 56630687948871) (lf 56630687948871)) (node (lf 974951) (lf 738667307924226060) (lf 974951) (lf 974951)) (lf 3342675)) (node (node (lf 26941189316623) (lf 1008892084881047580) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 1130512367516958732) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 7305649324896429572116) (lf 16577880243) (lf 16577880243)) (lf 112163272884259)))) (node (node (node (node (lf 1335435) (lf 918820090991370268) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 7527082324569524437036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 1130512367651176462) (lf 53331750412361) (lf 53331750412361)) (node (lf 69827109511255) (lf 8781388851895389683734) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 112710479093899) (lf 878307492533633076) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010591510958326464662) (lf 8265042160611307880494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 138001997414448) (lf 5973401673) (lf 5973401673)) (node (lf 14093884494345342271550) (lf 8707755005684329529380) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 117657878806662) (lf 963880277192015907) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953575607) (lf 8265060179407863906358) (lf 12953575607) (lf 12953575607)) (node (lf 15101321433) (lf 1130538762373087342) (lf 15101321433) (lf 15101321433)) (node (lf 3326259) (lf 17181376592) (lf 3326259) (lf 3326259))) (node (node (lf 8486322024707295297670) (lf 6641611578635998052380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 9150593984532266614870) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 1153030365653811212) (lf 15906726091) (lf 15906726091)) (lf 3195235))) (node (node (node (lf 10000375941) (lf 1144000075715338268) (lf 10000375941) (lf 10000375941)) (node (lf 8929043885775664726162) (lf 8265006130714777223212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564352197) (lf 137998642053140) (lf 14564352197) (lf 14564352197)) (node (lf 136905775440087) (lf 1107986673470193686) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5301985295) (lf 1144013269854871604) (lf 5301985295) (lf 5301985295)) (node (lf 499763) (lf 9372062977818008420398) (lf 499763) (lf 499763)) (node (lf 136904298930377) (lf 12349300816) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248821441) (lf 101166210220070) (lf 17248821441) (lf 17248821441))) (node (node (lf 156134677913620) (lf 963882483530252364) (lf 156134677913620) (lf 156134677913620)) (node (lf 141300197728441) (lf 8265042170506912530496) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876163) (lf 101164196954120) (lf 1876163) (lf 1876163)) (node (lf 3522881) (lf 1153055658179723332) (lf 3522881) (lf 3522881))) (node (node (lf 11745468587) (lf 9371756723147742019612) (lf 11745468587) (lf 11745468587)) (node (lf 99135164195684672269221896) (lf 138001058430984) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906480301) (lf 7969732108252646506510) (lf 15906480301) (lf 15906480301)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 1008900885470511148) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025317) (lf 1144008871808450604) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854576788) (lf 138001058660388) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2039929) (lf 7305658340891777351716) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1116992774085738550) (lf 12013707411) (lf 12013707411)) (node (lf 1400987) (lf 8265042163909842763828) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 1130534361507938372) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 108863999754288) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 136347495546915) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 9371954901322555981888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 972852292208951304) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 1108016358136594512) (lf 3457357) (lf 3457357))) (node (node (lf 130303739076749) (lf 7527172387765978988572) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1130481581190922252) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 891790796914212878) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3391869))) (node (node (node (lf 5033287691) (lf 878307492130979886) (lf 5033287691) (lf 5033287691)) (node (lf 11437512784544503578646) (lf 7084369475098456277038) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415255) (lf 138001058676774) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812229816) (lf 1107975676205858852) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537312389) (lf 963875879145463872) (lf 10537312389) (lf 10537312389)) (node (lf 12953559213) (lf 9371954894725486215220) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 118757658394704) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 1071975465952673840) (lf 3408159) (lf 3408159))) (node (node (lf 1026919682631049378) (lf 1117015865977405536) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217785703672605851654) (lf 963882476215320652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 738667310071709708) (lf 7449927751) (lf 7449927751)) (lf 3539287)) (node (node (lf 61026049810471) (lf 9150548916650155622428) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062962225558880396) (lf 1071941932861472780) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852679221) (lf 891813891221798932) (lf 7852679221) (lf 7852679221)) (lf 783712100156727324))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810733699330375708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169870) (lf 6641611587432091074604) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028331806791) (lf 1130485979371716622) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712114419) (lf 891794095449096212) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624500363) (lf 963877534318641198) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 9150404811357684154414) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 91269867634726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 972878685588357156) (lf 2056435) (lf 2056435))) (node (node (lf 188435) (lf 1008913531800387648) (lf 188435) (lf 188435)) (node (lf 1564735) (lf 7896071254737473241142) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 138004682096720) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 972885284000301124) (lf 3178789) (lf 3178789))) (node (node (lf 3691372583) (lf 1144050653250650179) (lf 3691372583) (lf 3691372583)) (node (lf 127007083520135) (lf 9150548943038434689100) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911047) (lf 1153012773467504652) (lf 16040911047) (lf 16040911047)) (lf 3473755))) (node (node (node (lf 1089541) (lf 963856087935901724) (lf 1089541) (lf 1089541)) (node (lf 1369129474381430828) (lf 9371756731943835041836) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513262256791060552) (lf 1130537656418992142) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826975260727) (lf 9076545764274534137878) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 13758603405) (lf 918841538447507508) (lf 13758603405) (lf 13758603405)) (node (lf 9076653868811560468630) (lf 9150503890549486485550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 129752774836272) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099734106302) (lf 972867685371740196) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5972877333) (lf 1008916280780783688) (lf 5972877333) (lf 5972877333)) (node (lf 17114325167) (lf 1116992771199713334) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942040) (lf 1153003977105915912) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408183) (lf 7969885260326791331908) (lf 3408183) (lf 3408183))) (node (node (lf 401447) (lf 783712102304301084) (lf 401447) (lf 401447)) (node (lf 48933166964745) (lf 1130480481410842632) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 9076861010750892507148) (lf 1941613) (lf 1941613)) (lf 3178857))) (node (node (node (lf 13221798021) (lf 878300894926897196) (lf 13221798021) (lf 13221798021)) (node (lf 11363464594523139899412) (lf 7896107278036934131756) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14832836757) (lf 138001058545686) (lf 14832836757) (lf 14832836757)) (node (lf 135805995245751) (lf 891795194960723990) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 9597722761) (lf 900827140072210486) (lf 9597722761) (lf 9597722761)) (node (lf 1548467) (lf 9150404814656219037748) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 138005085356148) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 891813892429758502) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 1117004868713644108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 8265060184905422045248) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 101164197216264) (lf 1892515) (lf 1892515)) (node (lf 3260741) (lf 8707836089169320017990) (lf 3260741) (lf 3260741))) (node (node (lf 8633859947400709554314) (lf 7896026204447548293148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972888033719779464) (lf 85221278613512) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826438291535) (lf 7969741115451901263886) (lf 69826438291535) (lf 69826438291535)) (lf 3277173))) (node (node (node (lf 13355901063) (lf 1144008874291871788) (lf 13355901063) (lf 13355901063)) (node (lf 6936804533563976614036) (lf 9371954890327439704108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 90170356006948) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693419988264583256) (lf 9002758795676143108132) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1946329107) (lf 900825483422752832) (lf 1946329107) (lf 1946329107)) (node (lf 4362575925) (lf 8265060178308352278580) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 108862053679174) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 17181376560) (lf 3260687) (lf 3260687))) (node (node (lf 1368227) (lf 1008923970718318659) (lf 1368227) (lf 1368227)) (node (lf 15369576645) (lf 9371864833728054919240) (lf 15369576645) (lf 15369576645)) (node (lf 15906676901) (lf 828743704692031500) (lf 15906676901) (lf 15906676901)) (lf 3211601)) (node (node (lf 1062952877763674252) (lf 9371846795140289593372) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551661581) (lf 1130494775330652172) (lf 59928551661581) (lf 59928551661581)) (node (lf 2097390) (lf 140747018469390) (lf 2097390) (lf 2097390)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 864780749122306076) (lf 1335429) (lf 1335429)) (node (lf 131404458746023) (lf 783720898397323308) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197523471) (lf 1130494775464869902) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905641205941) (lf 6125057705276382412822) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 42333143932939) (lf 1008913530592428078) (lf 42333143932939) (lf 42333143932939)) (node (lf 101717107859607) (lf 864786791201767470) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 1130534359494672422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25502318652) (lf 7305793448880598712356) (lf 25502318652) (lf 25502318652))) (node (node (lf 5838659591) (lf 1116999922857476160) (lf 5838659591) (lf 5838659591)) (node (lf 8523358271) (lf 900819986267308086) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 17181925456) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 1071965575314260038) (lf 3244331) (lf 3244331))) (node (node (lf 100617059360903) (lf 7379472334386467536924) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 9372062994310682837068) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 972854491231944716) (lf 15503777959) (lf 15503777959)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 1008895937198424092) (lf 2483200005) (lf 2483200005)) (node (lf 92487031301390908245950482) (lf 7896026213243641315372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512451469747699730) (lf 1130493676355878932) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113038991888536552793096246) (lf 82468741185558) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 112711552966797) (lf 963869282075697204) (lf 112711552966797) (lf 112711552966797)) (node (lf 136902151184565) (lf 1116988373153202222) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711885015) (lf 138005084799024) (lf 16711885015) (lf 16711885015)) (node (lf 17249067257) (lf 140748494864420) (lf 17249067257) (lf 17249067257))) (node (node (lf 153937533648916) (lf 1144024267454660680) (lf 153937533648916) (lf 153937533648916)) (node (lf 175926223028284) (lf 9371909859828724056118) (lf 175926223028284) (lf 175926223028284)) (node (lf 827427) (lf 8707601867903835865096) (lf 827427) (lf 827427)) (node (lf 3506491) (lf 972885277557784644) (lf 3506491) (lf 3506491))) (node (node (lf 303113) (lf 9371729701549977747484) (lf 303113) (lf 303113)) (node (lf 44535120437257) (lf 738675560167014408) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 1153003977508569102) (lf 7315693613) (lf 7315693613)) (lf 3309929))) (node (node (node (lf 2617368583) (lf 900827139401121836) (lf 2617368583) (lf 2617368583)) (node (lf 101716973740197) (lf 7896125292435443646508) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832672917) (lf 1130522263792844822) (lf 14832672917) (lf 14832672917)) (node (lf 135805189939383) (lf 140747555340310) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9530605704) (lf 100060793061411) (lf 9530605704) (lf 9530605704)) (node (lf 1564851) (lf 864790089736650804) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 107762542051396) (lf 1810587) (lf 1810587)) (node (lf 3318163) (lf 1153030367398641702) (lf 3318163) (lf 3318163))) (node (node (lf 157236471513102) (lf 1144026468625399884) (lf 157236471513102) (lf 157236471513102)) (node (lf 1614019) (lf 1008911876090347584) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 7305793433487435923464) (lf 1990851) (lf 1990851)) (node (lf 3227975) (lf 1153055658313941062) (lf 3227975) (lf 3227975))) (node (node (lf 59926672416805) (lf 7379562406379015110684) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 1062934733338279944) (lf 1663051) (lf 1663051)) (node (lf 17114718443) (lf 140747018207246) (lf 17114718443) (lf 17114718443)) (lf 3252619))) (node (node (node (lf 73735) (lf 810743601377476654) (lf 73735) (lf 73735)) (node (lf 9002857884217955877012) (lf 7379508373079091216430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 1130533259848810532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956299961) (lf 882795691481890852) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3557007381) (lf 918841539252813888) (lf 3557007381) (lf 3557007381)) (node (lf 4094074925) (lf 1008905279020580916) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1062958374113345606) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 108857020432432) (lf 3375389) (lf 3375389))) (node (node (lf 3557138469) (lf 1117010363385823299) (lf 3557138469) (lf 3557138469)) (node (lf 8412634141899923931268) (lf 1144024264971239496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820014244) (lf 675616915288408076) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227987)) (node (node (lf 26941189349415) (lf 9150503880653881835548) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 138001058463756) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896979) (lf 738671705970737172) (lf 7986896979) (lf 7986896979)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 900805692213452828) (lf 1335431) (lf 1335431)) (node (lf 1071952929991475342) (lf 6715425585324827770924) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644899552838074382) (lf 882790748645785614) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 7305649325995941199894) (lf 2023543) (lf 2023543))) (node (node (lf 10537246859) (lf 1144021519413788718) (lf 10537246859) (lf 10537246859)) (node (lf 135801968418983) (lf 9371810776238875213870) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769431) (lf 107762541953072) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640414) (lf 9002893903664964468772) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118209782145171) (lf 918844280247222307) (lf 118209782145171) (lf 118209782145171)) (node (lf 516143) (lf 9371846809433940754486) (lf 516143) (lf 516143)) (node (lf 193520556818520) (lf 1108015261108060268) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178801) (lf 130854232637520) (lf 3178801) (lf 3178801))) (node (node (lf 1035927981531652258) (lf 8264916049926136627228) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 1117015860944044110) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 140749837533196) (lf 7449976939) (lf 7449976939)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 1116978477548462108) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 7527136367765052981292) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 138001058529300) (lf 16309215443) (lf 16309215443)) (node (lf 140204444672231) (lf 891813891356016662) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5301723147) (lf 1008913530995081268) (lf 5301723147) (lf 5301723147)) (node (lf 136352328261814) (lf 9371909855430677545006) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272265) (lf 17181925424) (lf 15101272265) (lf 15101272265)) (node (lf 17249067201) (lf 9076870031144286797860) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269907) (lf 112163272900684) (lf 1269907) (lf 1269907)) (node (lf 141300197744825) (lf 7527172407557188288576) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 7231871349203642138632) (lf 1892581) (lf 1892581)) (node (lf 3408193) (lf 140750642348100) (lf 3408193) (lf 3408193))) (node (node (lf 3020251147) (lf 7896017197248293535772) (lf 3020251147) (lf 3020251147)) (node (lf 48933703852041) (lf 85221278351368) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 7231862345302922264590) (lf 15906726061) (lf 15906726061)) (lf 3211631))) (node (node (node (lf 9597689991) (lf 963864884028997667) (lf 9597689991) (lf 9597689991)) (node (lf 103916265447573) (lf 963864884029276204) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854691476) (lf 90170355744804) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 9150697582724241866934) (lf 747687701318516772) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422740499) (lf 1008906383028650038) (lf 3422740499) (lf 3422740499)) (node (lf 1466539) (lf 9371810779537410097204) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 1062957274601717828) (lf 1826971) (lf 1826971)) (node (lf 3457285) (lf 9076861025044543668262) (lf 3457285) (lf 3457285))) (node (node (lf 1843393) (lf 117660831105102) (lf 1843393) (lf 1843393)) (node (lf 1613893) (lf 9150548936441364922432) (lf 1613893) (lf 1613893)) (node (lf 958565) (lf 891787498379329544) (lf 958565) (lf 958565)) (node (lf 3408201) (lf 140751984590928) (lf 3408201) (lf 3408201))) (node (node (lf 130303739125925) (lf 8265006121918684200988) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 1130538755527983112) (lf 13758980235) (lf 13758980235)) (node (lf 17114718383) (lf 140749837549582) (lf 17114718383) (lf 17114718383)) (lf 3187075))) (node (node (node (lf 109960357789828) (lf 864786790262095907) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424633258007) (lf 8264952088618760306734) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038389123694614) (lf 91269867372582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956054201) (lf 1062939679261065252) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537312403) (lf 107215269249088) (lf 10537312403) (lf 10537312403)) (node (lf 499757) (lf 9150548929844295155764) (lf 499757) (lf 499757)) (node (lf 8523620447) (lf 1130538759688732742) (lf 8523620447) (lf 8523620447)) (node (lf 3490077) (lf 129749620490288) (lf 3490077) (lf 3490077))) (node (node (lf 125906229502117) (lf 1144031966183538774) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834057990151) (lf 9150593976835685220424) (lf 47834057990151) (lf 47834057990151)) (node (lf 843847) (lf 828752500785184780) (lf 843847) (lf 843847)) (lf 3359063)) (node (node (lf 61026184060967) (lf 1116978477548552220) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 85221547048972) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 738671708118220820) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 136350381572163)))) (node (node (node (node (lf 1597579) (lf 918841536836894748) (lf 1597579) (lf 1597579)) (node (lf 3288719405) (lf 810742496161595436) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395977) (lf 85221681266702) (lf 53331750395977) (lf 53331750395977)) (node (lf 69827109511223) (lf 9076536757075279380502) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10537246853) (lf 900818892459933748) (lf 10537246853) (lf 10537246853)) (node (lf 9076653869361651925158) (lf 9150485876150976970798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 10402529328) (lf 8120901719) (lf 8120901719)) (node (lf 141304358953199) (lf 8781541981979301953572) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 117659959222418) (lf 963880277192015939) (lf 117659959222418) (lf 117659959222418)) (node (lf 12953575599) (lf 9150503894947532996662) (lf 12953575599) (lf 12953575599)) (node (lf 17248821471) (lf 6051162634893771505672) (lf 17248821471) (lf 17248821471)) (node (lf 3375413) (lf 1108004267937939544) (lf 3375413) (lf 3375413))) (node (node (lf 3288653861) (lf 6715398554930970476572) (lf 3288653861) (lf 3288653861)) (node (lf 48933703852103) (lf 9371954913417183887446) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726059) (lf 1062926485121794060) (lf 15906726059) (lf 15906726059)) (lf 3228003))) (node (node (node (lf 11074117765) (lf 1144021518205829148) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 9150449846254446313516) (lf 1482805) (lf 1482805)) (node (lf 16443449555) (lf 1130533258775068692) (lf 16443449555) (lf 16443449555)) (node (lf 136905775440055) (lf 140749837615126) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 9961593105863866925062) (lf 1144021519816441908) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 516147) (lf 7084369478396991160372) (lf 516147) (lf 516147)) (node (lf 1117015867454570696) (lf 16845832272) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1157564758855778496) (lf 91264834207782) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 156134677913612) (lf 1008918477656555596) (lf 156134677913612) (lf 156134677913612)) (node (lf 17248559293) (lf 9150485886046581620800) (lf 17248559293) (lf 17248559293)) (node (lf 1876131) (lf 74772159791112) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 972886377069412422) (lf 3547567) (lf 3547567))) (node (node (lf 11611234443) (lf 7084369465202851627036) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 882790748243132424) (lf 110514274869385) (lf 110514274869385)) (node (lf 1067481769849749676) (lf 8781388847497343172622) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3309935))) (node (node (node (lf 10134610055) (lf 1008900880973979692) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025301) (lf 8265105209906579554348) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 882795697320525860) (lf 1761367) (lf 1761367)) (node (lf 8121147509) (lf 747687703466000420) (lf 8121147509) (lf 8121147509))) (node (node (lf 12013723795) (lf 1116999922186387510) (lf 12013723795) (lf 12013723795)) (node (lf 2056363) (lf 9150485879449511854132) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 1130537660042870852) (lf 2056395) (lf 2056395)) (node (lf 3178765) (lf 12348686384) (lf 3178765) (lf 3178765))) (node (node (lf 319523) (lf 136350381572174) (lf 319523) (lf 319523)) (node (lf 11953940559313576148996) (lf 9372062987713613070400) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 140746615816200) (lf 7852564549) (lf 7852564549)) (node (lf 3359055) (lf 9076861052532334362712) (lf 3359055) (lf 3359055))) (node (node (lf 130304812884109) (lf 900805692616146972) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551710733) (lf 1130484879725854732) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248936173) (lf 7969885230639977381902) (lf 17248936173) (lf 17248936173)) (lf 3416479))) (node (node (node (lf 9597722763) (lf 918841538044854318) (lf 9597722763) (lf 9597722763)) (node (lf 11437512780695877238806) (lf 7527091332868290822190) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118211661586583) (lf 882796796832153638) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521802424) (lf 140748494602276) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12147990677) (lf 963877535526600768) (lf 12147990677) (lf 12147990677)) (node (lf 12953559197) (lf 9372062981116543303732) (lf 12953559197) (lf 12953559197)) (node (lf 778327) (lf 138003205521488) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 140751984590896) (lf 3440927) (lf 3440927))) (node (node (lf 1026915284114751620) (lf 1144037461594194016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 1008918473160114252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 7969732107153134878732) (lf 7986798663) (lf 7986798663)) (lf 3277145)) (node (node (lf 61026049810447) (lf 9371909845535072895004) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472097464460) (lf 1130534357749841932) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121131109) (lf 101165002522644) (lf 8121131109) (lf 8121131109)) (lf 783715955829489692))))) (node (node (node (node (node (lf 1106053) (lf 878300893853155356) (lf 1106053) (lf 1106053)) (node (lf 91277957943849737030778894) (lf 6715398563727063498796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 738675560569667598) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905641320629) (lf 1107966880113098772) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7453250302387237781643) (lf 1008901980485435427) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015777091751) (lf 9371765740242601426990) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 137999850012710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 1062950678135930916) (lf 2056427) (lf 2056427))) (node (node (lf 188423) (lf 1116998268757737507) (lf 188423) (lf 188423)) (node (lf 4362592311) (lf 8265006136212335362102) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 138005084799056) (lf 17114603743) (lf 17114603743)) (node (lf 3309861) (lf 140750643200068) (lf 3309861) (lf 3309861))) (node (node (lf 3691307015) (lf 6641602571436743295004) (lf 3691307015) (lf 3691307015)) (node (lf 127008023044231) (lf 9371909871923351961676) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 101164465389580) (lf 16040911015) (lf 16040911015)) (lf 3490139))) (node (node (node (lf 1409359877) (lf 963859940924637212) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 7084369473998944649260) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1130538755930636302) (lf 1728595) (lf 1728595)) (node (lf 69826975162455) (lf 1153012774138593302) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 13758734477) (lf 107214463942708) (lf 13758734477) (lf 13758734477)) (node (lf 106115288719541) (lf 9371864819434403758126) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691900407449987498056) (lf 138004547862576) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9445881521099733975230) (lf 1071946878650286116) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5972877321) (lf 1117002669690388552) (lf 5972877321) (lf 5972877321)) (node (lf 1581121) (lf 1144014369366589494) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 738665108900970504) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 8781541999571487998020) (lf 3424567) (lf 3424567))) (node (node (lf 319497) (lf 7895990175650529263644) (lf 319497) (lf 319497)) (node (lf 4899528713) (lf 698136016694919176) (lf 4899528713) (lf 4899528713)) (node (lf 7315742797) (lf 6051198666989325418510) (lf 7315742797) (lf 7315742797)) (lf 3211625))) (node (node (node (lf 7231862348606289805445) (lf 819749701120606252) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11363716799950764785700) (lf 8265042159511796252716) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16443449541) (lf 1130511268676403222) (lf 16443449541) (lf 16443449541)) (node (lf 140204310323415) (lf 1153030366324899862) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171597) (lf 918834384642424867) (lf 1171597) (lf 1171597)) (node (lf 1548459) (lf 9371765743541136310324) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 138005219573878) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 882796791798988838) (lf 3227907) (lf 3227907))) (node (node (lf 157234323701774) (lf 1117004865827602499) (lf 157234323701774) (lf 157234323701774)) (node (lf 581699) (lf 9150503900445091135552) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 972878683709308936) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 8781623065464292442182) (lf 3293509) (lf 3293509))) (node (node (lf 1417261) (lf 8264961085922410414108) (lf 1417261) (lf 1417261)) (node (lf 110514207752328) (lf 137997836746760) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438291503) (lf 1153012773601722382) (lf 69826438291503) (lf 69826438291503)) (lf 3309941))) (node (node (node (lf 13356032135) (lf 1144008871808360492) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 9372062976718496792620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 137999715794980) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956300021) (lf 9076545771971115532324) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 3556941843) (lf 900827140743299136) (lf 3556941843) (lf 3556941843)) (node (lf 4362575917) (lf 9150503893848021368884) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 138001997496390) (lf 15101304989) (lf 15101304989)) (node (lf 3375385) (lf 891820483057057840) (lf 3375385) (lf 3375385))) (node (node (lf 1400995) (lf 1008923977362178134) (lf 1400995) (lf 1400995)) (node (lf 13490495621) (lf 963880277192065096) (lf 13490495621) (lf 13490495621)) (node (lf 16443547845) (lf 6051207673089068548108) (lf 16443547845) (lf 16443547845)) (lf 3244369)) (node (node (lf 8707709974640019669132) (lf 918820091125661724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386436) (lf 85221546786828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2097388) (lf 8781623034677966864398) (lf 2097388) (lf 2097388)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 864776894858919964) (lf 1597573) (lf 1597573)) (node (lf 131403384938639) (lf 7895990184446622285868) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 85221681004558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712114357) (lf 738672805482364950) (lf 16712114357) (lf 16712114357))) (node (node (lf 42333143932933) (lf 1116988376039227438) (lf 42333143932933) (lf 42333143932933)) (node (lf 135802102669479) (lf 7896071250339426730030) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 140754334040102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25502253116) (lf 882795692287361060) (lf 25502253116) (lf 25502253116))) (node (node (lf 5838921751) (lf 1144019869408149568) (lf 5838921751) (lf 5838921751)) (node (lf 4228309039) (lf 7896107283534492270646) (lf 4228309039) (lf 4228309039)) (node (lf 53332690018385) (lf 1130534362850115672) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359023) (lf 1107994372333289542) (lf 3359023) (lf 3359023))) (node (node (lf 127005875364007) (lf 7527046286976412385308) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 1008923970718318670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720617126) (lf 1062926485121531916) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 1008892084880957468) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 1761491) (lf 747682760227078164) (lf 1761491) (lf 1761491)) (node (lf 140204444672243) (lf 1107967979624464406) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7527046286980775231620) (lf 1008905279020367907) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105565532897460) (lf 1144009971320078382) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509769) (lf 135250333057072) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304358969569) (lf 8707836070477622345764) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 153937533648904) (lf 1144024264971190339) (lf 153937533648904) (lf 153937533648904)) (node (lf 1441187619047702576) (lf 9150593966940080570422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876579) (lf 9002749773083725561864) (lf 876579) (lf 876579)) (node (lf 3522875) (lf 1071964470836330564) (lf 3522875) (lf 3522875))) (node (node (lf 401417) (lf 7084360458003596869660) (lf 401417) (lf 401417)) (node (lf 5973286981) (lf 1130493675550572552) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 6125057700878335901710) (lf 7315497005) (lf 7315497005)) (lf 3244397))) (node (node (node (lf 4764852231) (lf 918828892922937388) (lf 4764852231) (lf 4764852231)) (node (lf 99517816152213) (lf 8265060173910305767468) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443285653) (lf 1062934734277804054) (lf 16443285653) (lf 16443285653)) (node (lf 9372063017957968363734) (lf 1153040261929697302) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1204243) (lf 107214598160438) (lf 1204243) (lf 1204243)) (node (lf 1564843) (lf 7896071253637961613364) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 138001863278660) (lf 1827027) (lf 1827027)) (node (lf 3326211) (lf 972868784883367974) (lf 3326211) (lf 3326211))) (node (node (lf 1288081174635397134) (lf 117653516173347) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1630403) (lf 1116998268757852224) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 882780299124572168) (lf 1990819) (lf 1990819)) (node (lf 3260743) (lf 1153056757825585222) (lf 3260743) (lf 3260743))) (node (node (lf 59926672416781) (lf 7527136358968959959068) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 1130533257969762312) (lf 5302231115) (lf 5302231115)) (node (lf 16040943791) (lf 891813890819145742) (lf 16040943791) (lf 16040943791)) (lf 3277175))) (node (node (node (lf 598025) (lf 878300895061114926) (lf 598025) (lf 598025)) (node (lf 9002857885867424645268) (lf 7527082325669036064814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 1071946881670430756) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775325369) (lf 891802890870849572) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3556941829) (lf 105558351282211) (lf 3556941829) (lf 3556941829)) (node (lf 4094074909) (lf 1116991671688085556) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1130533262130511942) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 1062958370958917680) (lf 3391773) (lf 3391773))) (node (node (lf 55528894275589) (lf 1117010368419266646) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 8265105225299742343240) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1153003977374351372) (lf 1892455) (lf 1892455)) (lf 3277139)) (node (node (lf 26941189349391) (lf 9371864809538799108124) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871693) (lf 882790748511567884) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 828752501322055700) (lf 16577896691) (lf 16577896691)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 900827138327379996) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260750) (lf 7084360466799689891884) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 1130511268139532302) (lf 44535523156041) (lf 44535523156041)) (node (lf 69827109511283) (lf 738672807629848598) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 11610988683) (lf 819754099167117364) (lf 11610988683) (lf 11610988683)) (node (lf 135802505322663) (lf 900815588220796974) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288983) (lf 138001863180336) (lf 6510288983) (lf 6510288983)) (node (lf 1720444884563509310) (lf 891802891542118436) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118209782145159) (lf 918844288233209928) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341871) (lf 918834384776822838) (lf 8523341871) (lf 8523341871)) (node (lf 193520556818512) (lf 1130538762238869612) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244337) (lf 134152767570000) (lf 3244337) (lf 3244337))) (node (node (lf 1035923583015338118) (lf 9150359765465805717532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 1144037459110920270) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960523) (lf 7969885229540465754124) (lf 7449960523) (lf 7449960523)) (lf 3539297))) (node (node (node (lf 11074084997) (lf 1116999920441557020) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 864785691690139692) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 891797948303196180) (lf 14430134419) (lf 14430134419)) (node (lf 140204444672215) (lf 101165136740374) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3154239495) (lf 1116991674574110772) (lf 3154239495) (lf 3154239495)) (node (lf 136352328261812) (lf 9150593962542034059310) (lf 136352328261812) (lf 136352328261812)) (node (lf 16711950553) (lf 138001864130628) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 1153052357497307172) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269899) (lf 963882476215304227) (lf 1269899) (lf 1269899)) (node (lf 17248559295) (lf 900825483825446976) (lf 17248559295) (lf 17248559295)) (node (lf 1925349) (lf 747672310303211528) (lf 1925349) (lf 1925349)) (node (lf 3440961) (lf 1153040265016705092) (lf 3440961) (lf 3440961))) (node (node (lf 7181017131) (lf 8264952078723155656732) (lf 7181017131) (lf 7181017131)) (node (lf 5436416009) (lf 137997836484616) (lf 5436416009) (lf 5436416009)) (node (lf 15906676941) (lf 7305649321597894688782) (lf 15906676941) (lf 15906676941)) (lf 3244399))) (node (node (node (lf 10134560903) (lf 963864889196724268) (lf 10134560903) (lf 10134560903)) (node (lf 134702859493557) (lf 1008900880974069804) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098997070428668052) (lf 137999715532836) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9372063017957162926262) (lf 828753601907441700) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5570224147) (lf 1008906378532118582) (lf 5570224147) (lf 5570224147)) (node (lf 1466523) (lf 900818886755680308) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 1130533261996294212) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 9076897053841562697766) (lf 3482023) (lf 3482023))) (node (node (lf 15033958556) (lf 123151745400899) (lf 15033958556) (lf 15033958556)) (node (lf 11953940561512800755778) (lf 9371909865326282195008) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 827461) (lf 7969885227341442498568) (lf 827461) (lf 827461)) (node (lf 3293515) (lf 1108015258624950352) (lf 3293515) (lf 3293515))) (node (node (lf 130303739125901) (lf 9150449837458353291292) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 140747891343368) (lf 15772246155) (lf 15772246155)) (node (lf 140203773485231) (lf 882783597659455502) (lf 140203773485231) (lf 140203773485231)) (lf 3219847))) (node (node (node (lf 1006739467) (lf 864786796906020910) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 9150395804158429397038) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 137999849750566) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315284696) (lf 1071946878650023972) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12147925139) (lf 963875879145439267) (lf 12147925139) (lf 12147925139)) (node (lf 499741) (lf 9371909858729212428340) (lf 499741) (lf 499741)) (node (lf 794719) (lf 140750777180230) (lf 794719) (lf 794719)) (node (lf 3522845) (lf 17180524592) (lf 3522845) (lf 3522845))) (node (node (lf 125906229436549) (lf 1117015863829921888) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848834) (lf 9371954905720602493000) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 843815) (lf 7231862344203410636812) (lf 843815) (lf 843815)) (lf 3408215)) (node (node (lf 61026184060943) (lf 1144000075715428380) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 1062934733606715404) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007157) (lf 101165002260500) (lf 2007157) (lf 2007157)) (lf 774708756574732316)))) (node (node (node (node (lf 1335443) (lf 89620667285532) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 7896017206044386557996) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292552) (lf 1062934733740933134) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 66528440279127) (lf 747680004737122326) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 11610988677) (lf 900827139937992756) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925142) (lf 9371846805035894243374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 16844980272) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304358953183) (lf 9002902910864219226148) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 963870385950048390) (lf 963880284506996808) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114341567) (lf 9371864823832450269238) (lf 17114341567) (lf 17114341567)) (node (lf 15101305049) (lf 630578717843881992) (lf 15101305049) (lf 15101305049)) (node (lf 3391797) (lf 1108015263054217324) (lf 3391797) (lf 3391797))) (node (node (lf 2617548809) (lf 7084333436405832597532) (lf 2617548809) (lf 2617548809)) (node (lf 5436416071) (lf 9372062999808240975958) (lf 5436416071) (lf 5436416071)) (node (lf 16040943819) (lf 140746884251660) (lf 16040943819) (lf 16040943819)) (lf 3260771))) (node (node (node (lf 13221601413) (lf 783720904101576748) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412517) (lf 9371810775139363586092) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564352149) (lf 85222217875478) (lf 14564352149) (lf 14564352149)) (node (lf 136905775308983) (lf 7305793441184017317910) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11745222795) (lf 864791194952532022) (lf 11745222795) (lf 11745222795)) (node (lf 417835) (lf 7527091336166825705524) (lf 417835) (lf 417835)) (node (lf 778323) (lf 138003206307928) (lf 778323) (lf 778323)) (node (lf 3162371) (lf 972868784883105830) (lf 3162371) (lf 3162371))) (node (node (lf 10537312397) (lf 1008918473160097859) (lf 10537312397) (lf 10537312397)) (node (lf 17248559289) (lf 9371846814931498893376) (lf 17248559289) (lf 17248559289)) (node (lf 1925351) (lf 1098953083654111240) (lf 1925351) (lf 1925351)) (node (lf 3178821) (lf 1071965570347958342) (lf 3178821) (lf 3178821))) (node (node (lf 15772000427) (lf 7379517370382741323804) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125705) (lf 1130511267736879112) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 9002749776382260445198) (lf 1957999) (lf 1957999)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 1008913530458210348) (lf 11208351879) (lf 11208351879)) (node (lf 103915996881045) (lf 9150548925446248644652) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254355) (lf 1130511269615927332) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440393817) (lf 7969741127546529169444) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14161207443) (lf 1144014369366392867) (lf 14161207443) (lf 14161207443)) (node (lf 2056347) (lf 9371846808334429126708) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 1130538759554515012) (lf 1663131) (lf 1663131)) (node (lf 3244301) (lf 129754720993328) (lf 3244301) (lf 3244301))) (node (node (lf 352291) (lf 136352529055822) (lf 352291) (lf 352291)) (node (lf 11953940561512599404548) (lf 918844280381472840) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 9076861008551869251592) (lf 7852564517) (lf 7852564517)) (node (lf 3408207) (lf 9076870070726705397868) (lf 3408207) (lf 3408207))) (node (node (lf 846771849111306380) (lf 7896107269240841109532) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 738675560435449868) (lf 59928820162629) (lf 59928820162629)) (node (lf 17181819116) (lf 1153030365788028942) (lf 17181819116) (lf 17181819116)) (lf 3441021))) (node (node (node (lf 11476770955) (lf 107214061289518) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544503480342) (lf 819750794927980590) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804116164759) (lf 1130511269750145062) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315055288) (lf 882806693040783396) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12147925125) (lf 1008911876090232867) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 7379562420672666271798) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 129752774836304) (lf 8523604047) (lf 8523604047)) (node (lf 3473695) (lf 1108015258624950320) (lf 3473695) (lf 3473695))) (node (node (lf 1026919682161262724) (lf 1144037459110920259) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821735768159698950) (lf 1117004865827618892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798631) (lf 8781388846397831544844) (lf 7986798631) (lf 7986798631)) (lf 3359067)) (node (node (lf 61026049777679) (lf 9150593952646429409308) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 1130537656284774412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121131061) (lf 140749837598740) (lf 8121131061) (lf 8121131061)) (lf 878297595318222876))))))
set_option maxRecDepth 524288 in
private def p31008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x426c2c9420da1221d443c587ad1d2e15d48348592833301640b290150b0e082c1068198a0e30cec838411f81b2047a83ece5d1d2e15d474190910ea21e2c3d690b71d4a41f4756833f056a19c475485550b2542de85a8592a12334ac8598eab1d2e15d41a3837d208e117484850b58aaa155c75484471d1d42ce02c844c8e171cc43854fd59a56015c2258ea90cba3aac1488fd4823f0a6408f50b18a46179a857c3d507f906660cc90ad85020b82855c1a51ce142a60648d2aa13f160c84f50a780720f04151507d851a41f2852c5091fc93f060b282991f81428e316852b0b25418e0b2828f0b160652226c16520c50d761a2855706b9110622684409a5734ac73850a1868a0d7284fc69d0c9d066e03181650532066a695c1af1a55427609f8100a13715542278ea8a12b059484a478389c614923bcc4c30ef21f4c3c150998cba3aa4756909784ba0cfc15b5095851a3ea2849c0610721418e2c59062a123385c847c28d0239415e82b8eaaa11b019c7d9508b8e1614cc39887a2887f10fc270479b8b9614cc3da87d70f35422627484549fd713d47f550878aba180a842c03900e91b863ea86e08f6f1f343db5083839e156c1f285b0a10300d403a47298fce1ca4160507f8af610341bd507d824a385a83dc1651f51116e31f82a088af115c263845aa0f30dec83bc0bd0dc61d3283ac2d5042141ce0648db887e70d3401f83f2a0d3112422590691d1d41c612a82b6a0df11ec148811ca0db0a4415a45b18b2a16c2835c5430a8a008a1f9c3f506d90fb61f983ed09c141a62ae8ea8852f18bc2a84295852a0a5c17050678fae1e6c299474782ca0662366c6cd0e8d41963ea87c8a0c70a3c0cc4fd588f63f52830c6ef0df5417e0e182e0a0bb17a431650578cb611ec82b84bca0b70d7482cc7410e9541463a890510b25415e2918eaca0ab160c32c90538a8e176a828c78b0f59413e3a487a4891b0d142ae835c8917122c267848ca09b019c7e1504b885e1222824c5ef0ace1542823c57d08d60df2151c05700e90a8615082cd05454116025807700091b8e3e686e2a087002c00381188cd3001c08d438d8bde19a432a4389869e0e22137c061071909ae13782c504d5410627a83190d2e40fe7b4814a9f53019c7d4503d85d60bd450b41218996131419186a6823b0484009811ca07718e47f1503982c600f40bc4ff9861613dc7fc503781b2040281ac56b0301110622084e0a06717bc30950318bde159c309502f85160a1614282e0a05b0c8414d502b81b2046a78bcf130cc63c5a814c0fd04d1409e2cc85bc8caf1a0c35e46538ca6150432b419b8b16066a812c31d1f6d1cbe160873d0e5d408e3f587278fa61c9a810c4310be91f0e3d387d70f85407e0b381bd0045407600a855086f70d1c1bd501b868e014c1be47c58f761f1280cc22f05c1405e0b285870aa140562c38059032d1c5e3e68716a0271d243b14cad995a19746585011837608422f8c5510d0a17c427047db86120caa368c7db0da21e3c28a47d185d20cb2369c6d30fa1403e175868a86b70d141ad4377868e0dda3a4c7d50e914036178868aa0170d142ab83ab06b540261e783e89ff33fe428a500789d20d841fc50058d06142432586a6a0071a941478218a0030c44084814a9fff0c5405d814c9fb30c247ec4ffd85ea16bc3474ffb8a2e3fe61978ff78f261e5439c4ff5863e1aa27f9cfa30df93fc60b180370ad2096c0bf46c5800a1b143614fef8b3e0f627f6c6830c5e1a9c26785f49fd7145c7f4c6991fcf1f943c646eb8fa61baa7f2c3250d553f8e19186a49fc308dc1704fdf89d20ff27eec60f0cf93f6e117829c9fb30bac1974f199e26198478c4fd78032046a7eac0d9023d1aae34186aa9fa70d340b1804500453f4621784e08f8f06ec0ef47b38faa1eca366c6cd0f8d3f3e2b5804506d93f363c587469f4b036c1704087826e021a3bec7bb0ef91be67d286f887170d3c1c54fcb869e0e327e1c34f1f853f2627b850114ad3eee7dd86f89f8f16fc10b441188221b5e36b86fe9f8b1a0c0cd85870b161aaa7e1c58d07193f062c581989f7f05940cd40dd81ba04627dec0d902313eee3f3878c9f7303ec07a80229f6f06ec10b4fb589d2114a1c8c34f07213ece1a7858d07213ec60b2858d03353ebe27283f89f5b10bc22c4fab8e861b7e3e686de8ebb1f9c3ae47af8f9a1eba3a0c7d70e813ea62c681988eeb1f9c3ba47618dde1e3a36bc6d70ec13e9e7b7878e9f4b1f9c3ec4fa38da61de27d0c2fb1f153e7e39087d30de11a9634186a49f3b1d043eb87a69f3717fc178868c9f331c843e987de9f2f06ec1094f9586661f827c9c0890b4a3e2a7c8c7e50fb13e1e1778f869f1f0a9416a821a9f1b059c0b482e09f1706ec0f24f89858e084a7c3c5ff0d193e16183873a9f071e641964f818e6a1bbe3ee86ee9eff1e641954f7d85fe077a38fc7dd0e3d3dee1a8835309c13de607185f708a93dde1a7858500ca0e327bac22f1ee706ec17f82e08f333dbc39a473b845209ea36dc6db0e751b0636087990a651c463df87108e1f1f9c3874f71885e11527b7c7dd0fb53db63998f6b8fce1be27b4c7ed0e031e5438047e58fce1f927b3c08903c93d96162829c8deb0bfc0f046d98fca1f9c39943338db21bd2198c33305720cc27b1c2e902753d8627b830b0295) (ReplayFast.packedGroup 6 0xd746d48db700ea00e40198db51ac2014482c846b1b8211346d9435d8f4601643c9811120060834753804b00ea009401c8033006a4014203907d06ba15d41bd874d0e921d9c3d284230a1a12f432d86730b2615542ab8e9486bb42142ba837b0e961d041ae50859be20494748507d9aea319473f505d9cda31946b9500580963a346bc8df3068a1f4c03b80d10e7e1afc085891a9f8b03dc07047d380561f4a753c0590f2601d401c803320ad36f605e86e11b5f1d8c21047a38f461f9e6d781a51b611e8e0889003041a402c06587a3080e3fba3d1d09100963fbc83f87a31ae239542ba807706f61d343718767017a1084085821d07b63f541f18a45007239842dc836c8f470d1c025815d0aee3aac3a5874f0ea60424082810b0efe1c2c0c581f3016635cc3629059005239b46f6844f1cf21e8c33184491ce51e8e5b88e7d0cda417473d47959ce604946f641118222083475387e70e13016c8424111822201643c9820d210a3f12363c2c305490dfe83e80bc8223402c3d19003041a3f14802804b213605742bb80cb213236f47f7807703e60d1c20380bd0dc61d34384837f03160444363802908921e5284dc39f1cb542661cf8d788f47083480587a2a12338340d28e0ea0ff395c0d28e6aa0fb1b8c3635059805615d43e9905906f941ce274906988a6416e26b83f898cb00ac3e9857518c9415e6b38e151c2641262ba8407009e00ac63287d2a08f101c2318b66a08b118c2328ea0a06b1d9c3a1456786da159c22a50219ace118c6be50158812101c74e500b80b60e2a804c3d5010d318e6308c6309c140161cf8e149f1f0c847c74ff59fea1d32293c35b0a4e0dea801c2a300163ffe02b811a9feb1d9c2104fef9cb606947374fd59ae20f8472c4fcf9cfe0f846ba4fc5873e0eac7464fc18e660cb27d8c3db08413ea62ba837a9ecb16141c74ea7873e36da6dec39f1cdd1f9e1d58db48fbb15d41bd901308451f5e7b283408fab148c73e47d387c2402a3e7c6810bde19fa3e6c56306d91f0e01486c48f7f1f0c30147a18f4239ca04ac09500451eee20384051b791e8e1d9839f1d311e862308e7a8f3f161c0cb479d84e204723cac39f1be51e4e2c6838e8f170c8c801478982ca3f1208fc063023d1e1e1a690488f0b0d1c8234781883240220b8c15b02e10d5e1a2835686b30d141ac435f868a0d7a0c5c15d03150df61a3837c86f30d1c1bc437f868e0dfa39ec3af1d4d1c0e39e87028def1cf437b47698f2a1da2398c7950f2508b6398822c8d9f1cc436747198f161c621e8c78b07a11b2e3c586ca8ea31e2c3a840318f7e00c23adc7bf0eb51c863e987208eaf1f743ab46d58fba1b523acc7dd0eb11dae3f3876a8e471f9c391470d8f761c32364c7bb0d911dfe3dd87ce83731f340dc47678f9a1d9a395c7d70e551c6e3ea871a8d7f1f5435f45338f4614ca3b9c7a10a651dc63cf85328edf1e7429944c38f12130a3b6c78509851dae3bf84c28ed31e1c26147578f02130a216c77308591cb63b6842c8e571dac216471b8ed210b238cc77108591c363b7842c87a31d5c1e842c18e5a0b0236ac72b058108b638d822c8d931c6411641b98e1a06e2018c6d50061001636480048d8f1b1c00246bf8d7e0012365c6cb00091b3e36780049d571604029840706f53a962c283889d2f013c83f426f869e09ba747c16320693a0e0b290149cbb1a148104e1786a23fba6fac5011ffd36e63418ff481c304d407045f58d0a17d20e2c16703891a8e34186a28d4f1a0c35346a98d061aa20cbc165032d06560b2819487b30d441ec4145826605120c0c163030105fe0b1817e82f7058c0bd417d82c605f20c9c16503250e3e1a7838e847705a411d417982c605e26bdc2f70d190db61a6836c9a57018c7e047c986464012361c0671f61120e1a68fce871b0b54167829c841b120c74b820d009e0e32298c0230a86065a297c42f0909120e2978e5d212a3a0a1c6d0a91b710946241858905220e320f4c25105c1078e0f182c703d114be6958e5d00b214bc75286c30a620832361cd2b0a5e3a9472e80591c2e014474b85318b1a0efc7e5452f9a56385c297804b20e514be6958e5d00b2385c10681251bea42041c983bd1d1e155c1a2820d02ca34ac7418fa904e214bc7528e1721663aac23286610ae6032c6bd80c9005636e403b81050b261e9c3d287d70faa1b0c3e480050a6218b2756c05b1f953aa603b80bc9d4f00bc1ae452f9a5608342978e5c9ce3016c633c5851f9514be1df805b1f85083674b820d0a5e319c1c983a307323a9474784471d52197482b4c67841a34ac7418c671d4a198475590b31cbb42ac72e4c679ce2319c755907d0a5e08347418fd51bea197475484471d1e00bc85a8e97068e416c8484c679d0634ac859907c8a5f08342c8852f1ce1319682c837a8a5f385c8348df5024a3a9474180d1041a196c74b8575068e34ac6338c65034a397484890b30e961d4475587d70f16197436187bd1d5a3aa419f8447056e3a3c12b802f03323a9c06480cb1b7235ec822840d03ee14bc2e550699ce241a483ec1a51cb941a61068e830cb634ac85990991d550fce2b183f2841b39c40d2820c9eeb0c847ba420d9d2e34ac72e8059041a0e4c1cc90851d1d083672e907d1bea3a0c84887510f161eb41068d2b00b242041e18e970aea)) (q (ReplayFast.packedGroup 6 0x1f4c3a18767034a108476a8405080e0a347af81111bd11b8e77f82a3006e06ac759459d8ad205fa222c22f06420a7a1aecf1f0dc63d742ce8eb30f420d7476a8259212a11123d0c35d1daa3c7c371805b0b3a3acc01b817f0a6a0e443d083bd0ad2425421784510f6f131424447ab8a6a3f2a3d0c6e300b61674759879d806e01d23cac2ff1f151d3602c80748dc71b8c7a5859d1d663d7406480cb1bd23d5c6d2804f073a101c2ba837b18ca1d3479c87671f62120a3a9c25303311b8e7a583c30726167475980371dfe345c68a856b02fe05f47ab82ff019237a420380cb1b4a069403b8f1f1daa1b940cc8f5e8dc3101c3ee459d83563bfa296c463073a0df2295c03703c511162228e508a531d1c0cb817f1eea05f2225c56b02fd11160928e0a887f0b3c0f244018ad605f21fdc03702f10d760d28efe83af0fec2648400838716ec2f04111841e161c7df40cf841e1e7a05ec445087d000600080cf02220e4c10687951b6e02f46d48051038636ec231835d216637042be87850e9a1d3c3a487670efa1e9422587bb0846128c6e181d71721112e6048c07033204946d382550672050415b865b2152129a1aec0011b65070e1068111019e00043ca8db7017a36a40288393078236d46d990b31b8211ac82c835c817b00040678d2b1b821e546db820d022202f46dd84610afa01641c9866103861eec1bb8b910e9217943d28db303af164c33885551b7d02f602c8393078236d405e87bb0387161c3a3828d1b6502f60658d6107c23fba000c20d0386101c0278111072615d41bd874d0dc61d2c3a086e1019e032c1b7908f03ae0f0482b905d089614a474181eb1ae202f400090a08a53101c027857506f61d2c3a085291aee35fc85080010dc914a6203804f0aea0dec3a5874100ee1f4c3728e928897032c29685550aae3a542258df083af0834203804f072615d41bd874d0dc6032c85981d70a52167403b86e5017a14ac0f58e828b3b35f43308d808a573ad43308eb08a53013c2ba837b0e921e943a7877f0e9a1edc37190b300b2164c294852b0f3a16742c38e830e8e07ac13880bd00ee3604810862c8b3b013c1bd874f0efe3ad47588e1b08c2042431641d7809e15d41bd87490f4a1d3c3bf874d0dc6016473987530f4239ec6b9859300ee14ac05e862d03d609c40c9407f83ae167403f46e1841a04441c981c30dc20f043d547c386360d023dfc5150ec71d5c3c7452788421d943b187410e92149a3d5c04f080e15d41bd874d0ece10840658fce8dcb013c74b81f720ed1b860e18111009e083420380cf00b20e4c2ba837b0e9a1b8c74286e10b0e032c0cb81eb017a01dc6ba46e1841a101c0278111072615d41bd874d0ece108c251804f0aea0dec3a487a50e9a1edc2c985291cd61e7474445a1845e09920e1c0cf00b204441c9820d038612441df8e8d019635e43e983e10e861d9c7378e9108423a6c3e185dd1d45070e067805902220e4c1068dbd21661e5474c83c31d4215cc33081c30f86161c3a38271051a385482281251be6113c74f85550bd2164c316877f0f55070e06780cb1af201dc8598ea10cc215cc737820d02220e4c3708e9d03ee1684210842307b60f8c74d8ea30ac60cfc37281c3055e0ad411e860f1d3e15542f487bf0b25070e1438217038606ec2de46e5892e2aa2370d0b31d4219842b980590b0e3a0c3a381eb04e20a3470a804b208a02f437286e10efe1e948514e0d846e39726dec7951d0135c67098d7700963aa23f3c1c30aa11f0e7d990148f67119431647a9a0a20dea3cec1f70b951e5606780591f6516862b887630ece1ecc3d485cb0a52164a12bc25706760ada0e2c5a100ff01fc0e247538cc239ac8598e7a8e7b1cf47ce8592819f033c3f3435d81963582067c111072608341ae8407009e033c3a98e5f078215d41bd874d0ece032c7ea84208ea704441c9835d041a101c02780cf1caa1e54706846306f21d343b38423094639543a98077019635c23cac393019635c403b87530cb6395c3308e671cd20cfc8364753809e101c2ba837b0e9a1d2437187a5017a42640fb8e611cc6177473440cf82220e4c1ae820d1d561d4c3858581009e033c0f9818b0f3a042484840cf82220e4c1ae820d009e101c0678e730782032c82e40cf82220e4c1ae820d06de033c848849107861f0c3318e79089e1e523e1c3931d56013c2c084071cfa0e4c3a487a5213239d43a686e3019635cc03b80bd03fe177473b40cf9d561d2c0ae804f068e015c0658d7300ee40ac08d8ded019e1f0a1aec111072608346de8e5b00b60ef41ae80cb1cb23f546b88fef88423eae81a87d286af1d041ab4e918ab601dc01581cf01263eac1ad4dbd841a04447488fee809b07cc0268dbc9d230e4c1df83bd01963a440d28e729d2306947484dbd80ee0f846de4e919cda35cc2bb87d307c21d0c3b390b51d22108285ac7d30e821e9c2ab8592a15314340ab479d8f3a062a6f8c741009e0d1c6f88d7701a201dc85486c49d23016c85a4e8d9d220efc7464e919d320ef474850b588120e4433085890b0a3ad2855c32305c142a63e980291be1426e2a99050a133154c2c9508580ae40aa83ec5850721097612e8450a00b1dac3764ea789c6114a746c3c11d191e8e2f78667213d0d7620483910b0a398a088c20d200604443d180590f26) (ReplayFast.packedGroup 6 0x4dc83540478a7e16f2012c84f1782009464a8047008a010c5f38ca518aa074461882c905b6079426f84cd05ae0ff464e83e3088e32ac1368243143505ee0918c3e808f00e45da804302f630c2012cbc117ce329442782c905b6079426f84cd06aa156c1f283ff008e074462a803700822ed4618802502f704a4650402580820d5426684db004a05ec2b48458804b00dc5da83b1008230c401b8bb5068a0094099835b0e7e0d7c48a89db00da022c878435f808230c401b8bb5026a04cc0918c3f1922410c08d82a7095e055a023c4cd09be0d541ff8bc117ce32941f2884f05920b6c0f28047008232441af8c3104b643bc50d435f86aa43b2023c4cd09be0d541ff8bc117ce32941f2855b109e0b2416d81e518aa0d7c5da804719220f94037819f148231d47f78c3f0216049c52684ab19410d7e62a8133131e009401a8c3101da05c41af870697832f0442781af179a00dc0d58c6a9783213c6158bc109b6133461bc039006a114a5e0cc2b109e17840d78bc121e530be03b809297832f240e782c905b6079426f84cd07fa2f141f180cd178230bc1aa83ca985f0d9c5de4bc1948231941ce8bc098570b2416d81e5109e17840d790f3004a137c2668c2b07fa2f140668c2f039e0f8c09981370ab630dc1c9835b0e861c5c06181eb044a0c9c25a8156986f29046328395178130ae8798c2b185f06ac8744c2b899a137c01c83ff006a00dc0e783e521ea30ac61c8073148206741ca8c2f186e161c86c8196a1eb01cc5208039006a43b4099898f01da286c307859114a143ce5d1803717bf06ac5ef50f181ca1afa877c13301da263a619c0ed186543b626684db08b13a461f28e909f9b01ac06647b18f623f341ad50eb8192085a874d0e9008a00e45d650e9977a00dc62e50e5851a410a86fc4f721790d7e7e6835e909f0b2416d81e509be133486f8ca517ce43941fe8c5503a2213c1f18c9ca1cb0b2416d81e521c304d409b90e4a1bf438416482db03ca04d409b90df039a073c5ef90e582fa058c29d8022a1bf0b2416d81e521c2437c26684df07fe439442750e786160cb2427c135026e213c4288022a1cb43941f183df17dd43965fa83e51999437e16482db03ca437c09a81371fa6438a628cc51033a06a45d84c5198a2068c5d650e38356069462850e185920b6c0f290df026a04dc64490e10046058c87150e185920b6c0f290df19124384871c19d18d5438629d817ca1bf137c09a84cd026e0594011834d0a760ffc86f8bf721c205f463550e1869a33540e5885107c233fa86fc4cd09be0d341ff90df099a137c1a683ff039a21448708bef07be2fd2870c34d21c1437e29d834d21be073c42890e187ca0f8c66650df82fa2f7a86ec10b0291436e048813ca1b3174c7e550d78b6616dc2a850d586a60d3c24350d39f061a3a39bc7270e6d43460b381650421433e27a8756a19b10bc24750cb8382085a864c34d06a20fda863c4f51b6a3f9c28a50c589e213d45ab4db5862636d2861c7610a2d43061c083c2815702ac0a250bf89ae134424450bd829a42ee7dd8514a17314d429f90b78b7a178210cc6370a121a9a10ac219059e085272cce591ff9429e35990778baa41da851c38d0425424636d84c2a0ef0c94354505d8b16065282bc43701c141462638488a08b0c642818698a04314246dc50158aca05f2731c0e31cc507260e482449fdf0a340318fbc829f3da40a74fc781623f1a102c71304093f562b2817a9f9f18e43534fbf8daa1c9413c47138e021c4a100c18504013e667cc82469f6708a41234db589ea36d27d8c5af0d213e7615f81c9048d3dfe3568f5f8baa40ea7aec18d20593d5e36587729e9716e42da85509d2713ec7494f39861a1a5a750c5ff1d413bfe04f8efe9e3f06ec19282169dff025c0114ed589a20ff275acf7f0d193ace30a810305413ac62818db69d570cac3cc868e9d53135c1fe4ea18452382e1788e0b0d193a7e39386fc9d3b161c0ca4e998baa0c94109805f042d3a5e21980e09d2b063406082109d27186c34b4e8d8a0202ec0a74e8983be3a162b2817e9ceb0bdc2d2868e9ccf10bc2434e638bee09a272dc05f004539663f087310a2139462dd80a703c91b5e36b84129c373da40a64e178b4a079270ac5c90d31384e076813a9c173e641244df39ede3e6a6f8c26d05aa07826f4c0890271370627f8db69b7f120c228443d887a13826dec37108e536ee31586969b6f0c4c6dac61d0d2d36a611487288dd31ba40954da78b123ab26d2c56902f536061ec84e08dd31bbc3744d7f808205e26bbc1030c2a0a7a6b8c17b02f214d400381969ac301941c54d5f806e05f268bc0db0475345602e811a98cb018463340cf80be033a604c03d02f91eee01e80cc8f4315ac02285288dc7018c146874684c701042b4826302fd11b63bb846c8dbb020470b452784b205fa1aec22f053d04462c68196809b01346af81af1dfd01360658f571dfe0d740268039078201d402c81a51da9013677f8da50222394479c834500560f8429380c91bd201dc02586dd00b601647a58ed5072a101c02646dd822239446d28eff210201d4705803701a23acc0ad81cb0d7e1b74049452786ba3bfc1c983bf1e9601440d285271daa101420380591ebe033c6f441119b4a3c7c1ae8eff00ae429c79c86e307260efc7a58f5707c2))) (q (q (ReplayFast.packedGroup 6 0x5c80e484f818e05ea38bc163007a008a012c02500d301a40d78069109e1c5c4ed817b00c62f0238bc1af035a3152034c0690e2e2ed44ed8bac978330fc0d68c550aca276c0bd80071782048c6184bf5835e32424edc03d13b52fbe6288c7518aa067c5da46cd8d9a421a4edc56503b605f2034c06913b632440d28c7893b701645e6406980d2001c019817a86bf04d409b835e80d301a44ed8bcd819605ea4edc05921c6276a034c56502fe05f40ed806902f601c42dd87cc922b32740d28c8480d309647f890ec804b33fc034802501962fda034c0691799137e099891480d301a40d68c6a80d300945fb84df1912329403480c5180d01a60128bf7026e00f409a8069194a058c011834f19da137c64482db05a2307c1088ca080d301a46278c0b194901a65fd8ced17ea137c644810317de307c0348ca49817137c6448057180f068c5e6406985b60b44058840703e601a41088071152d2fee02d8bcd09be301c6444bf597ea2fec02d839f19d92fee0128bf7007a058c09a81371fa6307401144df826a04dc5fd8c0b179a016426f8fd3183b0d3c66a839519d9302e5fd8135026e0e841d68ced19aa019c7e94bfb97f6016465281af17992fee0128bf7007a058c09a813700460d3c6768bef183e101c48c8137026a058c0128bf7007a008c1a78fd301960f1a5f7c025018e2fda012c089004a307c5fd8bef179a301e0d18ca497f7322402f817a97eb0edc5e64bef804a307c0448bee89bf04d409b8c98804b02245fa8bcd09be101c676805b0049137e5fd8c890162137c266808907fa0b6c164813305a20794652821103e62694550809114192fee5fa8bcd011201640124bf5816202247e64bf18a0605325f7c05500492fae81a835a97cf01048704be3896a14925efc2f70d1d2f666fa8bb19eda0cb2088c06702212e9e39a83288dc30e7c3704a418f92176a427c1a7035e31d23eec5031d623da4800471782f61c5c5d3805f176206945da47178162033226dc63709090d7e29d853d004505ee0bd835f185600920bdc84f17c6059460c8bd902f60e7c1d58cc882f72f645f1835f0b0e065c0f587dd0b7e213c0b28c19030605ec6648be70aea013c03b840720f105ee09b813517c6059452080230a762f640bd835f0b0e065c0f58747019e1f744278025059204cc26a82d109b60f843e987430bba06ac38b8767084a14340ab83270682089422686e3054e071c2478181000129065ec817b17c6213c0b28c1906be033c3ee803714820f843e987430ece10840d58c07080e31825eccbe3109e05941af8587026a04dc1a78c590045290601b8bfa8fbb05ec5f1835f019e2f642c38747109e059460c8bef004a04d4099813707562f7c2b2803702fe008c1a78bf1080e013c3ee850d02ae0a9c5f5435f909e2f8c0b2817b026a04dc1af8a41069e008c01b8bd783560832520c35f1a06213c5f18165183233345fa817b19ca0e643728c1c86bf213c5f182db05a2290401b835f190129060bd884f17c62f5c26f84cd02ca30641fc802505b60b240ef8c0b1482163462cc0731f95290626f84cd07f229045258bfb07c22f7a5fdc1ab18b929065fd8c5907c201cc1d58a4098b333242028cd8981704d409b80230a7615242de4bd7838e302c5eb8c7c981700dc8704bd782ca306460583ab02ca135426d8bd718c616345ef81cb18b2425422683911f960efc2444bd79832302c5ef81cb07c231bc7d58bd6990343ac0cb4c7d97ea072c1064c0b98162fba631c4df09aa133426d8bf10396318a60cc135026e0d3401c80229817072c62e4be397c6438c0bd4be3992a213c0bd84df05b604d416884cd026e058c7e9803707f2008c60c8c8104222f8c0d28c0b18fa32ae1cf904897c72f8c5ec8ca1880e07cc43f4c818192213a60cc34f109e05ec5f88cc907c203241a78c8105b60b441088c1903e621f264cc163006e008a64acc85034a05ea61ccff108b130760648c1c985717746854c15819208425fdcbf1080a2fea5f3ccd9182a033c63e4bd7880a10825dec2a904d1213e4278135026e2f5c7e98bbd07620edc6664bbd978a0eac5de4bd782f606bc5d6484f82f606bc4274ba38a8e16f2427cbd717ce2ef45d18133178a17943e983e10e861d9c5dc84250a1a213a372c077081a1b925ebcbd700492f9e0bd8135026e3f4c5d6c1ab17592f5e2ee8bd68e0f010c81b425d8b32405a0bdcc9102f604d412e811b02320a341488c751856136c24884d5090a0d3c09a81370046058c61c425d82f604d409b8c3f0e0e09741a68c950046059463a425d89222f9c09a8133099a136c12e8100992b04d409b8fd31873068462a47078e0e05ea615c1a1034e315401b8bb48e0f30fc383803517cf04946184707987e049c5da417b97ce1c1c6158c990aea05ec5da8039006e325462a83990342324463a8c9d21661f4c8728caf0e7e30fc3a4805108d60df20bdc1ad034e31546488c75008230c4872817a98571c1c61c8bb5035a30ac62a8041186130e63838ca1006e0efc62a81a11f8631d2615c1a7192231d484a817a981f05cc0ef4bc1835a32442938c548e0f04d409b87070046058c0b289db98aa068463a49158a46213e19f81568e0f32745f384df099a0d341a78c9507f232641d583e1122e0f1c3e987430ece0f841d580c90842101c607435f826a) (ReplayFast.packedGroup 6 0xec132517fa2fe1cca7f7c5d71fdd4726134804104cd471e7b49144a38b140c18c814a97e30c645f843ff89d20ffc26b8458a38700e40eb51c1a34600dc13251bf865a3db48a2500987020f2204dc1c1013640228dec4071de146ee2df80b1042946e62a3853f0ca946de255842f236b0d847da4177a33a1f6207cc0f902ee09aa8d9c58b0ca946c68998698a35f059c0b28212a35b06347ae805d042946ae76f8e6b03a2361a8d4c301203a302607e8c08a34f3a7c13c4e1ba08a0c642818e1aa34b06b469d51a384ca46340be462b8c561a6a303c22f0c1a181c6dd505f8d0e417a816c2092059468621784ab233f13a41b08450a33b1f948b683111ed61f945f8827501621ca40d88216a337169488c42758626140c6428275029543b634290eca333085c10891978b0e1d1a7e8c4e91fa102ae2768301015546560e88e6a865f0b9c19751938dfa4646375812c927b24f44a08022a313183c2759188981346346048264a31f1f643474d778a060c647b587e51aed3f3e1918fcea31b09942b48268a3171854247518981fa45f288cd1190df5461e38082c082571bf4375812aa30b16fc8c1c7ed0d3546063f68701187d45fe3f28c84a2fb12b47b8517b8c720a7a8bcc7991af545de27483f6a2eb0c7c35a8340a2c31bdc8b0517389b2132c22951719f020cb2698cd31034e06b472a516f80aa01641084d319a4e0684698514f85fe05cc8a7516d8b7e4112878d0f10df945ae17b813aa07f10d431886070d992fd618c8503207e41125dccbf5177145a61cc8d54a2930c648a45167845e0a6a8a9c08922a545966fc81231c61458e7b59144a25b0bdc89651618fc61a428afc057023144fe16a81dea047408c89f515d8b16017c0cb515b89fa0c6463e8113207d456618b8e928dd30bdc374813aa2af093c17051558e461bb28a9c3331975454611786390539453e01981dea29306ec1088f97016216fc8a48bf0a29b3a7482e86a4a29701643a351499ed241128a3c10904f54076275901ca28b140c800514387c61a3a0c9d05d0d86064c031848aa27308bc8938f750d0a44e28a0c307065944fe087862b04f937a60718de8a27b0bac346513b8c961aaa89cc22f1eea0c843438dbaa26f160c32c45d98bb23f9289ac5bb03c5385627f8e14a2673ec43f74d77990a35dc0a5513182d243d2897c1bb064a17541f890ef0b163e5a7e3d0451f8e2fc2896c68f1f2a32ea895c5a50f293b562628ed4a2531a1c0df82e0a24f0bfc0ba860d04cd44962df85e0a2471ab481d51218df21a4288fc1b103c144760448fdea237089c39451199ede1a3a88bc13504623dca88ac2f7222a04ea055c0f9015544567ca8d7aa22717dc346448d8bd21974246511199021bea887c063032d43e607980f9004543ce191822f0d5a43e481d863921e61f242e685d1053a0a7c5d690170042046a886c5012001442e274906aa2130c2c5d88c3ea20f0d840eb50298bee0c04814510585fe0b5412781dea207043c096510185aa0b1c16d87e6a1ff042c59446cd846617d2246c6cd091943f61338269008205f287dc85b10be154287cc2330c0e3fb287bc50112b1429631b90a4a1eb08c401150f38c1a19e272dc4e906c2396c22842059bea0c5410250f18dd604ba7e9c6491fa543be10990ef042d1f9e7c687e705c143be02f8746a1db08cc17050eb869a0d3c1e1456d86ca18442b650e98a7214d432a50e585c23e340df8550a1c705d40f150e19762400286ecf6d0651436e2b1908787960f0c02d8390a0f301640c9506b86c20fda82cc17303c5093612682e0a093180c3e28770a03b03f40a24fef8bb215427ecc24d03cd3f4e32185509f9b12e47094fc3860e3e0a7d8c6db06593eae6bd80e30bee115a7cec5d50bc13e26185814c9d1f0c0c05681e49cc7044c27e814a9cb7135c1fb4e1386c2115a6ddc5511a06063c14e4d038c6618f42a84cff8b9e174c2a84c9589d63252618c31d186133b617590d299d30bb47ce4ce5873e41625dec60f177933662b8909899ab13f486e4cd185de384a296c0510a59095e33882568e330d2c38c472d86961cb238dc34b0e351c361a5870c8e570d2c395442d869610b2116c16104591b260b086c88373057c0dc43d186920f42664c2f321b532162818c8498fb0c4c63e4cbb85ee04f2246c02f091932be17a8fb08f0b01443c24401808a10023c9c0670f2532960228e8e99430c647b587e50a0632140a586150206122264ec2ef094614543b08e129933120c1f981de992b276c2b2817f192303ec0a24bbd845e03f45de4c898a061f643f18f6b0fca1b6c0a6904503ee3f62642c3190d2d320617b86ef1ede04ec7318d7a98fb13ec6dd4c7987ee075c09cc4d701121164071813898eb18cc31e90d698df141c19186a698d713942924c6389ea1452630c60f08a9317635a8db898b30bfc09980a31eea132c0a24c5182123d82627c4f10a2930fe27e810b029530c67c483409857145460fcfe70d2d01f6109821700fa396a60ec5bb03c9302e2d285e287e30c942ea86a4852f18d414b43eb87d60fc4270427f8ac2097213ec27f057a09f2603c0590b161e825fdc4a5094612745b74717826a04dc38b4bf786c20f2a5e0c05d01852ed65da8ce919ca0ea46644bb5976a33441ce8ccc976b0e5c1ca8cfa89bf32ec26f8d0a975b)) (q (ReplayFast.packedGroup 6 0xc2c27b8ffaa3270c7c900455f8212464c8004171856e0a7a016c02d0abe05c2979c0572101420e8418f431e560ea47a45083a1063cdc1ca8f54a1070dbc1ce92f08ef302940eb44758ef211d280dc58120351ec61f2802b0f62420a978cf35072e3d0a977c1cd1dc94bb6976863f0c722dca976cb0f0c6e2c52899d1331e714bae2718450a5d305b473544c989ae132422852e78a0a399a972c4e308a24b8e2678524a5c3352476f81a91d0d307e27a8c1ea5bf13a422852dd80b2065a96dc1090622094a7b8c4e309523dc27ecc2ff05aa3f6296cc5111f4e35ea8f4c78f0dde3dbc65d8bdf011247a296bd16b20c2052a96accd120c230fa969c4f505d60c349678516a5a30bac63192cf9f621e5a966c4a30a314b2e19286a4a5933fdc90552c789720f0a962c2e506594b0e05d86d6892b13c424a8514a5830bbc09d52bf862e30aa90cc7cb0c5945461549150a1e70aa487946e1809e1b8270ac4f524312ef618b8e1488730c045de4239847210e28d7c2db004a169416481e480fb46bc03e52ab862629ea8b8c2e922e132261848c889fd313d47f485149df711e49554ed3861a0c241838a869aa30eac6a84dcb8946125c52f4dc59da637146f381f51b953b4e7698efb1d7d4af617a868ca57740740ab52b985e604f295bc2c3053d14c60b28530a2e345c409e52b5888e09a2959cf951ff94ac61858c3ea55f1bbc65d808905fe079416a8c809ecf320465d82d51ecd1f4618587d0a55b1e3c28b52ab80ca0e3a954d26f0a2d4a9e2c68550807f00fc1b652a586323faa951c4a309422de2695cd2b09094a8626b84c908a94a7e179813a983f307c28b529d89ea3ce294dc2cd0586099a946c16325194a6625c83c8a52f34c41268bb7252b069c63b5291861a3faa93ed291192543be16a822f21dd4076180901c846310cc1184233846649f2949c3b11e594a460d78bbaa4d732043c74d339a6649aa947c2e902794a360b381e0a51715942de52898206122a943c31921bd36760e681cb1b393db67b6832e985713d46154d33835e06946994ba38a722e8a942c301226209a4133816321f14a0e18a8252a37346e487485bca177398c47c4fc58142008a118c2311f89357e2b28d5e808f14d4023414989ee42ec0a4528180720db293fc61104cd49f63048e5c8887128c24b84a116e110f6221843ca1cb0bfc872527b85861aaa93ccb47147a33244eb52778dde332293ac315151549ce79e83a71ab537c617f8df0a4e30bac196526f9f76052a129c4f72176052a126c253049942ae341822f215549b672b81a1035a34ca72bcd29034e395a935cebb034e34ea934c05d00be459a87acf8d21ea0b82933c7310a2d499627b85169da707dc0f98ed29df707fc77d4eb585d63ad2931cf6f1ff936366c681d11ce5498627b830b24bf145c7dd814ca4bb2ec40a650bd89ee0c2c85e525b8b5e33b292cc49709462d5232ac54d0a8619527e3c7e51ed606ec1908fc6a49b0c5492651cf8c0a473a92bc315187d080e10e81b30405495603184869f233e447c3524f845203b48ec924f033e48fa8ecc22905de03b48a291d90489493e18c8109249d488e17b86ef1ede32ec34780892445494e24e92518216464c61f524fa34e4512926cf6b0e461ca40a381f904f1492e2178ca0a4933e4434752298bee48a287fc10921fd491e1889146a48b15a430941818aca0602921c4eb08a51cde1838736a48305a400f801502360a928fec7990fb5324608491fc815313ac18180a91921037603180dc8c570c4c31551ef864247ba6d2cda51faa40e46528d7f07fd48fe1898503021204ae095814aa47b18fc08d520f8636483a91dc1ff1d8548e62fb8491246948de175868ea46b185433b52318c6248c2919c6310c763d2a918c63b21ad07b60f682788be316242f851478dfa1c9c8a3522f86220c64598522d83660bb436a4e8f8b763a3a8a3c229228d48ae035812ea0a71504829522981c609228c0c31923023a4a913c50b09c13e3e0588f8ea44b05fc0f1408381060f62906c6372419488e2d281e29b530c3c6d452218362077a90fc0e308b13e7e7cf8cd0a3b70bbc07691db19a147b618e82fb23d946fe18c91bea43b08dc14e51b1861a46c221cc4390be9486e7b587e51f8d486627d84ff171d485e25c8bf6a42b0b94905462b89f618aa909c5a50bee1a428ffc13b1af6038c8ff5211a2e23342907c2ab068147ee15f822723f54836256904aa4170c3419652098e661f947495207821604b2902c4fd17393e3e08186150b7e3e3a89dc3232275480e162829ea4031ac435351ff8bee45f23ebc31b0d6218e43eb51fd86221c8c7b58279028e060c0588210a323464437851fb853a060c1014f859f0a33428fcc1df23e315948f851f7831a08428fac293042147ce11b86051cb947c601b817ea3df3dac3f28d7705aa3f1a8f6c1bb1f261fa437d8fc6a3d716942f346e981da1ba28f4c5a503ad3e1637b87e31f0d1cde39b8f84a3cf182c3028fee8e6f1cdc19451e58e6a45027c9c2f70dde3dbc7c94fc786323f1a731c3111cc5478e3ec8f9a9f2732ec7c9868e9e4317fc79051e18fca185479c51df8dde04ea8eec0450895476e37887210489476639086fca3af05b474551d5863a0d028e9cd7b23a31f841998cd0a39f182c2a851cd85ee458465d51cb807a) (ReplayFast.packedGroup 6 0x15de2038405184512362d2848d00064bd42bb85850bc115de001840105ba0b2c0f2806b0792029c24145718a4e42222b7c52708a9154e03582dd05be0b4c93e81af252d12362d290b1000616948ee82cb05b2111c22482691756179a001c48d0aa6019c2c6800300d641341c884ab0795155625192008aa717c4001448d891a000c1abc1af1935000e2468357178612340c58ccb000633bc64d855301962fca2a9c5570f623a442a98cf1019e306a001c48d1996155c00187ab0316276c2b78bf31936071c01583e10fa61d0c3a086df0f4e30bc60d8553019e33c42b88593197215548598cf28aa70694641435782c60d5c2a98bcf0aca09ba2b4c1a51765154e53f805b006e154a1abc3570b4a0d3c3438685099613640b185e10b0a15442b4845100b6132c26c83bf210211622a9c3bf00e90d5e32b834f0006062c343868502c62f445df85530b0a0f7c2a8856917a61c2c2bb909906ae1e9a2bbc5770ae62ecc5ea8067089a49f2385c65d0cc62f545e5930b1775195e2d291248be306bc94a455584c617c2001c48d02c6339c0018d010aca4a9c64f81a5190d000e65e848d19ce195c6838555199e155c0c5870b190e41ec033909504e20a3c6258d090bd215cc0018d05193e164c3d290650c5a11742328f6519fa0efc0d78bc6800715cc2f48557068a165466c87a70e82000c833470b834a327a32bc26319b917c692291728adf1a1c94545558cba198c6848cbd261633f2246c5550ade17c468386570316276c2b28c9f035e06945e38cbd190e00dc85985270e1634242468c3a8caf17842b785550be2341c2ab85750316327c0d781a5178e32f464390b30b0e3424371865d1896164c82787848be3327c0d78bc71fe232f22b7c56f0aaa17c41f0865713b6177460146578ade15542f883e1174a15d41ef818b194e30743d681a5080e330464587a921663fc4026865d1a2517c62b7818b0be22ea44ed8657174a2f6a5d4c56f0be2062c5d286570f5b15d40c58c210f5a30442c381af1752304c8598ff10dc6309c6128c050cba426c3c24ba5819e2e945ee8c77035e03145d94bdd834e06940628bb6974b2fa40d28be48caf101c7fa8d188be315bc2aa85f10cae179c655818b0d0a329c608855b19a62e94067873f0cb631dc3a481a720362edc649845d1fe2427c65646578be2155465580890ade062c2f38ba50cb606bc3e981a50e861d9c21084250a1a195c5ee80cf0b0e4c34609914b006e0a9c3854bdd867e31ea2f8c56f0bba17c25d2c575216917c63d585650ade17c464781a519691eb660881a5181917c634280cf04ba24d42038c288adf15540c585f10ea234444ed8bfd195206bc5e885750aae1f4c0d28741198632343d38ff1216615bc2c947518b4a17822f8c7ab0aaa0dbc202818b0d0e1a1426584d902c617844ed85650b7a17c47a58919126a0f1c1f08bed0a4e30e22f8c55513b615940c585f107c22fa40d781a517da2e945f285271fe200dc2c58c3d17fe05fc600848d847a12322f8c5550aae062c3a8835b0e8217c23a8c56513b600bc0158bdd0a4e2fb22f8c40503161d942104555999e062c2ba8c47182e34643a887ad192e062c0d781a5196e2efc63f8ff100b211342aa8cdf0be2164a623ccdb0aea062c64b81af034a32dc5df8c7f00aa3fc4226855519be17c42c987a50e920ddc3c2845d211e311a66dcccf080a101c66d8c17019e31fc0d28c969a33013c2038fa899bb45cc9228cbc99af032c0f24cd380564c0261ec3df07c230f44ed8bdc983b2f3c0d78ca6975719d498347a99842335c02785570f51149e02085268007000c8504a7f94fe1364265845094ff098c8b947ab8f56276c26e84cb07ed1eae26e84cb0f5610041fc47ab85ba0b2c60e418b83164bf41c9840109060b741658e5084ef09dc3d58ceb072a33f23d5c3a9072e339a13bcccb199e0e74669418b8726062c98782768e170b74165817902fe15940f2418b83160e4c0d781a70e16413463f470b82c615ac9538c768be3196c32e8cb7261233722b7cd1b0cba346213bc16303162efc2b5826fa54e086e5d981a5176d062e1a7868705ba137434282df09a60b4c265868305b2058c1a28557076209bc95385f10aa215bc2c2870b00920194030805b070e2eac152821b17522ecc5ea8bd104ee07fc0ae8a8114fe2a1c0c585c10c46422a385c3b107260eac3ce8bc684df0ebc1d883930ad2159429a8557068a0b4c16c826f0f560124032806700b62eac5d98bcb179e2f4c5d48577260a2f442ca81ff0e162f54985829b25fd1c2e0ae85e904ee14cc385818aa61f016c3ce52ff8d0a1a0c2c492fea54f1a1c342834f254d4c362c386870d06101c2ed820f17514ad622492b4a6171a14341866f26154c263429308a617162423b864e99e733cc32e8cf4a48b1a1412d867324894c2612d9244a60f0cfc32b53058d0e0b7416986830b0a319410885daa60719d42f3530187ca0d6a97fc4770cb1358623c8d60998f198466352fda5fa0e7c1d58ccaa5fb339c1cc8ccea5f7032460d52f98192309a97bc5830bb54bd6343868502c60d342b585508aab155c2aa8cdc97d70f7c2ad8beb084935f60e68d7ca5a31ae415691d4a0b713a482d8458a49b0c2c17282290652493439951838a060c5c6fa85c90e02460a8fac2d523e9480618692d09ff7)))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc36f85f9127603942788935021a024c03b80790b62104a0aec34f06a6146428b849109e213d449d84db129900b60168189069e0d3496340bd869e0d4c27884f309ea255405e896282b712e43d440bd8966136a016c61f06a20d3405e802d19761bcc37786f70eb61e3c3f1851717be13042d283e922ee10f2016c08903120d44016815b200e24d20adc61f017a0224016815b069e0d347918189068613cc28b878f0f2e1bbc7b786db22d635ec5ef8f9b005215642fc85a503ae1fcc45287a9095624ec072837306ea0574428808b0b523d5a0aec34d03ae33346678f351e060cfc15a88ed1eea0cc4110887c82b70d344a4895f03ae13cc2d285171f4e2f7a016c0890c3e02f429d800f011e0244046815b12be218c27983cf0a2e1e343c7876b0eb23dbc91183e71af605fc2d385eb047a00b20adc61f017a4b340468091011e02243c6878f1ede35ec5ef8f9b0bf20f742d3802d9ede2f7c2d28d7b0ab21bbc8b5861f069a3cd405e8767005a214c77492af0f2a0cfc43f822111e900b61a7834d1e46333466785490a8614ec1a1854d09e61dac069802d041a0d5c763815d00a616047ab402d81a6056c01687050d7e0dd438d47678a76003c0bf9223108910f69668948817b02f48758188817b0624255861f0ece0d3c2a6834d1e6a3c8c46280bd1bae25642068f2f213e10f479940bd869a3334667802106a2345405e8e411c02048c0648d4e887b0d344628ccd199e25ec1a8843d0cba3cc2462c34f069a3c8c4b38021002e1a7c799846b0236390234fc5430a9a1a7c3274767869a1b962918f348c3f062430f88c521d61d9c25c86e521d61d9c49284ab096a25ba4edc4cd0996276a4b7c7ad0df625ba4edd141065a23641848f75111925be4b38021002e0d3408d92b12302042c72189050d6a26024a0c4f912b1249625a897a8ecf43ac24887670f5a1e3c4264767a1d61d9c3c789248ecf43ac492878d1ed60d343778cbb01123dbc5ef85a503ae43ac255893b097225246bd834f0a9a24d466a8409080e3c9c795909f0cba3ca230fc18921d612441ef88c50dca24943c6878f1ede2f7c6bd855d069a1bbc65d80890b4a075c13787430f5e12e44a484ab0f8224ec2fc916b01ca1fcc3b386df0e7e00bc3c886eb0eea0d0c210810d0b622502086c08b0b521afc360810d06ea187c2394941869a1bbc65d875d21d612441a7809300ee01e420a876b08ce04bc03583c6924b1244426c4ab1099231625a90ea8dcb250427486e4909b1f0428a47f18a3a14847bd47c189e613c44aa47b18946125c4b747ad85ee1eae3778f6f0f4b450c65d4577929210644af41898f4a24940c4834f06a615dc3d585190a2e13bc27884f5123e24c42428637094624aa3d5c189069a1e3c3d4c6ef1ede3eac8b545778f4a24940c48919083215dc48b47858f0a11421efc3e107be44b23d3cf9517bd1e960c4870b869a0d4c271870b0f0b114c39ec5f701c64452385c34d06a64baa0c4c1890f0a138c21586fb02aa4ac447345318d06141c7bd442b869a0d4c3778f6f22d635ec07185f708b106263c2845d09221c2c48b873d124a14543c786ef1ede45ac65d8cc91af62f7c014808907ba023442685a507ca16ac2d38757085610a43f883430042005c007834d003a12f4668865b113e180c3ca87c10a6201d436081890d7d1e16248870b122e1cf43f883430042005c007834d003a247c25489250a2a1e3c3778f6f22d632ec6648d7b17be00a404483dd011a21342d283e50b56169c3ab85eb01a61c343b8800519a2227c3ca853100ea062603681891a691cf63c2891f09521cf23c2c4f912311c2e38586e509ca1cf649284f312311c2e1a686e509ca24948f485148dcb0d441a690c907f216942c9c089225915de1a8834d06a613a4228917707f217dc2d28089239915ce24b891e8acf4004462455b8ae60ebc2ab86610e790a1e14390ac891b0164840435782ca15445d6800f0a5109be2ad8cd28437159c229418b83563b72001c18b197a09bc00191dd05960b6495a85691a1a062e001840105ba0b2c10d818b07823944241418b80064bd4137818b0b160d5a0c5c18b000647741378fdd04364bd424684d309b232fc66383570b1a12145c880c90aee32e22b7c2f71f062f7a246c26f00064bd42c3835786ae324a0c5c26f00064bd4372818b04de000c2b581630add062e2c9845d091a062a2b7c56f19524a9c1ab46e58b0a161c1ab85528b2732fc137c21b000615ac26584d904dd123610d8003077a402a0c5c5bf0436123400192f523ba062c2c785930e16276c2a986e519ea19842328c49019216fc16e82d3042e306c83c81f7051a3f7455646e588c2300437292f88e1733bc230804c8be30aa47ee45938436101420492fa8adf33c468d84611a1d154e64d8cb108c2328a1abc1a518f509be7f8856e843709bc2a9835702c6000c2b592a7043509be00185530ad6058c1378bc28aa70dbc001856b069a1a1c3428553202e164c1e480030802070c2414593a4fa164c2b481af1969164e1b7868700060d34342856b0aa6405c24691dd08020b2c34182d9179e16ec2f2848307924a6425a844708921af419f82688ad3148c5d545538006086e8ee8553043512362468593176e15a400185a50ad60d343438685202e17822c9c0030802169416e82cb19ad) (ReplayFast.packedGroup 6 0xd4c356890d0c2617fc178868d0fc21cc42888491005e1142408cdf30f1d201e16391748ec31ad418f8c5d0d4a142432a45778a26157e3b08cd0825b3eec289402d900e08f4096853b0042005c007854d179600b42af86b50f92040408d85770f830c8c15586392406483a2bbc613069a0d4c27484588abf04b45e58576850b0c5496a402d825a2f2c403857717960d3c1a686b5005a208c20d8817258e08f429d854d106e184c1598f20805b1ad411e853b069e15341a682850abe184c016895f0bfe3d341ca8f3a8abf233c18f82190f82255424b80ed0abd201e09688451796201c46782851015201e0968bcb100e15de2bb8810900f137c4538285100d2116137812d17962044403831f0d6a21141a082ad106e207625192da8f630ab41a0457791ea0a1620d802c825b14343c2831f0d6a04b40a8881d050a214443e88cb127a229417c8341055a1ec42bb493d82da08a48ed487d8d6a054440e87c91276137c452885399a205b437691db1ed60af461f44df854e137a142c31f0d6a24d40a8881d09e61a0c17d834110a6229466886ed1ed640046fa88cb10fa41dc0dd83f109aa0a12429c6b5063e0bec1a0850d055a0a9c2bb87b1119504b63c286b5063e143420c81511046214c17d8341025a334445382ad054e15dc46787b1894624f2096c31f068213dc37686f11ed61bac80088cf0f92483c15389550f62229c08580ed0259214e27b88230a76008400b800f003a02bc429817d1992024437686f11ed61bac80088cf0f92046c4aa8497021635a46b381a9025d1e163c288ec927b4b6c3824905800614a242fc0a31f1520c60808458826301bc09847058e0a003c010801d002e2f2c49e84eb1062241418582eb0a760d341a9832d0e6a3dbc89e868f0bee169442f8459014603f49124bd3869e008400b83530d5a1f2428486370232123a5e8ce0b0fc60af47d84bcf8366081605d820497970d441a684eb014a0fe2418c26f10612f1e052901c9787175410b4bbf82124b5a5ddc79921cd2ed627680a502892ece1729108975b0d341a9924297570c947cb47c3854e1f0a5d4c2eb22112e96051901c90630544418495985f2256253fc22f064645ea4edd209241526067c88c8492f739e473281a31a5d25be7c0813a92cf3cd41f28d9e92b308bc153826892930bac8a04941845e0a9c492c31b0535217e2d7885e91b3106472c48c58ec2146245ad2c918c5223618b8fe890ff01e425a870a90c7040c30a848a908b0bf417c88068fe70c8c8a847f182063d823d4c0cb07891e9e7f38510805f00bc27588108f0b106447a402f8eb224141cb802e8ecf09bc41e453189aa1492273c13309ce14c23acc34f069a0f0c1cb81530e1709bc40b46bf8a0a121a2aeceef1cde07446c444db84de20421d4c31d20210e5e1cb86bf0ab90e5e2ae83970752136a382c26f10611afe1a7834d07460ecc791469f8a0a14922aec34d0aba0d3c1a68f2507563cf230fc1cb1b4115761cf83991e59147e28484e089bf0be48ba427789ee0c44954407989be0d3c1a8835304ee01e4291851b0a3e0e5467b8cf909c109de1a7834d04ee2ed42ae4277869e0d3413b455d869e0d343f8908289bf0d3c1a8834d06a6137c84185210a3a09dc5da84e089bf0d34291851b0a3e338c6708f7a89b70d3c1a683af1e4510ae1d8916887d30e9c6a7426f805a0e4c00b800f00ea00b4137834f069a0fa48b48d4e87d30eac1a7834d073e35321bac4910a2909be037802c83131e9c8b5415da5663322086c15f02c21b5205ec2f925a101e6291851b0a3e342c6868f7a805b062401684b50e1500b60c4815d21d600b40078021003a005c01784e9127a04343f484cd099602f44c08079031212e449284ab1b6e259c46c915904de22320aec02f017a26040c4815d09722494255918112cd02f6017818905ee008400b80bd0972249425589671f0a22d41ba84c50856046c37d8e63221230fc46c8905060a0a9c17c83410d3e0d721bac01707d21f841998cbb011205ec0c4802f017a12e449283e90fc20ccc65d8089098212ac34183751ef513061a8834d087b13a41fc43e986a20d345ef85a522ee02f4341861f07d2137c7bd43e9805e062405e84b9124a12ac1bac02d001e008400e8017005e24f408687351f0a22d44b3861f05ee15242a1853b0a9a0dd41f486f70fc63ff487d811b13b6042c48284138d6a39321f4c02d001e008400e8017005e24f408687351f0a22d417b85490a8614ec2a68cc921f6276c482831f0d6a1a9a1bac4cd12ce1a0c32a826f111a0bdc8848905062a4b5461f88b50df60dce17c8357845e0d0e1538c8084df15242a1853b0a9a0d0c3f083331992334413743438a92150c29d854d1ffa3e6c137d0fb1eea22d205ec079005e0d3c1a683530f521bec0ae84c5017a259c24290d50c96040c46c8311029505761a683530f09056e2fb9114817b11740c48543069a421a03cc0bd005e062425584b500f102f6017870b21ed01e64a08966805f187c0c48079017a00bc1a691e8817b00b405e878f021b1bbc7b78cbb07ca2f7a05ec61f031201e628c851709e601e4251895e80f313bc05e402f8c3e00bc21e851709de0572017c7f3005a187c0c48343069a1e343c7875d0eea1bbc7b7916b197635ec5ef802f04de15740ad87a90e7e1d0c4a484910956)) (q (ReplayFast.packedGroup 6 0x6ac62f4705839e2f822a9c4d909a612146518553193e32a41ce840516cd19a60018c73035632d22b9c42f095211422b3c00f064206ec1178f75222e04dc8d791cb004649a48fb44e785aa0b1c132444b808a10043ca844a872f003c04c8fc4812b003c04e809486a7003c2b2825c869f003c38b817a805f002c3344021977a3da46fa401d85d2450200bc73321cd003e007801709ce007200bc02f10fe055a007c021069e12a4382802f0956055c1cb8017001e0d4c47688e686a700841a784a90e0a124490083528a871e5c36d852985d6439a1cbcbcb12190d4e010834f005e12a438284ab0922244c4b189310616106c4228518869f00bc1cb87590e0a055c27b8bad01fa0d3c48988bd12620b948738ff70ffd0d3e017875902ae2eb407e870509ee0e5c0108353069e23d44738bcb0f0a4a943ff85c90f1a213443d8ca1056e47bc2a1434f86322eb407e87590e0a0e5c1a785290e661e343ff92c5113d14a67b587e51ec2218c79c412d85d601e69678514804300bc294812d12aa1404010849100f21c140ab850b026613ac7bd856705a60b7405880bb042e221203cc4b500f2247a096c4fd004204b438284b7096a01e44959181126104b627e8021092214543c68f6b256223f2010c021002e046c017875902ae142c09984eb1ef62f2c87587590e0a0e5c1a7857319d604b462648fd805e244c2a488fc91970c34938486988123fa2405d0bd1ff207dc7f447ff90d214523fcc2e924151ea619186a8803b0074382454d863615323d3c2a71fb51d9e25188c48e17373491d8f0089b70c747cb434d8146077a017c02f0d7214a42f2426f8f4e36d2017c15102aa1c1400e84db0ece13d425185150f1a00bc0aa87050fca36d45de826f069a202c7e387fe8a9b0a9c1ae4549863230fa2a1c5430a9a19441a78021002e0464245850a8a7741fc0d587f889831ae433f4351863e1a921a6c4c10a920d4480384c1069e0d343d481550e0a00740a88767005e003c29d817d09221c2c28c820d0f1a3dac3f2834f01962fc4822840d1dda06a46aa470b82aa1c1400e81510ece0c6438588958812437a385c8950ecd159e9438974898324d438581550e0a232c3858567019613042a4493597961522385c1510e15246635c85e2922f07440e58ef4850f082414345498a52152429d90b6922b1b4434748a785ba229a46ec39f076e3532294c5290e0a054c294870510ff21fc3ac47f983423aea294c7f90a5216fc95247f98ff22374486c90d126a107448c490d8832106c48b48dd8a5216fc434889586323fa2434c49121d5213625990ea907b43749584529803a14a448981510ecd14a600e87f9129a243400e87f9129a14a42ee884d069e0d341e1849111ba14643c786ef0442088c44a8869122a022441e49158a76003c3ca922491bb00743fc88dd1299213600e834f069a24341e1849106621ce4398884c921b005c0078931083a23b603a85668a5300743fc894d0a52237620c89628a53150c29d8017001e342c6868ef7034a3b442948bd6907b028c947883c8f870be43e148cf9cfa069473448c5918a33423fccbcb003a1d9c27a87f90b7e0d441a68feb0a2e0ae43c78f6f0d1e16948bb47f986a20d343fc9176904702c470d4817a49241123fcc26f0b76169400e834f069a2f2c41e87f9104613d417a841b0d1e205c3f083c30e620dd2465c41b005d230e0518144914f000c0f048a585e6073c09e489b85ca4502437d0c319a11ec617c87b090bf1ac490747618606217a2b3c34d0ace0e641f44567869e0d342158f2288cf0c9c0ab401d803a159a096c917123e24641e784670f7d00763b08bd302661a0c00e84eb1ef5007600e812d12aa21bc185849704a504b62778bcb003a226c20c801d0ec21ab409692610a2e02c405d878d0f1e22147b58f6f0baa3c7c6288ffd207628b2096c497025a4ac244dc30b127621f624b810b04a521be08589548ec3159c5e585670ec2007427582eb02661a0c7bd8509221224ea3b0c56702661a0c2758f7b0a1221bc3b0801c90df00744af89550616211424a4851908a212e2518514908b0bac9674837864a2f0a3e0c223065d1d8620c82eb09e6145c18592ce8cab106428b4567803a144619390a889b709bc41b402f84de208a00ec02f09b60074016c2f9055a45d200ec02f09b61ad40108017063e086408d87c1005a14ec007854d047605fc1068543002e1ad4010831f0432046c3e087470d060d3c007834d003a17942f389150baa030c0c5833905c201fc06692c700e9136e01781510a760084007854d069a0d4c26d85110202184c22c4511805e005c00e84df0ec21754061802f0d6a0544016826f10461ffc05d8de489b700bc18f86b502a213dc016834f0042005c26290770d4e136c26f81190caa399c25584910a261e347b584f72002159c2c888dc89b713dc29d8021001e15341a681010c26115c24885130f1a1e3c7b586ef09b6400418a8df5119e30fc3e4895489b71ffc668886e805f0d341a988450a2200bc22980fd09b5144642288f5005a1a0c24884f30a221e347b584db02662f2c4768e5910964b6c6fa88c31eea21ea422c84511ea00b444d84f3069e3d0c42885111eaa1e3c7b78f9b121a12b425c88fd06e2239a428c34f069a124497883c311cd211644d88f509e600b429d854d069a) (ReplayFast.packedGroup 6 0xccc664883287ef17dc226836120d6075c26b8459027e0fda226c54f0a8a194417a87590b5e013441888b711b6223c11481b3089920c62ff88b90c3a225a3acc92511411136394918e85af0b5c19cc16502c611340b2875885af24ac16b8167002a05a419c8830925705940b1853a924b17fc4a24831979a0b8216bc97b10622fbc17c833905ae24940b2816718a23124063892b042221b410e8ee4924b14f42a7861302ca058c5dc892485af0ce417c82d71256210a16bc2f902ca059c00a801f18a23124063892b04220b5c44b886d023204240c28e2098a305940b181d11cad31260b281631892073472b4c4982ca058c6c18d1f033e35ca5f7c16502ce05a40b18bef05c120c60b38169067a0b840b1816517dd0fde006801f09d20d841fb84d7106125ee0128c491f1924964bd89251d82067c69f4c4d834a397a467c16502c6233a625ce871dbe072c6c94c4982ca058c19c853a92570ce417e82f902ca058c4958e571a76067c75d492b82ca058c72b801f001a04040b2816d033a06a44958d20988f47443484c39a3a22f7a034c16702d20bec946806905c125de4bb85ff116124960d4819d1a711f6e00a801f02351b665de86d90fb50b5e0b28015003e05a418d82d712492f4e91191e4924b05940b48924917f0c4c8a3914482b7056c0a981550d6e22fc0768899096e310c17488ab25623dac3998c3911322f4c8a08896917f200c40684b718860b94620415b82a605540ad8803101a12dc17288bf188631068848826917f0b9425b86af0a3a439c88488390e66492c413415b82a6055400f800d0202056c620916b09c61bb47b588bf0d5e445448785f7063245f496a88f8917f12dc62188bf11f22f4c61f8c458632243a621c4e30d3d31061858bec987b138c25b852482b72264271916b0dda3dac95888ab02b645f261dc73521cd30e63fc88b8917f42ec45f44cb803e132c0b3801502d230e4170811902120cdc71e4c39802a007c08c8109188930d63768cd0986705940b1926c985b1f8c36d92c49853142490644cb802a007c2658119185204246214c29803e132c0068133180204044048c33112d132e1688165002a007c0b484ca980305a40b1860f04cd249e49385ff11392ee643085ff108524ae42180ed0fed1c5e283907689b713dc2818501172d132e14d82d7a47a0a72127c90d1fc5076e2ea86aa80fb192c2848e5d12563f9202fc135026e008c42790d0807b0c7417c81bb049e00f416b91af0e2e099201ec4cb063a0be47c681bb03b61bd40ba90ed00be445c01e88e700f909ae71b8dfd024635120edc05f063a06ec17c90ed049e076c1358561018e097610b825d0421017e2658f75063a3dcc0dd82f903be05cc02f895f017e466202fc2f903760c74876805f0182300202fd02500be136a127c1bb09960be418e824f220a46bc170424f863a06ec61486f505f2132c12782e10e2f1c5c8b78bb8985306ec18e82f9099600ec88b807d0bba0d02612cc25234a39aa612c1ab035e34a226ecbc30785132e17c82d900060994133831d0682309407f844f01ee309c26585e100061a1c342884d0a75132e34382dd09ba132c2de85dd00fa0fe2613c00305ba229c0ef85dd00f9309616c800324fd308e089862106221cea610cbb1029530761178f5c9837138c1b08faf096a135c2294c178b7e3faa609c6470c821542608c497189d30361868e930db21fe2602c2eb1d55300e2df8350980306ec1088f8b06a6077a5ffd1e10e6525be174896f0ff12ff63778f6f23fd1c1e22a870708a12fe628486a297e70c345f6c2e524212fa63778f6f22d63de43464be59ed637d25f0d2c31be92f7684a83c283b30a3483c41d583aa07641704093839e024a5edc53f055208bc2a0853511d92f562008d5f03ad2f4e31c8c6e979701841c54bc38b3216142a84bb783ae32941064baf897619da5d6c6b70bc914be282852e92eb13dc93785128103166c04083d8801f003c9424963801e43924afc00f2261255600790f4929b003c87c493b801e473a49ac00f246124c600792328c0f003c303492b801e3fba48fc00f23cd1f9e00787e6922b003c8804913801e44e2486c00f1fa501f6007807c852f003c14b48fd801e31d238bc00f0e2d0976007825c84ff003c13f48f5801e3d2a476c00f1b75239e0078cfe917b003c681489f801e435a442c00f1f7121fe0078efe90f7003c80f484d801e405a2a8c00f0aa1008e0078022908b3f2c29f83d88fff142431b86a28f0b1e146f384071e8d1e1620284091bb919a627a8914835b06b4001866918b51c1606c909c8cd306ac649466785d63f0c89e45698cce40c422942438006316c662824318691366001870518ae2fa40e88ca6891b000c62b41ad835a1234001844d98ae068463b41ad891a19a40d685690b0e211464f8ca30766134c26c8c11089a1b8c64d8c41090e411a0d6c669091a06b22a9d2630e6906b60018c57089a326c0d68bb7216615a42a9444d80ce1e4c26984d9212a11343ff448d891a1e140d5884c90c7319c2f0484d8072000c0d2874d18a5211634386830b0e083c2ed47ff8ad21222382c0030ffe1c1463647ff839a072c5fc4759834a000c0d58c528ab719c4309448d8cd21d643c2800303560694629848d216630b4638855b0ad231a23c2c1af000606ac5d747598006))) (q (q (ReplayFast.packedGroup 6 0x1340b2816702c620fc17d8827075120fe0b18167069a20340b2816324461fa437d88730996243a41cc04d02ce058c1a6838f05d2058c9118c3a90630c941704827818e077a3fac30d0add0d36181834c809b013442482210fea20fa40fcc4921cd204e0b2816710251fd6026884909960c2c432816502ce1fd4430886d0642204e10982110b7e208a3facba910ae140c0b2816905d646fc6108847020618fc29947f197e207dc82247db82ca233c0d581a11d8501a6034804c8a670c8415241e783ce2262249c6010bf614ca226c01d08cd0a6e377878f1821079e00e838f11620a6c24981e70f1a1e3c7b586ef1ede3d8c89e80e30bee1f6c95888aa83cf1fc422685f703ce44f23f8c00d003e0402226c49305d211343f8813c889b124c22687f18dda3dac3ed8c1111551f6e21784ad22fa18fc26287f10911113617481e7089a2f7a0f3c1e70fc5113660888ab23fe13a43ed844c8927225c18382e911aa45042b791710bee1cd439c85a501121bbc3988f6301c61fd445084e907fe0d845fe889d1156124c62747f585d2058c0ae8bd310851f6e1f1926485370074458838f116e0c2c174829b09463fe200ec38f003a1cbe174871786160cb446a87350bee1bbc397470b8bee1c2a311d0510a490a6e1748163065a23542b791710e6a073c9118bb8803b0e3c00e87f705d2442487388810e663dac44441e785d21b6c8734159896a384a00ec01d02b615140b28015003e153c0b481590cb20aa460082c302360a6a0acc38f05d2442400e815b02b20e3c17488d1237e25c20acc16505521f6a00ec38f05d2056400e81e7061a1c5c3fa896b09f62fcc3fc856f11aa1ccc2ac87e50d323ce42ca86270c4641223edc7db05411c5e0f3830d0a9e151432782e902ca05a40b18c0d11aa25bc2fb85ff01c622ac13682c32481079e4c1816702c61c5c43288130dde3dbc65d8bdf1f3602242d281e71171204e1748c3a8e2f0ba461d86ef22d632ec66480e30112252c60d8591125900761c7871712e2238400e87331ed6398a38bc30d0ff21ccc3f287171d2623446e089508e2f25ac63e88da871f0bac1c78833102620e4186871713b6209a38bc81310720c3438b82eb0a0a12a4217832d19421cca40cc50712ed204e5d488270e2e141c17584a9085e2fbc87387331ed60c2c61090010206202432584888ffb138c25485070d6614923fbc507214d1c5e1758c41071e20cc41684a3240220e4175816502d21c5c40483230c960a94185810312f91c5e1c78833105a128c4a487390e6220c21c7c4670a8a059400a801f0036056c35b87f709ca206441c87f30a0e1c5c40481190a4a1ff408484b10976209c409838f103e030c05d83711b55206662887fd0042207a3fbc15b05d6059c0b18819188620e462887fd19123ff491b87f70b4a1bd2628c1650a5231263998f6b0fca21ca621c30b02ca1fcc404810918422fbe280881e83cf0bfc0f34bcd8d6e31aa4bec4f7184125ee1758bbb1f3525de3598c6a92bb3e9c24a49458dde3342493c4f7200124963ac886091ab45e419648918bee35ea447c4a3218d22266fa895090e72fc48dd904490db211c3ee886490b720243ee883890631454279881e8fdf12a4621475989ee212a309c3010c251cbe8b5870b81c63dc2309c16902c603f413644cb82ca059c19285d50425127e66887fc889b206466888a085af0d84264900683e343c48e2419da2fe1fe2026c2d7063601340ce82c3055a132c0f8419d83e20b5c18e831b063e005400f819d10ca224410e811902ca127a0cec54f05ae0c7c18d85450ca207c418e8015003e0464226816502c6184c30e81091c3a0674712461390c20874447444d82ca113430e888f093f06140848e1e889b042471741f185ae0c6c423831b063a21cc10e81f102c639f419a8e6a83e30c6c18e8873043a06840b28ec3066a3aea026c2d7063a0c6c29e854f02c601340f88613089a211c44b8873043a05b473c444d85ae0c7418f849f11721134432449f8a7a153c0f8861305ae0c7c18d85450ca2013418e8163093e20fc436888f02da187475c449f8a7a153c3098165030a3b0476b821d0c3a21820f8c04d05ae0c7418f8305093e1cbc4328843107e0bc41148503030a1a3438587d90fca1ca40f88698889b1134448472f85ea127c02682d7063a1cbc436822902da3e6495e472f893e061410e870b82ca1ae4761449f85ae0c7418d816502c6211c44b8873043a05b473e83350a7511360b28163043a06140b68e54866f05b410e8e7c809b013416b831d06360c7c18284f7066e22e443288e111220bc40d982290daa1bec8004337889a41142df833683eb16fc38581f703ea371a19bc3370bc9113616b831b0fda1c042269145112d11363f486ef05ae0c6c8e3815119a2202219bc33705ad0136026815b05ae0c7418d831f060a216c4be88d5111222c4114922d07ef1bec8a2404d85ae2ee402685a5063e0c6c18e82f50eb20fdc2ff88b90a0649246db43f78eb20bd445b849f1305013618f831b063a013418283f7124e1cbc4bb8759089a22e42ff89828eb3236c2ff88968e5f152c2a286bb0bb6178a226c2f5063a11342ff849f911e06cc24f444d889a22da24fc3050bfe08a439787ef177a2572226c49f218d013627484eb0a9e151432887590b5e3ff402687e11062) (ReplayFast.packedGroup 6 0x140c1a5834911f6054c41490910ff121de281831910b3042c48f44d5924a135447184b509c614942838973021613bc48f830b11c11356492892b0212042c469850311c612d4271852512a621dc44188bd09aa134c1a5834905ee1dac3768cd1114222b449c8f7519922162495c5030632247a492c8e30fdd247e1a5834909861c0c0a549138a061a6a486c4fd2562127437e8fa3113d238e35988e711c523f607e8f7091c7055435988e311fa054c486883a921f1dac484490d85d612d428e9109105210bc65089098e6614a247ec8e302a6203a471c4b506960d2417b876b0eae1bb439987d90df645ac668868d2002038c2fb88e311fa042c8738f7111f523f68e2814b06162442471c0e311fa471445d895911c523f60928123067e0d141a38f0b1e0a0ef46a3481ba33e206a47cc34b06921dac3ab87d90fd244f432f8c8491eb0bac1a58349002f1dac00b48e78a02140c4b048e182aa2442468c5070d5e149245ec1531051227e1a58347021611ba43bc349113e140443b489f8df637d244cc2f92031225e0d58c4c8d3f128c5a741d3a03a03f418091a903a60992258c4b10d3d22167b587e50fe118d60dd88370d5a0fc406386350c5e095c0f2473b99a2455439d487f869221de1a5875690cb3c5c3d18f18909313a488a8d7b01c61f848a99068908f367442348438b763e82409c46508c238d2401c1c1010d0d4635883508fb738d471d84611c711ece2f4865f0f65003600688e08f0f00344684781801a225a1d4c00d075101f6006807c849f00341274613801a2f0a303c00d1825137600684dc8acf00345ed4551801a159a04ac00d01290e5e00683968a9f00344a6454b801a24ea2a2c00d126914f60068930899700343034339801a247a19ac00d0f010b5e006890c852f003414b4289801a23f212bc00d11e9059e006880282cb00344734163801a22f20adc00d18310566006889e812300344424069801a21fa011c00d0f0d007e0068550803b0034011401b83aa05f200ac0451131003600f892b00d21f6c0b2800d002a058c69880750122056c15b816704ae0c0483882ff003a056400d416781221f6c359892b00d2056c0b1801f02ca34c419c833502ce005416b801d121e242429180cb0a3a46040bd88f91f1a40bc144904a85af054c048415b866a24ac154815a812324ac03487db01220b5c356892d066a0aa40b1816709960d340ab44cb803e24ac034854b0a8a14f42a7884321f6212443282e5180a195c44442d782c6007c0b28d31125601a415b80cb05ae132c1988848899724ac03482b702c6007c0b28d3101960b5c2a5853d0a9e151487d87390e62249216bc16702c63df2048c163003e0594698892b00d2024415b80cb257502460b1801f02ca34c400a892b01961f6c35686710cea071c048800d00ea152c29e891305ae1782048c163003e0594698833502ce0c8460a401f866a24ac034801f01220c842658813121d0cd64958069056a1f6c35b8671066a0aba16bc2d70b790cd630981568123007c048406986721f6c19a8068901b442c26b91b4803f088c00f409190ee087400f401b8a9614f4006801b0b7a02bc0488849101a363a496c30b188923a68838074901b16bc47446a985a2135435440919092203404888e8922f138c5f1491583a20832489c54b0a8a176a478c7e51ed6140c478814a920308a436a48f19d663212476c42f09521222470c93b11a1236e35c8c3091ab3dbc34848d189d622148be48cfa0f634aa351ce9d20ba1a8a45cc5e50b32179a34fc6b70d3d22de0b9895e86ff012c03b837e916308d482b48ab8ad6149a453c60f0cf5228626884cf200e37a48da489d879e130a44cc25b0b390386146828101c115c67f88570912f04d443f91ae911313d48d8429b85363342440c1bb106d21b60f18861a3ba075a0c5c18b0419216e19086851f6e1a1c0dd8211109a16e44164857a1ce0ba439987351ed61bbc7b081250275211e48b8d8a8c0f0aa430345318d6e2eba0eac00303a91336266853088570eac215483f859a47d241cc003180d14be254852e90670bec8ea41db864a076a3d3c31b0f4d15ce27185728e0b00ec382444d855229fa1f7c2cf089902061f78080905b0b2c453482789d231e2404c2bd23f5200e19088ec8faf0c0460446078642181a3d0c2cd21dd1cde17287368f030aa448946f5a5ea1e82126c0030499127e15587d6889b0b7448a43a98a12304c353438f846e17d210cd1ef0e65079e18f86b1043105a60dd8e8e809b029c89a401f809a007c17d816702c6077c05181e705f64a342d2802502d2059c0b181df011244b41c783a9054e032c61943a990b620ca0b4c16702d21a0c18f82e0871f0bec1568c0083cf059c0b182fb03be022494685a5225a200c178868f0fb21f847b5873103ce20cc0aa87591059079e17d86b902b6483c41689271011007e026838f251a0c0c226816303c602249468303101a32ec37b87e302ce1bd405381e71f3624246bd85f70de61d6c911878f11d2056c480800d003e040460888f9095a115c1aa878111e10e3e1d4804d104e16940b38163069a0e3c41c912d17be02243f081df06660bfc24f81e69073058c0b3834d06120e3c2d2856e904f16940268827011244b4051880c904f1694026816702c6077c18182ff101a30e444c43a99072)) (q (ReplayFast.packedGroup 6 0xa9c3aa48158a022e3a408c8110eb11b4625186d083db1bec37e86d50e4e07b236bc4f508320f3c6fa80bb0b921b5a407d2472001201633486571fd11b463688f9a8f0708bc153926a8ed33ff47d386548ebf0c2c10f8f6d1be909d618c8f6b0fca09d4394475585f208bc39bcc8106951b3635c84c10bce1f3c2f2858304ad199e0dd83211eea4524876882d031e095a318c6ed0fb222945ef44c381ea46d2237c2c31aed0d2e37d87e9190a47141a4c615020615321a3c6b9241d0d16376878d0fb232ec8a18516802f0d1c3aa834506920d2c1a384f70ed21f842378891002d11be1a384f701c611ba00bc34505ee0d141a4834b068e13dc3b487e11cea0d141a384f706920d2c26186f7027a022424892a10ed21f847ef8bdf068a0d1c27b83490696130c37b813d10fe1e3c28b83e3002e23ac31883111192256466888a28c630d141a384f706920d2c26186f70276049448f401786920d2c1a384f7002d11d62df85e488db152c33c43bb8c7618c400f434787761d7c1dd834712fe0d141a5834912ae13fc23a893f08da130c37687031bea45146688cc91116235c459885d09ab0a9c01e447587760d1c4bf895709fe0d141a5834908ea038c07688b305f211b426186ed0e0632ec5f88df5228a0224058888b11ae210c153822f2382033223ac3bb068e25fc4ab84ff08df0d141a58349112511b61dd8347117625fa208c4350d990f9e32581da868f0eec4ab83bb068e240c1a282f706960d242808016868f0eec1a58349068e25e40f386b112ca13f43ab86fb12ae398c6fa88d71ebe222a1a3c34507760d2c1a483e712ca127420888d712ae13e43b5834708da1bb408186150a9a3344459441187760f9c4b2849d0c4213542364347868a0d241a5876b0fb20bdc1a3846f0cbe1a321a3c34b068e0d2423a43e7877614244ab84110e060f9a208c3490696140426143e787761ad483b89571bea222a1a2c3e7077610444bc8783102a0f9c1dd880f12fe1424417813309d61a0c21784e10f0612441a2864b217e255c0818501100a240c18582eb18410d1640283e7077610444bc88d70f061294491882f12060d1446c85f70ccd0d161dd83e7120610444bc88d702121e0c2528923101e25fc284882f026613ac341842f09c212441a2834701fa22cc158881b01220e0c2428e670c2a015c03187371a86068c762481b8a1200441eb8fbd209638cc1b28606902b12744b2480f87ce0eec2088979100a240c3c1850311f120161dd83e702a220ba20ac303118510461dd83e7105e104418583bb07ce105447a850312fd1db60df81bd1b0110561dd841510ce25923b1cc2d246d132633f85450bcd0f9e3b187830946125c41a882907ce20ec0f3876d101d0f9e3b18783092e20a425188350942205427a88210992106427a87630f06128c41a83e70b4a179c2f086b90b7e4a4440744c9885e1e0c248834b0692206c2fb860f100a0bc4346876b0fb10fe626483f88edb0d2c1a484f7121d1d8e3b1876d0f0523061758bd12279227e31b87ff0f4a19dc2e6854a8edb0d2c1a484f70ed61ccc29484f710fe1bec27b81511222128c24b9001113e23ec460875b8d5a1f221f3c34506960d241f3875b0ed91d8e27a834b069223843b1851691c3054447384f506960d2418c875711e61fa437d88e10d31239e27a830d05d623968d8865719d92366275842f11b121e62d287608f0721e43c148d989561152469c4f311b121e63aa8878913f05444854879877605443afc90306160bac1a58349065a1ccc3b5850112ad105628483bb068e0d2435690770ffe255c44585bf0a0202ec43f875f082921667fe821f23f91e962e887fe8f070eec417875589ee1d523bdc95d1f351d561a583490f7d135627c89568963061413e441182a2240a1ddc3bb0f06055447d84fd0822244426a88e50936227c3bd8703187e0c543aa446d86960d1c236441182aa0c641dd878311f613ec42c43bb89521e0c0aa83bb122212c447984110eab1fdc43c4411862a1042258c1550f060eec48884b1103223aa258c1550f061354472841711e50eee3c1815506960d2446988eb0776054c40785030ed61bb43ec82f70f490eee0aa878309aa23941a2834b068e0d2428187570eaa01bc1dd84a51216138c25848d382aa141446948e3a08a23862048bf091a71e0c26a8bcd1216164447248ad87a6007a449d00522d5220e092916a88df0d2c1a3846e8f071e0c26a888302a62054185890d05d20cb448e87350e173dbc377916b0e1635ea441c5910f0521de28288ec8f071e0c43b894711a6261440c887709aa24a429187ef12da220c4564877896e138c46888e711e921261c4838b0a6a001c1b647839092141c35988770f05219e27e8858909313541a2834b0692234c49789610616239c0a98417082222743b6883b11261bdc3ad8cc919a232ec1f3884910cd234e28188f491770d2c1a488ba9107126c252896c90ef12a443b888312e6124445648838952054c2488883115a20a2441c4a90a0e148c83b8491115a220c18488bda3d615ba236c87f08d922ee281876a90ef12a41938876915b13f444f8ff32561104605d84109093022489588ba8eef1cd43fc459386c221242fb8e5b099216942c9900688df21fc3bb846e914317dc34785a51cb510461a383490a0210440a6487790ee) (q (ReplayFast.packedGroup 6 0x477422841fb862a451408482290df61bf45fa86d50e4e07ea44fc3150a2a4b6c95f8fe90f1e170c2e38f6f18e11ffe356889e8f4b31b420c8b4f0eb21e3c7b78f9b1ffa2b345d28a368c1b251c259860d15162d044e78df50df61bbc6688acb0c1e255c0108b488c1b251c32d84f708ba106454689d1062a0bdc3068b51100a1eb43f486fb208a32140a590010b86171c30a8125160645ac2f88f9518e1183635686370ffe1e943e486770b9a2c0c3068109159a31d607692d6928f251c636ca8b16822d1c5f2c315141302ec25190de928f10644e88b4f0eb21eae17b87ab0f1d23ae2518fe890eb11d47f4451389ee25d428981090f1a2f94592435d999228fa0b9c94706ba05cc22e8a9509ee2a2c43a83191fd6307c28b85790f1a1e3c7b586ef1ede40040a58107020a242c5048c6d0cb631cc4cf918914d60bc4347868d0b4e23aa639cd7b0bd231a2636c875152a2a4c30b8f9b14d631a45d2899e98d332ec5ef808f011a169c2d586ca86bb0d7427b8a170a2d0d7627b8c6d0cb6117428b878d0f1e3dac3f28f6f18d20c5c7f58c1f177a170c2e3900106ba31c64778b41159a0bc4347868d11d716ac2fd88ea86bb31b463484f70a2e1e347b591c50206400418b8c1f0c2a1f945de878f189e0aa4117835d058632048c489d098db251c0b984f70a2e1e3463488850a1a1af477b4c6982e613dc28b878d1ed637d45a84c5f916202524b9c7c9162d05ce0b9894789ee150c28b448f8d5a1ffc3d285cd12e5103e0de81bf07b105ce2848947151613dc28b890b0f1a1e3c5048f6b0eba3dbc8008a7b0f9244ec32585bf0d5a2a3454983cf1f361dac2078a6b084e0dbc2478117022a05cc034901d133d316e27b85170f1a3dac628878f1ede4004513cffd144d31468008b00928f142428684f70a2e1e343c78f6b1ede31443e4913b0c960c8c18a8df50b3e052c5a080b102063ff451b86ad169e3e6c56689471d06315e0668c538146055a628c4f70a2e1e347b59001189f37d4581496d862a25b2626ca0314ce05745c64c49947e27640ae8b48988b379476881f31ded310e17f88fa988329640ae89f4942f1e5c36d83308a8313cc32a890b0f1e28f46f98a1682e73dbc5ef85a5244601a417f81730a8130e638c87729867275c7cd89ae90b30bac42c41fb83f609e2137c4a309ea09ba618ca8d14122a2c279890a985b183494d46578cae46c2306d03f0c1a007a60dc4ab209523ee7b788fa89cf00dc01a84e7229d30660889063051a122a0d0c1a1041923ee73a88fa982b0e0431d858e9827120c64c81e0875317341d44c0b89d20da4229497d92fa3bda604cafd118a280a603c4a109462a72600c4a3140506860d581a087530c7c1d441a183423af25f9d00115092fbe8008b1497c72c345b587dd16d908ee005823a97b709340ef451f8d06147a5e9c50922752f4696d8b1e978707942f081bf25ed10d621a89aa890f015c02d8e66886b3e6c4cd438f886a0e3a0cdc19b090d22c608a88b0871f19141c745698ad211523c4c5090f121b0c92a4897912e39cc0d08ebe9773152c33b4baf9d86068473e4a7f83760bec7448fa093b704d47d249858bca22e42ed41f583ea3faa4c1cd3d034a34da1c3c38700b2163a4bfc1e50aca077a4beced1034635724bcc18d022e116a124c22901da09224bbc3b9075e353a4b9c54b12ad25c62518b5c92db02ec2cf496b878600e41e449658a1241da2b6c1750ad92586217848500ca412a4aec4a31719255e25686370d5a19da39ed1a10e7a46da1f3c50907cd254e256842f0a1218dc61486ad17f23ddc24249519ed624224a6c0390f9920c634181bb1061167e27b925e8107167c041494b822e045400e454190f60792198c221066108ee11d85410e8d2526181813305c244a40dd85da8f6f131c3db4947845e0a9249fc3d5012124ee001915687d310ac1f48f2292730c3418b92aa926b2b547cd8b5c908b21142704931886a17d2497c019086e3602328c3d90a8e14fc328492d830a09e2495c05b091524a62ea90a4878b0e0c1e2492599a22bd2491c081244d247e16b83f0923b0a5c2e88350922335dc3c64533831e14ca487c10916311ee611a801c898710cc26147b58c2a09f21bfc37f134d0a5614a85f3236516c62ac85b08eff0bbc09e476f9ed6197e6fa8b4a84eb1f942ac929d0d32197c2f485790b2a172c3da87b911c21dfc0af82750c5916c63b785b0921b1ad483b46cb8d961dca485c51712073e9c7fe48fb8dde3d9a47cc9a7030a271247ac4ff236123ce186830716591f162ac86038c061f143b848ed8d0a3f82475c62d0f5f1dfc3b8476f8f5e1dba1bfc9fd177a27c200bc01706fd124e00b8492800b005c00246cf802e1b3a3b7c0170edd1dce00b877291c3005c8334771802e1dc2360c0170d811b2e00b86ca8d8b005c36248d9956637d45c848d789761a02464c2fb068d230e8008b20917716ec2f348b38b7602b476a45898786162484348a39ede17dc34448a18972396a449c5bb220d1a562e286950afa103a448c0ad2269222e52f815d170921fe2518b9090cf12f4950485d904227ea41dc78d0f1e1f947b786990d1e20d62df8c0a905f1ae43d8482991421a323cdc01705ea1e343c787e51ede411464292bd0d1e17a42bc85590b521e6a410cf9b1369206e1178c808eab) (ReplayFast.packedGroup 6 0x1e22351c4a317310b0627b85170f1a221449d833f1db9037606e822589661ae47aa40dd862a167c05880dd0a121ad462287c90d45037606e8225118a1d72112c15109ee145c3c68f6b1bea1e3c16082250f850b067b7871481bb13dc28b878d1ed60c540a581030b3e37d43f28767190a411449d831b0c2a07f40a8833f0a9a0b02069c16f01a603743db48e589422a7a3dbc1e709ee145c3c6878f1ed63dbc3db8ffd2002284c4648a868f6f13dc28b878f0f1a3dac35c8319183e471430a810303ea25f424887b7084223924bec6b9095a3d52472c151228a26720fac31b0556483c1628d7681bb05bc06981f501b9238627b84a117dd07d60f386b909220c542cf80bb03ea12845b640dd82de054428c878d1ed637d40b780d30d72079c47085190f1a22142568efc81a705bc06e80d3180e23942178491062a167c05880bb17c61e2618f87891889239624887c9254607d627a8317183e145c2cf86150f1a02c47b581f5238a144e826928881a703740b780d30a2605443fdc7fb05f214643c786ef17fa2394284831f1b7245d435383a920c6281460b80cb12f91fee3fd85190f1e3dbc2848db902a20ea421a891d12e91fee3fd88988a27034c2894c178b72438a48ec5b90bcd144e28c878d1ed637d418a92db0a261644586475d8ece14643c68f6b1bea2472069c5190f1e3dbc37780dd02de0c9c22e87c302a21d7421a84f7199225d45ef916b197635ec91183dd07ca120c3ab80d31dd51d763e485190f1a3dac6fa891d0a321d743c640dd82de1ad406e8c17180e4a8c18b8feb0b922f8e2508be2982f03740b786b5118a22644628c0982a22ff628c878d1ed647145f8804b06323fa461585790f1e3dbc37792db020a21c4639899c8ff7054428c878d1ed647145f8804b06323fa461585790f1e3dbc37784350ff6041463948c58a321e3c7b786b50ece054419e833f118a2f0c37788fb25b6255a5e1d2db13952d0662688fb1405231696d8c091f362b1a3b3c3150b3e02dc28c878d1ed637d4941878f1ede1bbc95f8fe90af24b6c2898105119a185c6348151138503760b786b501ba124460392a309ea0c5c60f85170c2a1e347b58317238a040c245904d067e23c206ec16f02a2037238acb991f362bc206ec0dd0a321e3c3c68f6b02de1ad46fa82250e2a14643c6878f044a0c542cf8f6b1bea1f9418d904503fa0cfc16042418a321e3c377878d05ee45ac96c872901a217a4120822c8e373ff46208f9b14390b06398878d1aee089c16082f705e226ca112cf6b06361ad417c82a704491c5660489490ece2bc2112c22f1aee32044a440dd82de1ad40a8816f067e0372069c2250bd6034c38d871481bb05bc06e85190f1e26b452188c505f229e206ec4f70a321e3c7b786ef0f1a1f940b7831b063232146bb88f10c2a08bc06e8111086a43344ba84cf098a4b64911916b0bee120c90f49758a321e3c377897494873dbc55d89ad1ffa3e6c50988fb14f1281696d8a048b47168c1ec4a078b0e443a502c99d1992281a4bac8c5199228123aec8851ded1a5628c878d0eba1f9427a86950632411464289750f7e17042f6810518711fee3fd88c510d5255e4e58cc91461254e07f801c8337066c24249499bea27da49dc317182e179248ecb99094613dc96d8515164e1e3c3e186ef02a22bc466889f691cb22644d687c3118a29e2470c9f725b6231459387c315e1168e2d182e091af13cc32a4899a5b62a1a32bc65717190e1e31d83868477001c11d48898d7222ea00dc5650035216619f8c24832730640c943a98d6a0ea22b6c5b90ad90926177824884bf097c49d45678a7e24722a8c6b711ad074e16a81d285270c6c44c40dd8526037228fc3210acd108617b8bfc85a70b4c61342d18616308202fc2d100bd05ce17f855082df05cc210816f0a3e2a845af830909421d9627b812c8a3f23940b9c16f02e610742108419152e0c2428f82eb10b2290c4a98b6d1912202c91b913d09221ffc2d285f713ba10bc05184eb1b7e078a32bc2eb09ee18b2210c657072605bc0b98949154224cc18484f705d618b45bf84b30842123c3b28b81191246fc91b913d162e156431f85f115c217ec44485c70b8623824a4c65711cb05bc27989490616255c24782eb11ca2a9a4abc94702dd2526279830b128e2144552494792a237d23d2c4a30f4923be553895d0176437a32bc51f096605bc0b98419091e1f2c3ff86572312239c175830b09ee2abc57888590ec6296c61085a501460c0c0818bc30bc220b40f2848b05aa0b3c1c089488caf0bac27b89a513ee322432b923690af195c3b1451f82e605bc20c850d10ae147c35e82eb061613dc20c862d155a2e64644889fa3d648da28fc2eb02660c2c27b862d155a216452c80a3060610bc275901d0a3e2bbc2078e170ec5215e20c87cb094627d43ffc2eb10ad1f2e27b87a5861604b2316c4a300f1183617491b084570ba403c416f82e605bc0fdc1fb1682106c59a41fb883a106459b416f82e618343d2816f15162d04010848f169105be30684f708322a3418a88ef0966196c22e87ff16a210bc8c48acd05e2227c0fd89470fb21f7c7b587e50e42052c5f89045190a041c0828125016607f42e185c70e5208ac31687cb11c21b14300816f0495251e56682f109d63ff4347868d146e16942fb80a303c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ff451f81bb18b2097c1a6493b802a13dc47880d30d3e1e343c78f6b1ede40044ab893b144d1a7e27b85150caa1a7a4abc32109d63dac3f2921b10e60b1c0e0818d0122317c0a2493b802a06ec1a6876101460c0c80e8c9491e3034c8544445855211120b9c2a902e523be17590e091a713dc3c6878f0f2e3dac36d90010a5206ec58589bd24360b0c7c948c58dde27646688f9305fe2b521aec35d13b1034e0a880d28263038c09848a38f1a1e3c7b586ef200233446648a148e5b1e3c93b872c900b1e343c78f6b0dde40044ab46a38a2a1954351434585ee0d120bbccd11992289206bc109062231d2069c0d7002a079c40288410d72079c27b88a30a2a19544fb831d0922034c4c889c31ffa0bd40bb48a38f1a1e3c7b58f6f20023ff44c481f51331210618e81bb11921ae427b88410f1a19544fb850f138521067b5921b2002272a402c1e70b4e057435c80bd03ce13dc39685150a2e195424887ad0df640040698a2a8e5b1e343c78f6b0dde40046688a2503ea28522d3c2fb11923e4c37d878f09ee47b48008655164d035e00a80d70a33142448640d7802a117406b84a30a32169a1eec4a307b916ae08381050af231ca2d3c4a303d606e41eec7b309ea431c28a878d0f1e3dbc7fe8f9b1312261c116c2a723dd06e6251815d05ee3e142d58f8505ee057425184f70eb24b6c3c6878f0dde3dbc65d813b1af62f7c04683dd01c603942fb85f90b4e1efc396842d12b206e41168a3106321ca228cc2fb0a321e343c78f6f1f263e6c3fdc1bb063a486c5e184d51375035e00a831d08ba1fec62680d7188116ae5128a1d108219a41e784190b561a5228cc5150a3213d44024241837609044fb89b3110b486c8f142419f261e3c3ac40d789ea0f3c20c865512161e343c789971ed61f943778f6f219e0bdc8ce831924364714642813b1af617ac06b842d0362049412047fb89ee0bec18e87fb0caa27d48f68b988ff706ec3c6878f1f26486c5014203861e061410147b393ee234c4cc46cd8966034a229c4011afe114a33dc2ab053d18ee6688a1a81a718fc069441d971a257427b8bd10a2a1e3c7b78f9b15d20be40a882a7045e32044f743f7a3d62f7a112c2ab241e18fc33d82e3222505be27a8b7f0fba2c5c3e181510d99005600a816f044a2a8427987b3083a1ae431d86b903ea1f0c0a886ed058329bc66889a2844b0b0417a816f002a08941fb81e717021ae444243f7844a0b0417a816f002a0fdc3fd86b5110b37d48cd85e6844b0b0417a816f002a089435c8875177a1fa47b791eb0d1d21d635c88750a1e2c5a43ac6b903ea1f0c0a886ed15c233444f347fb862a23ba366c9e7193a2b82160c01502de0b045508a0b09e61b343d9caa703ce1ad455287c909464b6c53e46cd883a1ae4464863b94fa143e084847517e9107655284a30a2a431c3c6878f14fa3dac3f28f6f238a32147cd81030c2a153453742c182de0054160841d03ce1ae45c08a5309e6232458f90010df63dbc2f385a517be05444f7441d858205bc00a831507ee37d447786fb0a12054435a8c5d07523dbc2f385a50b722f7c4c743f796fe2e0425186b525b625ca160c31709ea1a4c0b78015044a1ae416084b30bca179c4c285bf0b4a18ec34c867711461fa2160c02116be292c25088c925b62c5a112c31700422dfc25187dd0eb24afc1298b170f1e18540818f6f0a9a3e6c57040d38556130200ac16f002a071c0698419044a079c35c87fa844b071c1128ffd0fc21cc43d9422582a2089200ac01501a605bc1608419155e079c0a88aad09462012160c16f002a034c20c841d141a2a5c16084b302a20fda160c41909ea2ab425185150f1e1eb4160401581a605bc28788750832107435c81e716da296c27b8315096617942f386cd1192261429e82ad164e43042c3867715e24004084801504520bc40f68bae90eb0c5c0b780d30a1e05440b786b903ce034c20c841d10ea12441fb87fb8bce011c4c243f78d72079c46483f70bca179c4c285bf0a7a0e049448bf487ef277458687ad07ed1ebe35a87c88a1f1ebc0a887fb0946143c20c89f50f5a1bec5cc86b520021f2459247fb8ff6201620c84f70a2a1e3c7b787ad1f3627dc4d992db09be270a3fdc41913ea1eb43c787b389ee14523d7c1510ff6128c20c89f5062e13d420c87ad0fd21bec34b8699238a4004592895b0c2a15e42e18103024a153488a8aef0c0217a43d787b28ff713d420c85150f1e1eb427a85150f1e3dbc3c687e513ea36d47cd92bf0c2a4a0c08189c30a9a26ca3dbc4a3132d1e267fe8a12858305444d242258946310206ecffd25b628aa069c0d302de13dc28b878d0f1e1f947b780dd044a079c35c85e70bca16940a885bf208a2f7c4d64225844a037427b85170f1a3dac16087b70d6a1f243c447b789462aea160c2250922037427b85170f1a1f947b591c5190a040c30a848b05821e2627b84a317e50b063c687e5208a16fc2f28319067e04444784225844a037427b82c10e2a054435a87c90ff51c5628b878f1ede2aec48588991f36284c53c82fb054e054452142c181ba302427b85170f1a1f9464286151ed64714081831901ba1e3c2a681511ede10d417b880481bb13dc28b878d1ed60c546fa859f01620374160871503ce1ae44c28c450ebb161c2f24715892210bc35186b50f92) (ReplayFast.packedGroup 6 0x49437986f70e5244543f1823f0926450c01886ce82e70c6443e8517183e3fac3c6878f0c2a15e47b586ef1ede47146688103020a041c0fd861702e6153447b8c7283f71bbc4928b5503ab0a9c6214173915231a20b7c7330c620cba03ec33505be05ca00ac16f044a00540fd90a50bae01f431b85090d0604cc27584ad03a901f631b90a50a1210bc27584ad18520ce4242896108a2319c1b2867d050601f20fdc25f01a607ec175844506162c7c229c4f721c1111647381fa84bf00540fd8225061605bc22980f98c7e0c8409983010552147c117903f088a25e482f801f022a132c8c680f9003a099c0e0825e88a705bc31f80d30cae07ec1758015044a1cdc5298ae909ee10bc27584ad025a0b442508127024a040c5b288c1091617dc2298451044605b41de8d268e6f255c484469583820b1c275814512b603040484657802a08940fd81bb01460c0c0f2822d8b4a1e820b7c0d303f6195c0b780150d2a08b418585d50bc2169467646cd8616438234ac4f5061a0bac42890e11639195e0fd822502de034c00a819107ce08b427a830d0cae07ec1868225002a255c39987c08caf214452841fb802a034c0b78657044a13dc0fd8b0118a2042437d8f6f23122b2c4948b4917ea0bc42df87510d1d07ee4948191169228d417a863f09ee10bc27584ad12ae1e343ec85170d1a1a3c0fd85f70b4a11442f0836523e6059232bc16f01a62d1c251863b002a05bc0698b47044a0f9c5a489570f1a1d6231dd2db160118a617484f706161ffc03c45a9928a1fa2287c2e705d2263a20ed22b019909be4ae8bd0845b2d241858656844b42a40b7c151002a1464069822513de05bc05e8ae919a21bb47b5826f09ee400458f86cd16ca106c5c04225802a05bc13786b9044a02f418e80d310ea08b4248841d0a1e270220ec31909ea0bdc20e919d0fb20fda20ecabf19a2179447886ed0fca25ca116c31910d2437a112c16f0d72005418e920f055618fc162829f02060c640fa82530fb21244112416f81a605bc00a8519083905be0b7826f002a034c2d4416f802a08b43e1826f01a605bc0f58737063221bc34a84a3112a23aa116c26f002a034c11685a9863a07ac39b886f0c7608f4425831903d616a425187dd11d61d643cd90de8b530bd44a189ed163a467408487d920822f7c95e86290c4a15642d48602909729443ee8a288c770c6427a86950c76128c3ee88eb21be14543cdc8c708121e6a39bc1bb09ea0c7490d878d0a2a128c8f689ec845b13d442582f9045e08b4153851509461cdc4f6484b909613d40f5886f0d2a128c49a851490df1bb47b587e517e241142048932909713d47e384d50dda1e34425869484df0544137801501a61ae405e851912fa27bc57484f710dd25f627a85170f1a1e3c7b586ef03ea40043abcabf19a22702137c0d3002a1464137841c8d2b27b46688ae68c7718ec4c7426f93ce13d40f5845d0a2e1e343c78f6b0fca3dbc3ab826f20022fc482288c7163a1e6c95e84a30bfa102c34a475789ea145c3c78f6f0f1a1f947b5831d13ce07ac22e897d12660c6490d91c517e2411464281b1020a17142e0840b0eae17b417a868f0e5216b40b08c3893cf13d418e81bb0a2e25fe90d878c84df29441378a2892672dfc4998a4b0f361d6249ac9350f1908b6116878c92fb1e3c7b7878d14a23e6c8f782a7143525ce2df85cf0d36152c91a4971884e1daa07dc78f11ad03d607d80f512b524d619f91ee925f0c8480c48f18ba61792477c3030376028c4bf487983760d320eacc2912c224bc08c4191864204cc18181bb01460d347c5825d032207523dcc0fb01eb03d434fc0bf018200720c8c0a9017e03043dc40d391e2034c00a81910d3e0c2c27b88ef10f21954473897090f324a427b878d0f1e3dac7b79001126a3ff491b8879146124d63c68f6b06161e5c36d92c509ee40048c48ac108324b4a477c30b09ee18fc4778655126a25c6494918915e21d8c2d285af0ec2296a49ac30b2312255c49a87330fb24b147fe8a1c91df0c2c27b878d0f2e3dac36d8f61029a4b1408180b1088a097481e90e68d3f13dc34f865512e223bc4b985a50b5e1d8451b4973a3122c0c566900105e244624b8c92916a123be49a8957146e1f647fe469f89ee1e343c78f6b1ede400434f8a270ec2169434782f123122af234fc78f1ede1e3449481330d3e0cd415491ef0d473ff451f469f8f1e3dbc494869f15aa3ff41788a3f10f21a3a34fc9570f19064634f830b09ee23c406980150d460f9c0c885150caa128c4778b248323175418584f70f1a1e5c7b586db20023d840a692c5020602c478f819104291a8e34f830b09ee23c400a897112e61a8c3c68f6b20022144599497381a61a7c28686bd09ee0bac41ac7a1106a46c23d0c30b19d906464b9901d046202540c882b50f4246a24b9c30b09ee0bac3168ac492e30c2c27b89710d461e343c78f6b1ede0534058825d10a23ff4533425d864204cc18181bb01461d84476897f04b925c627b89570e661e3428a8655094624d418587c114b124d6099830303761d843338c9506991a7e27b88f101a6005449a850903b60f9c32086470d3e1e343c78f6b1ede4004513893b84ae1d8249ac01509ee23c4069893b0d4625c43c792db1ede24d4585495b86420854865818d012124d61908133126a)) (q (ReplayFast.packedGroup 6 0x3dbc059427791ae21fc28a40fb8f1a1e3c7b586ef0aa502de07d8ba5016d0486187892c816f048407d80b7215105ce3418325222e06ec17f88371d3202fc3c08069181e255205bc151006200540dc80b700620c7c35a914d002a047424b84f10a2a1e44375810b1c62389c0d1812e816f00c400a81b90062005418f882f09ee05cc25180b713f505ce96d8a81164210644b640fb824200c400a817301f609dc24a80a309e2125c28a87910dd61e347b5830309d605140719103189e29ea07dc0fb09e2125c28a878f0dde4b6c55e8cd1137905ce0b98031002a06e60dd82fb063e1a0c2ea86b517561aa43528635052a20c20b9c151024200540b9849709e214543c886eb092e07ec96d8335133a03b4534417382a213dc0b9865516422bac4f88aa9061e042463a41738f1a1e3c7b586ef0aa606e2090c121174a42a409084df006104860908191024200c400a817301f6125624b84f10a2a1e347b588810162335207dc4950dde03ec5a54173824200c40dd82fb0d06175435a917525961aa48174121806200540b9815109960c0c05185770c7213c424b85150f221bac3568121028a038c19a457783f629ac3bd8a9289972a3c27b84cb0ede1e320b9c031002a05ca1efc6ad1f9d05ce0b985a707be15da2d3c4f1092e14543c886eb03f60cd453580ed133d15de27884970a2a1e4437581fb066a15dc20c85a68aef21f415c81fb0aed169e53880ed134915de35a84f1092e14543c78f6f0dde10d409e868f244602248ee896682e705cc27b84cb8a2a195443f8b4b07bf0bec42f41738f1a1e3c7b586ef092a0bec42f81730832132a0b9c4f707be128c0b985539bea132e4f88cd115d512564e98cd1159d0f7e49289fa84eb0c2c962403187be09d40188015099612541ee8a6105ce23cc2298b2c89970f7c13a8031002a125426583dd14c213dc173830b0c5a10e45cf44cb802a00c413a83df07ba12545308af70616154c962449587ba028c27b830b092a407457b4495a58a1ce4398865517250f7e13a8031002a0f7431489fc87bb13c424b83738a2a1e347b592b086bb1b243b84343941e05744d3427580620d0c27a835d11961ccc39a87390e62318c32a830d09ea3dbc1758ced04ea44f21aec30d09ea232c39987e50d3216fc1a2c30d04421d446024343892e480219cc30d10ad0cd624b920683734004540417394e615dc4d34031802a00c40b98151218a0cd424b85150f1e3dbc0a881b90ec2169434782b910f90cd60a890c502a20cd451c815105bf0b7c4854335832209de582810904ee0b7e20c8b4a84bf3ff451b41b9847e1a8a0b9c01502e60ce411f8a8f0dae2d2a0b9c151006102ce7fe8a5f1f36287a018c015006202cc0dc8173002a210412f8497047e1eca12fc84107bd06e60dc825f05be30443c6878f1ed61bbc2a4835c85bf057451c425f84be30443c6878f11a63f1c462425fa18a2d5c1a28f6b1f8e451458241b98d7202f427b85a703721cb460841b984be13dc35c80bd0372228c2658516837313dc19a865502ba2952059c031002a02cc0b981b913fa280c24b83dd092a1e343bd87fa837313dc0dc823f07ba27ea0dcc31d037608fc4f8921b0f1a19520bbd0ed02c902ce018850d02ae13dc0598c11047e1e3c37781b902ee0dcc402424185f20d0a0dcc2fb1f2502ce00a84f703d602cc5cf84a3193a0b7c57b84d5037102ce00a81eb016606e444540b3863a13dc0dd80b3016e128c4bf851481670c7417d84f709aa02cc32a8241172102ce7c9878e8063005401880b2888b242c4c443df93fa27c44c984f50ed105ce4ec823f13a502ce059823f02e502ce4fe89a70dae27c2018c015016600c219cca9503f62d5a059c4f706720f7c059849703f62262059c4f701662cb21efc3df18221e3c3778cd110fa07ec1828a95105e29e21efcb571192097a19cc23f06720f7c582916306890f7e1ef84450a2e1ae4265c7ad0fd211d482244458f1e1bbc3c68f6b110647121efc5150f1a3dac8008a810a2a1e343f28bbd06ff3dac46143398a1a0cd428b85150922055c35c82ab0f5a1fa433f861519090cd63c6878f0dde3344664833514722b3c1548c42866b1ae40fa42838fca0dfa112c1fb152900c600a8031044a13dc14184a30a2a1e343f28bc3218e26748ac89c4850726ac0fd89fa844b005401884f705060894251889903f60b7e96d8b2c85070a0c25190c70a2a1e3c8c08b0515021eb43b34283847e02de59580b3a0023dac1a24031802a00c405b80b284bf057453040b789ee02dc62684a30a2a1e343c78f6b0dde3dbc664878924ae298205bc25f094614543c6878f0fca1bbc7b791811992128c50788550632437c1298c85016e041430c8c7284bf222c11fcc110f1a3dac2a44031802a00c4059c0b313fa05ce0fd89ac81670c6443e89fb13a6269c3ac84a3257e4a0c3c7861502063dbc2a6885c8063005427b803102e602cc112cabb173e07ee18a887c82e7005427b80310a2e1e343c78f6b0dde33440fd84a302e62d5c92b8a9482e713dc28b878f0dde334417d8715062a21f40b98af683f72bf45ae82ff054e2d020b9c2a711f500c60b980310167128c3d58514806305cc18c887d15662d544b481fb07be0d1417b87e90df61e3c1a58c85208a47140a6851515ea24942bc85c3020a041c05981fd024e) (ReplayFast.packedGroup 6 0x18b603980710039114e2298bfb1735181e04f90588bf7160c00f45d7800e04022d3c4db200115062a08b5a8aef1fa437d87f08aab02fc8654553a0c247120e4c2ed0e3e072436a454f93d627cc20b89e0889b0e5c226454180422d32288cca503ad126624c8dbc89970614555449f82162fd224ac5010d99114e24d849d16e911360eb83fd06d60f5400e44458a06481221ac18f003d109e27e8814882341d4152421984320cb20b0c6070821057e0af81610e510e2608e8e3086e7461c6fa43498a0625c4650433189c61152059c0b31cc50c1e17f866685fb0bdc5f442d7a2da178a160c70311390afe16b8c6e84bf097c1c441b98a3206e2137c22f04d9097e5e58585209a0852061c0070185093e17889008483040c43b422b857e1854601820683eb0cc46684095812a00c400a81f504562c645a1830b05d6114a115cc110f1a3dac24b863b02163d820fac1f500f200b40a641f5812a00c400a822b03ea0902115c151006202541278015045607d6608878d1ed6125c27881f50f4a18ea115cb1913d22e145a184a3060e0b04115424f802a00c40a680950482125c08e92db021630443c78f6f0dde27045ef81fb1976169453e80891f4228a40e786b51c61090658c881d1709074e27b8c9c80f3074c04a80150062090424b824f02a218ec1858078849f4b6c55f4079892e13c4172807884832c6457182f1021213dc168826e83a70254018801503a6125c608878f0dde4b6c3ab41d3963227a412f8ae281f714d41274095806209040a684f7002a43cc17e80fb02660c0485583730692175480e80c7042a06340e9809508330a34118434986923dac3c68c1086e72d0c3d28b8486934ac493a8c3e84830534018801505fa0d24608878d1ed60dcc31c86ad07e209021b9c1f50ef64ac4565434996862b8c175830b12f613dc03c8b85094218e4356912316c217342e8823a85fb054407d42c189e62dea127c5d1049d03ee07d90a884834ac40fd8a8a83eb4ac45a340fb802a00c40a681f501f60a9c11782f918221e3c64086b523aa07ec4d140fb802a00c40a681f518221e3c377878d1ed607ec66a82c101621ad42ea80fa83eb27a427b81f515c60be4153822f19021e3c3ac8515170a12443588639114d07d664e8cd104822e120a6c031002a0bf40a683dd170d053617e81f5006200541a4814d061a13d4018801506e60c3427a82eb21c210e458c414d802a00c411f830d09ea24dc57182eb242a1d8c03c91b105a21ccc39c8595094204947b587e50e6223040a6929d0a2e18042fd857908121b046d74349861a13d41a48373892e04b21a4c55517090bf60188349169200c417e8ae903ea00540188b8718221e3c7b7849717a221f411782a7057240a434642fd802a00c45c382fd0ef62e3217ec6b903ea0bf400a8031170e125c5e881fb05564754553434983ea00c400a823f04df05445a141f583ea00c400a82eb0c5227a44f784f1092e0c3403c42418d721bdc3f183f683eb07d4018824118220dcc3c6878f1ed61bbc668834904dd0dd6154881a869330443c68f6b0a9207ec5a480bd154d09be2a48ae8848307d40188375048208fc137424180620d241b982410f850dd611f8b48848308bc608878f0a1a090435e4373847e27ba1a4cc110f1e1bbc3c68f6b0a9227bc6688ae883eb005427b8031170e27a45a1801500620d245c286b903ea2b8c3e182f9055a1ec458c82cd2222249a0fac31919a203b437692d703ea243a1a4c3190946431c64e8c2b04a62c641a48ae2868740ec3f98a0708990cc6076919085bf0bec8ba42778452048211dc54b0475097e27b80d6847712e433b40fb906e1e2c40340b38e021fb4315403181f602cc01886ad0a52097c39a40fb8166005407d823b09e2125c481851484770b9c27b823b061618b211dc769172103ee07d80b3002a372c11d8a5f09ee1e9207dc0fb07ba02ca11dc4f106e503ee07d80b30062005427b823b0e721cc413b423b89ee0c0c099833105be06ec192887911de06440b988310baa084c11d817e85bf0c2c4288ab2852b174400f425f9ede227a07dc5110165038650b851481bb12845b340b78d5a1754891912e8167037405980b72152005401880fb092e13c428a878f1ede0a5427884970a2a1e3c7b7878d1ed60c0409990ab04be0f3c20c81fb19aa30c405887bf0baa07042138215031a153c80e81d301c2025207dca3909ee3ff43ec87e11ed61cc4800827721e62c1206ec0b3016e03ec01880150d6a125c27885150f1e3dbc26f811d01ba10640858e4c81f702cc05b8031002a054426f84f701f619543c6878f1ed63dbc8008ffd14590a5696d8a2681670a5405b80b302a213c424b85150f1e3dbc018825f0832316c0fd82df2246175461842df8832150214ac0b70166054400a8a3909ee0b7a059c50d02ae02dc0188015016613c424b85150f1e3dbc14a88a301ba106496d8444852b1ad414a83358556127c31c91230b0e1734236429589e2125c28a878f1ede1e343ba8f6b052a17541f886150e36042c66a84730162103410a82991ca50a5627884970a2a1e3c7b78295083207ec4ba8434852b13c424b85150f1e3dbc38d40b389ee02cc14a88d701f50a563c688a31ed6249c4e240fb94aa05744f840b389ee1ad405982ab0c720fc41a1867f01f60dd2059c2770f1e))) (q (q (ReplayFast.packedGroup 6 0x178a1bac46f06e909862ea86ad0bc507a664291c510e6185428940d588760faa024c26103d100f6286823d005a012404a80d505fe06ec18e803d014e46bc5ed404980920252045cfe91856437c7c7825280932f1c8548151047a00b405e80490922128c250808b09be0f343db89e314060bd44148f6f06950f36153822f09220be4640859306964a8a045c0490942128c248823d005a02f404587b71392278c17a892706bb1be4414408b89d2128425184910eea10bc39e82fd106e2c4a024c4f7047a00b417c85150f1a1e3c7b78049045e137c15391ef190202644cc92bd0bee25648e480f7003a06347ae80571a65012611e802d0e3608f401680bd063a0d7427b85150f1e3dbc37792db05f214344e58b331462237c17b916b19762f7c6bd80e301ca03ac04481cf011616942fb85f9164e0ffc09c809906d62c543d58fdf083611741e68ef70f7e0cfc3868c81000a01244af435d89ee14543c687e51ed61e3c96d8319243647148228c8503620414086835d139104362bc8f6f1af617a4086435d89ee14543c687e5190a41142bc8f6b238a041490d81b106321e3c7b792db0c2e04344e189890b820bd495e85fd107904367b782f717be35ec08687290ab216541ae483d8fca3dac18c921b238a411464281b1020a15e4086835d0e511c6e35a871a906f1bec49348318182213a04cc1c1017e0f5404c8086904b00bc8d1481b845e24bc0018266902b05942f248078972467a3ffd1df0f1d1fee1b083c2801f472400747f1898e3aa23e5cef7237a37323ddc8f10f351e0e01b87ba8ed339242358f3c8b6306ec17f8c0e85830b043a845778a7214d432c402d805a07160fd807880ff071403f85e087b71ad42f3437f8872055a06acba502ad034e1808bb4805b034c03c87fb01aa00b41bf86b90f621e0c04a437f812a05441ed89fd004227c2016c4df005a0dfc2218095014e224a06ac0790ff6034c3b482f90f96035404a83db055a1ae43d882cd19021bec6fa8b930aee3b921edc3db0eea16c206ac0790ff6034c3b487cb05f2264c41289fd01aa27ec15686b9068e04744e281091c79035625180d48f970c7c35a84df0f6245343e5837f0eea02521bfc31509ee145486f878d01760dfa3e5c99311f20874761476982a21fea018c3db0061034e3b483db01a51da603c87fb002a05443b487f10b62128c25087cb00422de439e8a028fe30ab435c860f095a1a022d8c31509ee437c28a92db01761e343c78f6f0fe22c944e18b27119a03546bd888d257e17a42e185c70b611f2e3e589f48fe30be418d822f054e35dc64089f68f971cf45b54771843a2f3a06ac2f501a91da600a86b50e2714246dc86c38ed20ea20cdc6c3033503560d9831509ee145412990c718563fa4334878d0c32185c2e185ad0e521dc406a86c884e709cc10342018366087410042038e26080a3d9c021166d1e960108b5c8f070b3c1618e50899337d437d86ef114a2f3a1abc0890f0501e626483570f4a1ae403c8a73092e08fc96d8a79066a29a203cc357099201e43d284f702a2266c274873d08421ecc53647a586ae01e4264850d14ee1d643c787a502a21eac4cd47a586ae29dc26487590f1e1bbc3c68f6b09464b6c53484f710d611743d78a79063223ac61591c517e2185c083810514e202d420587bf02a2266c8b5842d01d61b3a264c35714d60c2c03c86291336132443e8a73014a1f2c24884a114da0d848d091070c16430430285b3003d13261ab8a6b061613dc4288a7686af0d5c3fd80950ffe13240a887f1092e1e923f8c4f70a2a4b6c3c687f11ed62a042a48a868993025435c82ad100e1244264480782a213dc35c82ad05f2145496d878f0fe22674402cc81059a1ec23ffc357005a1fea3d2c7a5134d1fc63c7878d055a0be418d822f06ea35dc4d6478386c2441c909905a86af1fec3c184a302a20be43f887ff09ee4b6c28a878d0f1e3dac3f286ef1ede0d5c543887117e247148228c85197645ac6bd8bdf00ee041c08285950c2e186401485fd0d951ffe40289ad063608bc15389110eb11fc6251809502a2143435a84df0ffe13dc28a84e90f1e1bbc7b787ab22d635ec810842f01c617dc3f883a88fff4b6c4ce4783812a05444d587ff02a226ac27b82f925b614543c18a84900b26743ee89ac8fff12442c98c068ff702545e390a88fe714ec1fd8d328fe30da422c47c18f1e1eae27486ef1ede45ac65d8d7b0f562f7a09cc4e922160d8409c91068b6313d428a878f1ede3fa417b86690d1a04342d847b38f1e128428a47ab8112038c2fb85a507fa441c43347a58922125c250859315311e6e0ac85e68f172e4c20d8b728f1313d427989f68eeb12442c984428edf12845b547698b6e179a0f9c4b9105107be7b7882883db18cc8f94147821207b40a381f303de3efa3b3c0a70b7621b23b0c30b1079192688d8d768c871924321875782b21a8a3a8c3151d191cde356871a8e5b13ac8be87b901361e1a0e4c229228a072437d471b8baa17922efcfd50bbd1c5673583fb1ae234ca381c20d1faa2eda379cdf50daf251437d46c7845206147318113234d1b062d28ed48d53169488e46a383ae3f7c1b488ac8c77195c31d4667858a1b1a32bc3b312ed017602e8fd71781195693983a31aa918ee6a88d5a8c6b010c1b6406580ca046a061c0090185) (ReplayFast.packedGroup 6 0x7dc77e40dd895a0d848608984816b00b4070823f004202540a880b515d62b3414d82eb1016128456b40b5812a02940a880e1062a204417880dd053610bc05a880b04ea1d8c24887330b4a0d4676a8ca0816b0c5400680b50f6612b425092bf04a619a430a81030b4a42fc7ef40dd82a208fc010809517222d2c0e280dd101503860168095001a0524070835115ee2bc439e836286a30bdc0068cd101da1bb437b85cb1ed61f8c24884a11bea20a45b640e182920254016800d01c226ec4fe870312920bc4255835c81c305240168095001a02941a880e115ee2bc414d83638b3e2b7a070c31509ee003417880e10ec6128492e85a50176441c5b6435182a202540068b57106e0a6e052835083cf13d4368403180f2003414d89ac802b0aac18d8648801b00f40a480310e6e005400684f706160bac42886cd15ea0f9c5624015801a00545678ad307ce079a0f7d2db157900c6006807903de052404a800d002a13dc01886ad117640f436683630eb628543af8ac086c7287c3af8aea806313dc0f783090292025400682eb0c52214436689b915ea2b1405284ed0a122f4c3e4864b0062177405d859f0ef20ff485e8add06c6135c1ea849107b7252c24441ef8292003400a8acf03de128c2478ad283df0c54006801521be02ec56641e7903a2af2018c85115dd00360f38095006207bc1ed86ad0e6e22ec00681c509ee0c2c09684a1153229143af8b6688870b9427b830b05a21d8c09681030b4a124485f83fc806307bc04a8031001b18dc28481330d0610bc7e884ad090a0f4c1ea8961001a02442c2927b176900c60f7801507b61ab439b8030878b0fb47da4351a00e0f541a841ef90220bc40f381ef078a0c2c04a80a505e213b43b185a509ee04b424883fd09ae142416881030912191c32086a2878b14240998095002a1a0c7e883d5078a2a4c1f38b09124e4b6c37d849109423dbc4148b3c878b2d3c2cf8351167907be40882f1078a13dc2a180950a2a124422190e703de1cd21e2c01502922d521a8d1b709560d84261862d078a024219bc4150f7209720f3c0152151074e40889f481f713dc5c885150e7a1dba00ac151002a079c2b3803d0d6a0c7c27b809502920cd439b88bb0f363694317914d06a216fc07d8079143e1dc457540fb81f6269c19b899281f703ec507893d1501005601e86b50a1a00544b281d3012a05244da8af50f821d620e9c6b50baa41dc27783f10c2a259404a81490bc616dc2d9891f03a6203c4e241d3901e32745954015802a02540a480790d6a1c4c18a8af514122baa00ac6b50292074c00a89a713f62f944f841d3812a052435a871303a61b5c46c44f18f7618148d043df8dde1dfa00ad0210d8600521eec0c90001081660590890c0a205207dc0fb01ae28b207dc1b302da087472a8185040a2c82018c031168622ec51c80fb13a633443768f6b0cbd03ee54780a5062a197c37d922d045203ec5824357858a4ada179ca230e1a0bcc94f92b901c60d5a144c2890bcd0ae618a86c6842f0d9484341fb82b2178a0e2c0a5242e0d8425c90070ff6016c49f90728293025424b83db007a0f7c0e280a502a20f7408592db10fa07ec0a48abd060a01e405885d50d2a085a0e2c3db07be0ae439b81c485730f741ed849709e214543c78f6f08ba0f7c01e80950a1a21f40fd82b900f21a3c2ea85a50bc61ad43d589ae87bf0f6c01e849709e214543c68f6b07be05441ee854915a90f7e1ed849709e214543c78f6f0dde1e347b5803d012a11743bd83dd047e2b544dd86b905ee32ec6bd8bdf19aa22ec04485f70b4a02c45128827019a07441ef477b87b6125c27885150f1e00f404a845d0a1a1eac4dd918113710f7e652800087b7125c27882f107be14543c78f6f0d1e16943cc83db05e2125c27885150f1e3dbc34785a50ef60f7c0a88bb303f63e7454943db87be0bc424b84f10a2a1e3c7b7868f0b4a0f6c85447998d5a179a1efc2f1047a125c04a84f10ef614543c78f6f0d1e16941ef80a502a208fc423822502d22ecc51f81f30eea1e62112c49709e214543cb86db04ea0892423cbb316b91e664238bb687bf0bc424b84f10a2a1e3c7b7868f0b4a1e347b5877b05360f7c3cc87a58d72179a3ccc54914050f7e14d823f07bd18e6316921687bf2ecc4ec40fb8d5a448c1ef863901f6173476a854b1c1a0562216c6751cf902e649c8a95061e2c2a05ac7a5169d005e00b840b017202d43b586cf08d217b421644f9a58a1e647cd404d8b76013442080a70f291136274844c893313e424c48578642428a427c50117c100ce01991c284030c3c10041618a720582420c7671b4916c618588408a7f027c2d8444589ee1112213c4f7084d03ee29f80fa8acf14d42b3484b80f229d2016c23d0059051618184eb0289202e184880a85a70b2c16947ff908e08323dec2c72435187e30f8d8d039e35f230fceaf0c3e3be22e5c4f70ffe1452176c2ed02da3eca2cbcffd23de1f621e8c5970b960f443de432f86160b9c1978ffb0f6e1cca420c319062a2a5241ec6ed0dde1edc95647b38f662a2241bca95167e167c5a847b79ed61f944714775967e106c5a8470d95de106c56e4703935a27dc4f2859f862a02ec20d859e8cbf197c54746f986460a922fec16d0e05144e7168ef308c63bb2237ce4b1ea6118c7a043cda372)) (q (ReplayFast.packedGroup 6 0x3a632385d881bb021c31640658866019206dc6850d0e007a053c1850226387a04dc2c3087d025662581cd039e35d2048cebb20f63b6a03dc4fb061a05bc0ae8f6b0fca47145f88c85208a189c234876b00f6102c1e8408b89b63e2201ec63b0cae0edc9494031801a28ec0b68ad0805b00342a08a90802b2e5c006c03d005a024404a873d09d200540068031095a10843f486fb03d100c600a8095005a003427a82f701f6026c01881eb011620f409d8cbb01d6039400b878d0fb2145c3ac82f28117003418c802d0122025439e801505ee00c456b8aef0942223c33485cb1582169407188b1011606342264091805a003427a82f7002a025407d809b029200c40f588a9143e2bac41e80a7027632ec57a80eb01ca005c3c687d90a2a07cc2508ad8801b00b417b8015012a03ec04d81490062003457b8a2509ee2bc4274873d15be128420d85150b964b643c780e30bee1bbc7b78fad19762f7c6528914805b00c40168015012a05244da89b3100200344dd8091135e026c4c380a713721ae406d84a109e226c206dc02d006202444d7800d137620040a48015012a26cc04d8987014e26e435c82f5063213d441d8514814f0bd418c84f509461d644758c2b04a6437c334878d0b8a170430b8105081616b43b987190ed5026e0538842812300c40168015012a26cc00689bb009a07144c340438f8a35ea018c0150122124404a80310b26010c27a84a119a21bb43778f6b0fca1e3c28b81e902921edc5b34043812a00c404884910b2613a40a4802d002a003495184a119a203b45b986ed0dde44542178f6b0f1e17dc5b6917d08a21c1c27980430a2e040406d8629124e23843ba92ed064219ea018c095012212440168015001a00c424b84a1013627944ef84f5085e02d44e688890d72263410280e310820c640b68e7d1d16072415589be8137024404a8015092e00c41788099092200b41b088290c720f0c3f184330db646d496f80db0c1618140b287bb0ab6178435c85b302b2059c1c0809b2416274a05ac2f1067100c61788095092200b405a84f50946128401889e310521f6406e87e0816b0034600409b805a00344e589d90452226c172849709421cd44fe80b513c90246048809b01d2043407883191fd216fc17886690b4a2462086d2db005a079c4e440f189ee00b4086851481d313dc00a81eb05de172c28a80f101d21e343c7801707bd04363c687971ed61b6c49392151379024604d84f50122043200bc7e51ed60c645f891c5208a32140af8016821b005407d809b09ea043415591ef0f1a1452086c09b005a13d40a48031063209c47f48c2b21be094c2bc840b020a1efc2f6872b03ce486207dc02d2151026e04d82ef01da172a04dc095005a003427482f1029227f43c486d10a2a280c3c787911ede1bac34685f7234245f409889e48123157c28a402d802a00340a6803d005a024404d84970946128407d8169021a04b414d8ad7038b088c197412d95b2071457a410d943e0a6c50c40fb95ee0a6c56f409b81220c2c3b2809182a200b401e800d029a02440a8802d007a003456a84f5029a029400a85150f1a3dac3f2809b207a19a42d28149220e2b3c76a842f12ae074a04dc151001a0534276833703dd024624b84a1159e0a6c564402d805a0b94006814d002a13dc18590e724ba1ccc058809b014a033407d881f00b202445da82c30f7903ee006814d014a00b417284f70d9a0c2c5d984ed01f60a6c09684a125464bb422140fb801a053401682e521ce1ce4398830b176613dc27c8517173e07143c5402d82a200b2070c33f1cf902d638f91b724524682016c2f1016a00340a6801501f6124424b84a1013203840e28b39005a169434787d91ed6255c4938afe805b10bc05284ed0ef20ff476a836907a632841dd87d912c200b434640fb801a053417880b509ea1454334878d0f1e16947b587e51ede1a342fb80a502921de48838fdf1daa0da426b83d301f604340e9c015124e47144398c85160a040c826918a821b00540b18e0d086a21ca07dc00d0a1a1af416b40e1801a053425184a124b20a6c59e40b582a200f400a800d029a05a451f80a502922d5c14d87750bf901e625c867c8063079c4fa402d8bee1e1a00ac09509ee005403c802d06320bc443e803119a203b441e85cb1552128439e8a9680630054016831910fa01e440884f7006226ac4d389a5016a267c13a87330e7203763db9266816b025425689a5001a1ae406e89a10942106c7aa4031812a005401684e900f213dc0a880a500620a6c05a827517fe110a05ac42f00f2204417884f715262a2425684a10cd214542d283510f1900c60a88015005a0c6443e807910220bc404a8a8f1566071454c84a1116900b600a8079012a0034178802d135a00c40768ab50b961cf4472402d801a005403c84f7012a05442d88a95044a04b455a84a105362a7a00ac4f7005a025418a80e1004202d417b823f002a2bac39e8ad70942172c7f4851525b64afc86f80e50f1a1e3c0fe810c802b038405a84f7047e18a417b8021062a025466880ed193a1bb437792d70b963dac3f2878f021212442508bf1208a03ec2c98b0d03fa00543d940b581c200840168095016a26cc0e982f103ee2744644880b03e612844ee41f7847e00844f884ad012a0c5400686b901ba27742508fe921be) (ReplayFast.packedGroup 6 0x21a01bc08723ae009e19c8497087e154c6644003806a0c840a88003106605541a082c5053e040c14e820f004e1754043803723ae05f2043c3db094207247e4831918e9012604a91aa806f00dc0bc402781320c840018341058a0a74107818f053e0b2c16481551066070400580350b9e175442084e908da012404380cd0e0a0e5c05091b701be0d8449192e1035234a41068e7f004e37ba0d4c2d9035207346a581c90c36145a043c099041e0704005808700e6252c0c5c1ab07b9021e06590d900ea00e4043818a80930c8401a81c10016000c1a082c5053a083c420820b21b201240c540a18e0a02841cb894b01be142c25e83c484170c8401a81c10016000c1a082c5053a083c27488410baa026414f82cb059205543dd83610862082a013c0270a9d082e2f3820b019a0f2c1e384791245082e0c58073129641f40244087835635d46d98e81195639fa024cedb0c163722006c9310472046a001c1c100160cf4001400b86423a52001c15502a200d4001800b0092021c0be85dd0416083c35c803710b2062c0398739001a3e141ef4037a07200dc06642119dbe06ac0d78e87006e3522105c321038208440648d328383082c1c640878006002c03cc5dd0899012603485dd1f15000e1908151006a000c16a8237046a007434f8099042220fc024807900d229fa03cc15502f205f42ee885900ea1ce41ed8f8500f20f7a024c1550b3a09fc0f08859019601d404384d1009205f6250833902ba125a024c59d10b21ad40aa85bf0d72306c1ee804917ea042c27c8f8509e501260b681c88007017c0aa85bf0642054401a829d053e083c1058103206e0b8447686830006216c07f82430092032c42c40ff97ea10fa024c5f704fe13641ed91d3094100d619084d505f208bc15387c3052600d43d3818d0092082c0e0826310b2032c0bd905f11da18444264049806a1e9c0c780ff0a9900d60be82990eb205f40c6829301c61f0c0a882a705f21354190820b038217dc13185ef04fe21640b280cb006a0d7c02484d9222a0f6a0e0c18d045e099c5f3881a82fb0a4c3e182a7045e0be426a832122ce0d3c2d081c10f4600bc133869d0d72193c29c817c83830c848b38d33019200d410881c11295168611782a7052603fc1a7c5830c9a46b48154293854e0be426a832105260d3c17c822f05260a9c13485ef231a099419087e707de1cf441891f6869f08bc326858b104a459a149c2f9054e168413287a70a9a06340c7834f0526082c07fc22f054e46b417c83210c1208bc15391ad0642155481580ff12951d6611782a7235a0be419085551282063c39e823112a51cf611783210c1309942d08269231a0d3c30487e68e73032c04a92e88e63177c75b8dc308120832208c32108211cae2da85dd148110961f087d3206a109218bc72b044a0c5c0f9472b861a0c240e94713829a071430e855e8e1b071409683130e520bec88f4707887e23d40fe40178a06005a381cb39139a13f408592d68def0ecc32a4495844a08fc2d682eb0929195632a83b924e51b8615d81850af11b5e05d899e84df0bfc137426d84da08bc15a442b90263c3a1f4c3e90856237216dc2db0ed91b4607181888d8f0ba48844651861a44ca0a3c1470dad1266399842f0952328223fc47f0ca213821bac2a9045e1ccc1ba873487b70f6c24c8155131512663688997093226648c0899307b612a4363449987b61acc1ed86c70da212a44cb89910932264a36bc1092499126618583db02164ac437e87011f461fb47498999096a263424c86150c4231bc4c446d18d8e12dc1ed46c78d86262c18583db05d6442419689930e6614142178ca10ffa2662361c15507b50b661ef816d0885099616c800304c91a1e11480ed04891a1605d85ac8cf7158c2f3466982ba0f7a04fc2ff05c2255445b809f0cad197e11281850ab5195e162913e8c930c2c602463b8a02052a31cc021065d18de00a8df503a518a61128df505ad153e1d68628801b00342a74453801a114a265c00d099518a60068bea8c4f003487f4617801a48ba305c00d0dc117b60068b288bb3003450845cb801a221a20fc00d083d16de0068b7c8b6700345c44425801a1092211c00d0845129e00684a68b5b0034541459f801a271a2c2c00d158515e60068b1a8abf0034588455b801a2c1a2a1c00d165d15060068b308a2f003452e4515801a2e3a286c00d16dd13e600689f889ef00345c144f5801a2d4a279c00d173513c60068b9c89db003447f44c3801a2d1225cc00d167512ae0068b588947003445744a1801a288224bc00d15c911a60068af288a300345684443801a2be221fc00d15f510d60068a2e8843003452b441b801a293a205c00d14750f7e0068a6287b700344ca43d1801a27521c0c00d14010d8e00689e086bb00344154351801a27aa19cc00d136d0cde00689fe865f00344f942f3801a2c8a16bc00d16990aee0068aa284a700344d44241801a2ac211fc00d155508960068a90840b003455b41fd801a2bb20fbc00d172907ce0068b5a83df00345c541e7801a2e820e9c00d157107260068a64838b00345bb416f801a2da20b3c00d124105360068b748293003456d4131801a2a6a096c00d148d044e18c85030e161fa437d8c8502961854120410d8a060c2c08491bf20020aec8d340fba56227f2078c64b07b5)))) (q (q (q (ReplayFast.packedGroup 6 0x1c340f080b7036236a4098416f84fe0764377816f19a205220b7cf6f0dde059c13f81d905f245ac5ef80e302de01ec156880482df09fc0b387c3033604240ec865b0fba0acc0e28519204204c42df83a902de13240ba812c82cf09fc0ec86b90d6a01ec0e28f850292059c3778f6f22d635ec07185f712b21f740cd416784fe076435c807b1f0a052435a81c50fba059a0f4c1e920010ace08e84bd08a6393a13fc153029a054425c41678696066a0a6c27f029a0b8c0a982eb03b2059c0a682b306161c2c5d3427f84fe0b8e0a6815303b21acc18588bc85b316d42e685e284ff09fc0b38221153d09fe0a687f702ce0acc0a6827f0e5e07620b3c16705d60c341968735029a054c38581d884ff054c0a64167829a054c0ec816705d607641868bed237e066c294910905b1059e03d91811236041a0a6c2eb02ce0c2c13f814d038a0bac1f3813117b205ba13fc19b05d61b340f4c50102dd0536175814d02cf4424286414d829a05bc010813105d60c3419687331ed61f9425681e8829b0bac8df819b061a059c03d8107065a07643998957026200840b7407b829a09fc1718b6b00f62de40108a9d00f62de419e8b3d029a054c0ec877703763e4c161921b12110cf60aa814c80f70cf40ec807b05c72924171815d16c501ee0a68155167a0c2c17b86b306820d3c621922304b601ec7b78bdf0dde05345b187ad251e120c1f286e525c90d3e61d8b3c86832cf45f68adc85c7053403d8155167901ee0a6833d03b201ec5bc87fd067a076417482e2867b054c0a6407b829a044c5b88b6b00422a7403d804d14910b8e8848b7085b30dd456c4171858a0b0c0b842c789c612dc14c8c6085672dcc15981d9058e1b1c59f42c782aa0712159c1530389041e175830d065a1ccc3f290450a063dac7c482d10e6a3dbc377916b17be35ec65d85590bf200a40ce8107020a01dc30c85950d950a6626392e285271414311427f82a60762133c63d0ba6063c2c741d986c607640aa89cc83b3099c1b1850503b22794175849921cd099e5d489de83b30d8c3598ba90fde277a0cdc19b15fe0bac2af8153137e076438b8b0e83b3066c5d48afe833705542af410d879e213a031c28d00c604343a34119861a496a040c0810bc104360ec819b211e0a340318183201216342c5800d0206046406f848509de14140e2855f0c2e400437e872704fa09e4389822902920ab408684b883b3423c146806303b2465c3718267119e1314269915f20863ef41518bdd04fe0a4c63082b485270c7488b8361217109fe15984550ce223c2133c42f211d066e847828d00c614240cd80e90e8d066e28480630336037c08c4263818e407211cc30b0496081417885cb17da2ecc129824121ce18fc39987350db612b47b587e51ede08fc280814b02060414614904b03a61a642e285c104720aec05282628473227489e85eb0471098e11f87b7047a22cc2fe85d8849709244bd8224849305447c28252848737d417942398e3218043b942379d12026a11ac6fb221905d62dc81750c2237c2108c06120f9027e3c0809e841f140c168420b824a0b42104c501065d07ee7b783f68383167c0c2825283530bac17a840a82fb05f422882e9067105f617282ef07a104e62cf83370c3a0e02042c08505c102867cf8248812b10fc3ee8442806b0c4439481b11921009e16a902c801b195437b83b7073e355a001c1550006185401a871b02a20254319863d0c7e1ae4464800d087e11a425084450632042c2a480270e0246140fd400d812a000c31f863d068e0b1c0058391055623240a8871b006a028431f8445001a072442984f0801b18fc30a831901da334496a86ed0a2e14547b587e5001a05b45f8869b081a3a02050c6b90556232431f861507020f6c27c8503063205b408585490e021fb434d85bf11b6177c14c8e10812b054438d80030c2a00d404a8339088610fc64287e91ede02848f680368143054401a83390006185438d843f190a1fa47b78bdf0b4a35ec2fb86ef05ee04e42c88148812b054438d80030c2a02541c081e701423e1a04ac035012a1d9c42082f102a2000c30a8c850fd21fac38f8f6f0da605f4361833702da17fc125820d0d16199407183b30b4a1244406836282fb000c30a85a9190902560a8871b0006185404a835103de26042d9409582a21c6c0be80951f360cdc8f681e682fb054438d80030c2a02863ec87e10fca0ccc6428cd1070102567fe8f9b07bd00de2508ffd092d00360e38fd51afe40e40bc82111aca073c6fb400382aa00dc0068003006a07ac19f91eb012900ce065803311d1025617b868f225a06243ec80ed01d6039400b843e806f000c19f83f0801b0554001800d02a20fc41c0803502a20ce419082ab066e00dc1ed816d0bfe0bc4197809501420d442d788d5102e1fa437d85bf10e6082439840a182da210410687b70fb202668f5900c812b221419c403783762212006c33f000705540a880030d721ad4006803707020cdc17891ef0bfe1f64346403780061ae435a800d02aa00dc043cf8503cd00de00186b5001a47bc61a400d82aa054401a8339087e47b48f784a102fa1bb43ec863110824ae48ca8bde800705540018857031e06341908151006a20cc35283410bbe0b14171829f0206178c2d2803703f600342fb8087087e44848e24087a3ae) (ReplayFast.packedGroup 6 0x11bc3b4846508c239120ffcbad0d6e154433f891d11720eda01fc67b007d049e1fa803c8247048c1a083991bb5048e6f083951bb9047e125820482233a9409e4067840a0924425405380a6349c0888e0f00ce049c739407b80f60dea088ce6b00a6019c0318d3080a7019c7398111023e07fc1de8e6f0aea39ac128812300a6383a091c251022207fc1de8e6f0aea047c1068067024639ca128c2511cd607fc0338e730cc6198473c8e7b089e0a446f681251c1d094608881ff077a39bc2ba811f00ce39cc143874f0efa0ebc735865b1cfa0cfc15a4123824614b2029c0631caa014c1be812382461d3a0ffc0671ce607fc19d86631cf239f43308e7b1cd6094470781251bda196c84b433b9cde0cec2be85811cf639548598e6a867739bc0658e6d041a35cc1f0802b02220a1c3a5874106b10a1e08f820d02220ddc20380c91b6107fe736811f041a04440338e730192032c6d88d7307c2013c73783ff0e8a048e3be83ae809f013c203839306f1047e22e83dc8223083403383411ce503860338e7308c6383c73b845d025212746f6811f01b2395468a8db1042a10340ff8aac818b0a6435f407ba0260ec2033c7d500f6031473783bf1a4e03842468c551a6206c4088907b1cd61b8c7078067019a000c0ab813f082d019e83d811100ce033c14385e50cea0cec35e83e707210316070836f027a0f74070836f027a1174736820d018a36c40278ce5019635ca062c07b08ba15d40628d730fa6339439f80530e9239541bb80cf080a39da070ce6b085a01ec1e08d27089237b40918e0f01c20ad41468d3080f7108c693839d1cde107c2118d2700f6103a211c20d07460e5473687091cdd107e6b08e0e8727404c1c94417824637b2207c1231cda11246f643ff877a1f4c73643f78836054c1ed850f08360ffc52987f707ee282a1ffc41b0ff2303439a870b14990fde1848bd914950fa633c857721f9077e3ed81df1e1611ac78e41df88c610aa00dc22f05fe46bc0dd853f0f2a0c8400d81de84d30ab435c87b104d21e942da82cd224e0f1e340867f076e179216fc68505e509a624886b905f61ec40aa8151060a0b3415682df119202f430784ad04d2189c07183e922d61bb47b591c5078d0fa692884f887a31ae45d684bb0aa2179c2cc83b709810f2e25584f51d2607ca17ac2f705ea0f6a1e4c1c902ba07ba1e3c4f124ae074a1e2c7610a290ee63b0824080473a9c0118330876f17bc2fd40238b06008a1bac2cf23f2026a10dc4e30435059e3ff861f06ea059a1dac2ff03c90b0e34f8802846f0b3c16182368767225c1a081a087270e4c20f43b18726108a1acc39306b10d6e1c9835a875f0e4c253437d87260df21bdc39306f50dde1c9837686f30e4c1bc407b876201ea1d6c3af00f50eae20b807a874f129403d43a5875a01ea1d1c3ab00f50e861da807a873f126c03d439d874e01ea1cdc3a500f50e661d1807a872f0e8403d4395873e01ea1bac39d00f50dc61cd807a86c70e6403d435f872a01ea1a8c3b900f50d3e1db807a86830ecc03d433d8b2201ea19ac6b106690b6e16e82da81e3142407842c18a020b02177c3ab084902e676980b882c3151c0b0426585960992074c50901d1086618c821885cb036c4b142e3a01600f2105c503041625ba009c0130bad0b1e08b80c1031a104211cc23910950afe886823e8567088c11085d8827312a40064049838e144402440958272025413fc1e71f0a10fa04ac503012a150c7c28584812b035c04a41398b3e0ce409c88bf070108d60dd82fb063a0b820f4c5a309c1078608a823083b311f424083ea839b1f3409e41c58d3e08520d8c58d0279066e2078440807b00f41e5807a82eb189c716417386e201ea0b7d07d0bc105ae6a18e35024637ea0b3c55d02ce35e40e68d9882cf072c0e78e9a829b3e140fe40a183ea028491c873a829310d40ae8578828f120c09e406f80de01ea006c3c9001a01ea09ec3c707d201ea09dc473097e11c2098c22906160b940a3412d89d20bdc3778f6f05fa04f45ef84d70d5101ee0a6827f03b204b425c8149167e01ec59c81310f92066c59b870b046904c60a6812d097205243598b3e80f705340968b3702922cfc25c807b0276117413f81d90a0e04c45448df5062a0a1435986fb0e062b243d486ef01c6173466482bf02ea28ca098c14d025a052459f87f7097101ee0cd816700f60c4409841678336188424e814d025a09fc0ec810f03ea2b2409d8149167e398c37d86fd0dde1c9c6648a3302e612c4544413b829a04b459a84b902922cfc28381670df61bf4393813b00f61abc61e413b829a04b413f81d905ee1bbc09d80e3027a02247b784b909ca052459f8bdf1af616942fb83ff06d21acc3fb8a8907fa0f4c15f819b0c42043c2584167829a04b459b84b902922cfc3fb8df5151105260a6812d097209fc0ec814902262ce20a4c149230201ea0a4c12d029a0c6425c86b702621fbc59c413188ba09fc0ec814d025a12e435b870325aa038c1638ac8825b05540b3816f0df604b43e181e9033504b60b3827f03b205240768cd11f0a062437686f100f61694390812d0262066c155827f03b2052407692ef038e37fc6bf8e8a8263052413f81d919a21bb47c2807b01da06242d286f10e4224f4096c27f03b20bbc09688c905f6066c114868702d6)) (q (ReplayFast.packedGroup 6 0x204284813305d60cb439a8f6f085e1a0c80e82b11dba3b8c6c391430bc2169480782ef0cba3b641f585b281030c9c048801502521a843238641085e1424341813309d6020407e8d17027e05043ab808481030c9c048801509d604a42178081203a0bb47708edd0ad211ec23b8e291db610140694081864e024400a850902661a0c21784eb01021382094c42f0a121a0c77287c919660bb40ab80cb027e050c0528d411bf2138409491650dba3bf48378bf881e70bac08f821f0612108205ac2eb061a434a048c3270d260bac1868091006d005600a894703a60bac1858043065a1ccc7b5808b016202d412e8156816b0c2c175832d0e6a3dbc0e481ef0446055c5e3825b06d102460588bb1011500de26d82eb2362024401b8157008616fc05a8345047d02d601084390471024626d82eb0d7a20d201bc15705d6010c26d91b10b7e00dc35e85e4806f0c8418582eb065a1ccc90d87351ede136c17591b10b7e097404882eb04320aa405a80368123029434a404381e6156c0f9804322b613d2021c14f01e607cc27f80ab0ab613b40488617028a01bc3ee914517ea48fc25586fb0e0217142e080e31ede1fb434b862502fe00d406b804317bd05fe38f918909d6114420a917d049e102c2fb8ce8828b03cc0f9814f02fe0a542df84ff0ab6185c0ab87dd228a12ac37d870109663dbc3f685e10d2e169430a829b09863ff4347868908160bc42fb80a310f2114433e8259028905fe07980ab17ea07ca079c0f3045a0bac0a7912511e905d68868434829f05fc16b40f383e60df42a040ab8212156a048c0ab20f6185c079855b05ae07cc0488109056a13fc0e28175080a101c0a7904482eb3bdc716867500c503ce055907b0c2e0bac0bf8091056a0cac39987e5038a03cc77b86750cda018c2458174838b3bc433a866d00c6122c3138e2a81e7101420186990d9a1502048c1831dba03cc048417f85d60c72079c405080e3b840678dc881a7042417940ab82ae02ac76e824b1d76034c2ad865f021238a482181c501e621e4477817e838b156c0848e2923120472079c1790062014a069c2eb0c2e0ca439982eb063a0cbc3db85408157055c1578ba5055e055c0558bc7067102ae0d4855b03e600b4205810906b22fd415d85bf0156034c07981c4872f19ec9404393819200f219cc3390a8210d408c85788713189c1c44339835246fc19c81ef83923ff40f74391886a3ff42bc438183760c1c005878086fb0bac197437b85ae0eac2614377884216bc2db412d865a04b439a43718f7610c4403436f9d0a179a056c5bb112202b443043699b4a014a080d2b10a9207ca01dc9db0202010401d865686a30e5478542538bc210442ed420984120d041a88bc4841308245e441b5836a094a1afce4708ca3d3a1aec8b9078d0c261848bd886b33ff419c855b0232150219cc7e30db61f647b59141228a07ca15dc1a909860cbc2bc42018b6e0aec20d80bb1bea1bfc3888200866f054401a432f89b61b3218ec01505ae46fc179430f844616bc26142ed82ae407415842058b5a08143ee81d285cf16b4425924f03a506fe0df816307190ae617980210a810ace3838450852b07cc16b85c9044909e60e991d90b59047e08f884a82df05bc09e4277a1560c040ab427385b207a614a85e4810b02140f4426d82c60a9212dc1c902da10fa129c3591e6909161d38dc4833f067c51a422b82122c12108c5e5042204f210bc6d713a1061e29a818700223f2a105c26d056d08261a78cfa83730bac36c41b78a6a085a0dac1b506be0e5c6a941b59ab20e947954085810a13820cfc3f714a1061e29b836907b104ee17482e707b50486174820a81df000c0ab40e79ed6022a070c2b3044a087420540b782ba1762022cba90a2d00d60ab822b0b3e02dc0908253062200d419c82f90212039c19b87dd070203bc373818720021bf438087271f461fb42ea91750a321ad496584f9023a1854929849d04fa038c097813b030608c40d1819f01c2085434f825b008a031c82d8370830f13bc48640ef86223dac104814a81cf04841298035017a0ce201ac32f0a0208ac2cf82290242094c188831d016e0bd41ed835d0212203c80080350df61bf438e86d50e4e06dc0da82790afe08a40b682ed030e091424980ef01ce1b3a090c22b0b3e048419c8229016e0f6c187922d0df60dda090c121066e20bc05b83db036608ac2cf830f05ea0c7c1c091450df61bfc36a8711065e02ec2e482732305048632d8120816f08ac2cf80b7066e1f741c082770372094a13bc0b7024308ac09040b784d208ac19c80b704a60ae41c0859f06de451474f8276857302dc12983390456167c24782b909f102de1bd80b707010dee115859f06220dbc18e83390452451437e872704f2060c8a443779bea0cba115c22b06ee0cda115c31b0d721ec419c88c907b60aac0018253038305b410e871482430c5419b859f06de1f741c086b5065e02ec6fa86ff0dfa1c44393859f03d60704258822b02410dde00182530c720e0435a84df065e0ce46fa85ff0df63dbc04c4371866e000c2cf8eb107021ad428c83f10baa0f32121c2430b590dbe084859e829b07dc0a6832e86b335741b88f42867712ec5e64251843a0942148c405080e374a143ce3108c63bc2128c16d00a5092e35e8ee480f715ec202807a8493) (ReplayFast.packedGroup 6 0x166404a85d30476001401380910bba166404a85d304be07b400f867b027a400c0648410812b001431f866f02c619ec2b28589076502460138005012219b42f2409181220854190821305aa001401382a5012a179433a8671071e0fbc2b18392812b085406082132126046c06f82d5000a179433a8671001a17d480190db07dd024610a80c10642084c16e82d51f2e0014013863d04ce011c29985e50ce202445e5902b1f99024600285e50cea169401281d90725009e00280270c7a174c42b4027800a0c8404a8091004e18fc42b4027800a0c8404a80910bca084c42b802707de19ac86d40958c664872048c1650aca14ea013c25f064200142f28213042a215c013866b20060032046c2eb041d021e3078004810b17dc34887d90fc23dac1998cd1010310fc8a2858480ff07b40024079802a208c01b406d83e6127c27a405d80ba019e0168037806e0052024cc5303c9010671b83411c7100a610e80a6802f34b40d18e60800b005c02086b50bca010400280170baa019c35a8029006a05346fa81fb0df5001600b80410d6a179402486fb002e00142ea8243002e175402486fb057e010400b85d500921c9437d86b502120c7c800875109de132c3da86a68093005c02086b5005200d400286ef1ede32ec5ef80890b4a178c2df85d50ba23a74024806d182e0ea4313811d0826389c3d686e080db00d47b78bdf07220ddc10087ad021a02da024cf6f17be16946bd85f70dde32ec04487ab02c21a8a020c1570053001402081510ab600a45d28bc70816130c7fe87d91ed6400428082d68053054402084510082001400b81510ab608a417880ab062212ac2758f9b1d421f6407187230e521054611827b081613d430a81b30a12076c1124017800a010c19b8005002e15040f380290df6169a014c0431ede3e1c5ef843f0b4a00a40e48081079100a6621833f0bcd005e0028017012a00140a88042802f00140218337000a0bdc024806d00fe02043f486fb00f241148e281eb0b7e17842d28189225a2f7c0688029002e1f62040c6ef1ede32ec5ef80890b4a075c45281d10802014a03fc3df0fba10d203cc6fb17e2451416f406d800a012402185bb0bce0cfc62187e9208a16fc0e14049808601248f68205057200843ee81f6809305243ee86690b6501162e385c30c050016002804902a200d415382f9045e32041a58005009208bc17c8151006a0a9c0228c810df6000c31b404980da00d40248045010e01b40408004809301b4002800300ce0114024843e80db0544002c045000a010425586bd0816055c03687d91ffa130c5e384510bfe0262036c157008201140f983190fca0f2c4ab802c808b011400280410352102c0ab84ab00da089418a81b300fe11442ff80850b7e0b5c31480bb06e61bec37f86fd044e3dbc38886eb195e081c2618183014a190c37c808d09ea1f2408b811500f10236081845d093a017420e408582ae0c8c5e984f524ae1bec7b78caf0986029432180850d5501fe0ab8133203a01fc13b406d82ae0c8c2ea855500da11441178263203a085404e87d7031a106400e406d87ce13d420581570bfe01b465784c3014a190c0ed80858d824032036c23d021613f40d487d90fbe3dac390814b057a00c412340458f5e054401a84df0006019c0028315012230fc96a86fb09421bbc66487ab092d00161388045010a000c35a815109be1ebc17d8067117600d417b8315012230fc142810b0df6125c0fe82c10dde10a465d8089011a110c61f86fd0dd6128c37d810b093a494c07580e5025e01ac0368005019a1b2406186d506de4882048c4690de61452042c045008212ac0ab8191174a028c275811f082a0c54071925309ea14245e9842f0ba21cac07880d3071e1a8a022c045174a055c0228ba5006a075437d80030eaa18da022c04502a200d413f81510103000c033804980420532022c041095611447c28035032200b2020c08105d60c9c0488015015a0c942ea804108ce0124042804517763ff2042d10909ed01262758fb70f721052020c08105d6010401a87ab18750106056808105d60c9c0488015014a2f1c0b480fd01e6190c873811d056203a487487331ad640cc7b580850092072c7088181194a010482d40f3864e024400a8081015a03f417580f303b503f65e380a50baa040c313864301ea05c45da40ad810202b2079c4ef05a103a6313811d056238a2056c2eb06160cb43998f6b084e44247c4851501760902040c2eb064e024400a8509061610bc19687330e6a3dac7b7808108ce13ac07480ad246e169407080f181460c0c16d81e4815b2f1c05680f281d314241f380e903b6190449d80f1014a1d5a078c0851ffa0e4488685b6810b05d4210408181020c9c048801502520bac185832d0e661c3c21785090d06055c1918bd307ce192c09984eb0b7e17342e885dd09c2021480e811f01e21a8c1ec8083056e00446e48809032e1ca40fc8eba81e30e3c2fb8eb481a713ac2178779215e0dac22380f081030c9c0ab83270122005404085d5092a1744175830b065a1cd47b7842f0a121a0c09984eb09c2021480e82b11dba361c8a182ef1db2034c1b0834f072a34ec7568eda81a715e40988496810b029436e408185d60c2c19687351ede1ccc7b58467010202940518391221a0ddc91b4081864e024400a830b08ce))) (q (q (ReplayFast.packedGroup 6 0x554000401582a60002008c5230001003e72083631c89001689b85dd0f9d000e00085230019000600180c7001e055c0088001000a030c00b86ad005218bc5d28605002a397200bc00f00020c5c00b82eb1f82000c05880e6802f003c000802c8007000c008800f18ad000e00780050022010c00185e50b7e00a40008079005900561b786568007005c00a8011000a010c01485e10b4a00dc0018031000208e41108648802b16fc00b8001001e00140088043005200c4001806d002a08e4175822103720f1200bc03100220004002863f004e16fc2ee8e83002e19d401a803b022e24aa01dc031000a18fc008803b05aa0b3c0de82a5022a252c034852a807700440078048806b00440018005008600a4018806b0cce0c0c08180350dd203fa00bc2a1071a045c08a806903ca026c00b4027800600c4002863f0022009c2f091f100760c0c051834d06ea195c0de829f0152252a013c011000200140218029001e19d42f0819304ae0e1c60a8026808701fc018403b801e055a018c0030022003c00280430d5a0b6448e829700521814157867880531ab448e82728007004400780050006010c35682d9123a0a5c11981e88007004417f8005045e0aa48938029000606fc01d81ed006100ee002800121e60aa4007863d00ba0a82018c011001e095c0244003800601c4002800121e61e7c2f085a500222e940184037801e000414a806c806300040078317006a15bc01640038052004400282a909ce43cc117912705fe0044007800500ea016402a805b037e394401b80028053004400282a909ce00a403a82a300b2116a014c0050c7e12cc2f8402780ea030c033401180220014007802706fe010a013c011001e000407080050d5a123c1a183888023003c00080e1000a009c356848f00520bac1dc8011194a05e41fd82110f05004617587610021009e0138029801e000400282250816114412881c1194a3f541fd93030079009e00781a900020c5c070832b0e663dac04580b1006d003e002800f004e1ae418f87b10ace054434182d911760bec48e854b052e007c7f6919308620b5401d84c508b208ec6094027800a003c19a8151006a1ae418f87b10ace00040ca848f023a189c2138027109611a425080290b09009e63a80d7062a16b2007c0050d72003c2f240118a2e0944234400f800a00042df800f0022189c01382ad02a200d4173831500a600c4234924f0bd900c627d803118ea1612018c1850061014e21f844518e900c6811862a804f001400780110d72009c13482f90f620b34002808707d1009e00286b90002004474e80530bcd004600286b90002232415587c30fe60c6c1a382ab002e18f40a886b911921e7c96e915d0022001c0668289015d005e1628357140e0a72007c001000a003c18d8347055618fc1628357053a045c3cf400f8b7e001435c800f002e151401382ad010e19e200bc00f0b32001435c801704d20ab43d885bd008e15946164017801e16fc0188fd502a2005a029c53b23e234ca018c005001e14f435c8031095a19da018c151006a0bdc00785a50109009e0a880050d72210445d8017806a000400b81c9086a493c2504017806a005c42585850406020200bc25102da09e2001c4f505ae0dec0b98f088003001400082610006005c05e804301f2055a00bc017000a00041308043000617842df85cf0ba6009c0c88079008618fc16381f3081641143f48f6f1ffa130c2a5872c804f00d40be82b301da4b0437686ef0fca1cd413a904503e5005e000800f8f4a0012001c0050002098400187a50085000e0028001004e09840018017055208bc0188037017e03040778301001d00c600b800500fa147c0008261000613d420581010df61bbc0188035199232ec261808903da1a8a018c4390009005e002800104c2000c02981f309ea114418c8445021631d401a81910062005a029c00500020984001830b002a0bac19680531f8e1cca029c005000209840d480151c2a44948d84031994a05e41fd800702dd005e00184f50216001400081910062102c013805307ba005c18781cf014a22840378d1c802f3a1c70c828d002d009e00085e10b9e02440024001800a16940008737008602f40a8803505ee009c04a809901da4b042fb91608133000400287370086009c08e862702a200d405e809503ea1ba4248809904be0e841cd8e448133009c00280010e6e010c35c85a5004a17944788371036e22e433b80db0b7a05942f98234812b010c00286b90b0a10fc23484750165009e00080050e6e010c35c80270bca22e4048c5d30a95009e00080050e6e010c35c85e5000a12b4000873700861ae40a880350b4a166433b83bb0cf61b4422b40018b4a1e8400180051efe07cc0008027031e07b412b81590816165c2614001864200042ee8555000a19c433a8027051a0a040c6818f0b4a024422b8e97003a00e41b38fcb0019024607180f5031200d2000c0050552009c0c78f7f0006179445c80cf012242340f68257003e0d4c33d813d000200dc0184091804e179445c8005051e063c5dc8027019e0014154818f1efe000c33984b3071e095c0ac8353006e00c416b84c307560832013c005004e02442ee8599012a0264163809d21b212b400282a9001a47c41d9409d800a009c04885dd0b3202542e9823a8133001401380910bba) (ReplayFast.packedGroup 6 0x542d291cd13b1011e04c8049064e01e433f860f055d00be00a8089005e00b60248047005201e405285bf0bce169400b80c3005a02d401fc03f008302cc4e9403f862601e408485030166028496b803f159d00b60248047005201e400b80c3005a2d5c4ec810b09fa0c4405092d7007e2b52016c2eb0092247402380290bce169403c80e7014a030c01689fd01f613f437d8f6f0d2217dc04c8615101e26ec17f804101a100b61858047005a00a2020c5270f8e4152016c0490212028403c80c300822bdc016804d821201e401f92d68083012408482eb0bce169403c80c309fa4ac496b86fb01c63dbc0208690805301e402480a50b7e179c2d28017018600a458589cb0616011c596810b09fa4b5496b8ac7007f038c01f404780920272014c0c3016a26f418c8503008e3dac3f285490296244c0148b04808f0bdc37687d922d61a4407180418bee034201fc05d18c100be024802f013a00e602485e7014a011c5d190270cb2158404c402f8112038426890068053040c30a80c0801f17dc05f400980fa00f2003c06d01090016002800900fa00bc002800f002201b401488bb17aa0f740d580068053003c008807d00da2f2c01380cc801f01f4036800f00223a942f2400f8196004403681b500120012003c02901d50016003806d00220e5c03e8005001e0e8c1ca8f2a80530e8c07a40078022005c014807900da01740178447087611242418007007e19ec15b82b50416033413782c90596138404185e30b3616f2017c06d002201f4017400580b60012017c1110bc9003e03e806d00de003c69e81ab130608343c98146801f00bc036833d007200442f385a50bca005403c807d129a003c185810b0ade27ea007c06d1ce2003a01cc0110bce179400b807900fa01b4037833d16aa2d1c085802f1a46032c4a68e7101e635b2017c06d00de00442f3807d200600bc01c898301fa06c201cc07d00da400c77d802f0399009e02d80f8800f01b4224801100fa03f4003802f007209ac002844900fa01b400880fd005e00e41ca816a801301b400880290bce16940128026800b3d942f2400380060024002894d0bce002400280612016010402480f0808301840048005073e0054001805d129a120c80580170196059c0f183db1472028c055812114c10016004800300720184065804d1daa158c26780050ae21d3401a900b112e0e641a08f42800b0024065804d1daa00d402984cf0006002401c801500c2402c0358075200601642f28081000a19fc02b804103be0e9c0928b9f247e2caa002c0050ca5020615085990b0600042ed8c1d00250136040804d0092002400180390e9a0024064801700c2402c10a80bb01aa0e7c05c8dc5151902ee10a800900c2402c0748123017608545c88245155102ee05d8409081a031c79e40b98012032410a801500c2402c06a839f1b8a1b1c4d240a3873e0e9c52f404d809a020400480cb0bba012405185bf002a005c030900b0f3a078c086405786a23c4a026c5bf010200240658015002e0184805800300ae016405185dd009203fc15a865303be010408b80b9009a112c17b8167020102e605c81130455045e08489c482270ba409640ff8012032c01885dd07fa0f4c3f880a30192005400b80610226094c15085350ae203fc44b41138092177405185bf0012032c00a801700c2402c001909f20a60134225810d82ce0f6c17b8101221228f48c08a3e8203295451c88f514c103be17482d0818f0e7c1d38ab280c301fc00180090072121c03a40098012000c03080cd07e6003475285e08013000c03080cd00fe10bc0d6800d04120fb400440618006031c0068c6500c205ec0048bcb00fe06b407740ff874e0e7c00e40ef8bc210bc1f540239c0a0494722401d809203ba001c03d0046016c00e886318ce000c2f2401d804600f402d80cb087a0b8c6d384d709a20f5424480311f6a30dc06c801c81fb19ec1b640f9813a0e2a07acee9072a3b9a079c00f07c20e5471f40eb9dda0d8c7744003800603d400880f3006a00444a68da701d64bcc82540f58022402c079c0090079000e0088023129a000a078c011001a005c00880cb01e2008c24180390f9a187c0f1819f072a365c1f18f4481e30044779802309062f5a077c9fb16aa01540908b9e81ab0e7c3c280d4801321240d6842f00fe017410484e1030e0db431a8007001103561cf81731e79008e011834100460e641d68f228013017406a820900122112076c56106b903ae21780d281d303a47a883991e7d03a61a083951e8d008e0118f2d072a3c92011c3a306c63cf2000c0230001039e0ff800081cb4b9c00040c5818a0002070c33b0001035e1e8800081ab086c00040d39d4e0002068c3310001033e09c800081870a6400040c18526000205fc8fd000102f661e8000816f044c00040af8aa20002056c70b000102ae4688000815321dc00040a7922e0002052cbad0001028e40c8000813b1fbc00040998a62000204ac52f000102462b980008117133400040879ee20002042d2e500010206635800080ff1414000407d8952000203cc4b7000101b625a800080cf12bc000405d89c6000202ac6b30001014e283800080931adc00040438d76000201dc525000100de2908000806b1474000403189ca0002016c5030a022e4a014c51b0001009e0d680d4802f)) (q (ReplayFast.packedGroup 6 0xc8429f801b05a6002c013400d816e002600280010026001c00b8015139e27644eb87dd230226f44e9807f00ce274401083cf133e0d2419087d91ffa30cc1ed8307229206343c04007800e00140368592800f005400b8011003216940028007007e275c00985bb13b20bd48c0868b13a61f6403f806700123dac6508bf109ae10dc0068216800f17dc0034011800e17dc00a80190b7604ec2d290e70e6a3dbc8074007800a0d840368031000e00441fc400980120012008c0110032032c0934019800a01b40198bf68007000c007400d805a0012001c039001a00e400b80050002004c00180150a02008c00c801d0206007c2df8bf510ca280c0778b5c803f0324012401d8072005c0028f131c6e042c09283c3003a37f42278f16803301040118005000600dc01a8039005200ac04a842f003218b48af802f0c8a19341eb801f06ca0f0a00cc42f0002004c00c80d9022a46dc2b4826508fd00be0028003006e00d427082dd005d008e00280170002008c83680950072008c0318fff210a037c0688ff10341008e0118029005600e4064804b008200f401d404b800a000400b82b71de633f46f0840d1ea206ac0d2820d0ea63b3a020c03901c900f600280010072005c15a810b0492144c14781a51c4500ee0018017002a007406480290056008c01d8661000a000400b82b71a12392c6f18125081a381c7ad825904aa06640d0403b800a000401c8017056e0ad4014802b05160a3c118862d0786068420081bd049900ce0028071006500e6014801100063572015c005026e04d43168bc4805301ac0144023804600a6002806d0019008e00180111e1200141e18f3d1dda06940d58ecb041a018c4558022804b003c0148f09004a3c52014c29100523c32013c097013d000e015800300723d5477b803b004e00f478d83c3035608344558040807700e40158ef71e36018c0d28ed0807300ac00180c90072013c02580c300760ef4069403b8076182c778403b8c163c44031803a809700ac0648de5007200ac0648dcd1baa018c028402b8192013400283c100e601c4065817b00a63cd46f28d9f00560f947ac8ef7034a06ac768820d0aca012a015c0770056155c77b835b0e861b7c61780930356071c7ac90150419014e3058d6305de3762026c005077e0f047a18f2b05de0132027c09d210900e601c804f1b9a01460d28dc6809f00f401c860b1de200ee0d28ecc807300f400283c300b2056c06280270072377c6e6805100f637ac2c386f5031500e6029803d000a0f0c02c815b12d6031400a80390076182c0d58ea30ad6012e3ae8904807701dc013804b000a1f2c7788379129e27c4027874b020a023c362403980b2056c01e80c50076182c01c88390315014e02980cb1ac5014e01e860b009b032c6cd403d800a0ef4065804d007a36440d280551b0900f600283bd019600f4013804d024a022c00b805280ab42cc060908c80a700042f282b700a60bbc6718eeb1c0609540cc81a51d91014e77b8e0904b22f5a026cd951e360bbc783403d9eaa3cdc1778da2804f3934013806d007a003472380c90c1636b201ec027007a390c1de804c804f0d3c1ca8d25004e391a01ec03d01960bbc6b7403d9a4a0e9401e80671a4a0d54029813c807b0d5401e404d809a3492029c1a7211a389a026c1af1c61010e0858042800b00140014049905a46bc0cd83b480130d840044047815a1cd2021d2790aa62d72020c1251c1100ee1438efc80730d7c7a4400f800a003c04e8015002e000c0098039007600fe03c8001000500ee01d8017169d00ee007803f1732014c02e80050075003e024800f00aa2e640218b4f007f0c3400a89f512a230fc05b8b90801f0154021800f002a00e601c894f17262d2c08389f080732ea48c08b50801f00e4008800f000500e6021805516a202dc00a89d0801f004c01c85290e6a3dbc05689f71f3644f40078af080730bac186832d0e6600d4008924a805f032c06480dc805b032c03982c30c5900a62048dce804b10142068dd08027015402980a68003012400080530179000600080490bce01e407680ae8003012404e80250bee000415480490bce16940098029005a00bc56a82f7188d00be0168029004a01242f385f700020aa42d282e9005e2bdc89092b0805f0ba402485e70b4a311a016c0290092179c01285f700020aa42d280130fea0bdc34887d90fc23dac1998cd10a922b3a014c0490bce00942b08001055202942d288b9002a004c03c81ed0c26213426e816512d600343fd91dd00d6032c81382370cae09b4081802913b227f44d682eb04421d82014c0b5133e274c4e789d10582460c22f81f0804b000402488b900f2026431f81630cf61622009c0490556179c057856101ad0006024809d00f20124061802f0c2a15dc2f38015014a22e42d283b7008213bc012830b100e000401c80e3005a00a4065800d20fa004c05a82eb007e01344fe403f821e4ac43b0812b0dfa1c9c0d1827c804b0124017857700f2029445c83b70186201c03c8049002e00bc05285830082415427791370be615dc06d85e70b4a00942df88b9002a030c01c802d005206ec00081dd05c2038c182803f177e2762020c049017900be04c85f7005e015c0238049002e179c00a80a50b4a16fc8e680411379015e04c85f7005e011c02480170bce) (q (ReplayFast.packedGroup 4 0x2c4fe87dd0a5227143998fc70505002e5d48008800700241749109001600142b68009000e01b402e830b00262e1c294856f22e21cd42d283e30112310c17e860701360ed400191af1fb210cc21882e5070a21ea005c00905d2000418587f90e66057c0834001800a00240008013002a002c0068a0313f6042c046400d80120ba400580050002004c00387d122121ccc39a8969173e2e147b586ef1ede140c306819d0b564712005c00500da002418580010026005403f842f05d60cb43998735194202b45014009801200140098007002e00540068011001e2d245ab810b09fa12740fa8ad5189215b400c86fb2002002c5854019800a01b402e87ad05fa000c0328e4880170bfc0028013002e30fc66a83050b6202c40dd800b0a7e3edc02f8176801f003400b8007002246045a187dd160a00240ae8f8514722b3c0078381151d003e010800e8023003400480050002004c0038017002a241c5ae8b550632042c96a854900862fd456986fb0e020bfc7b787ed1f2635ec5ef8c85152615642f48044801b002400280010026005c00680b716b9003600b80050012004c00680ad0df600445858109062218ec0074011802e00140048013000e003405686fb085e027402e8f8515aa0054624807f03c200140098007002e003c16d8df5152a) (ReplayFast.packedGroup 3 0x6003400480150276002c873873500023dbc0028013000e00547fe89ef015a2e1a000c009002a000c09d80070002439c3998f6b0016003418585030ca247140af8615020602a408c810713d1000e001800b001e140c0048001061600541758529011a19443998735020618540af8f6f0152041c410400f8016002400080050026005417590e70e6a25ec4dd80ad15ed0036006801507b6002400080050026002c42a810714c1003600a83db001204ec02390e680070024294800300fe001400480070e6a3dbc91b85a5227a17dc043809101ee012406580690706033a001c0050012000400980150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31008 : (runProg 6 (evenMask 217) (s31008,get4 s31008 0) p31008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h15 h20 h28 h46 h52 h62 h64 h72 h76 h80 h88 h103 h104 h106 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s31008 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4137,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1169,Z5186,Z1169,Z1169⟩,⟨(R Z1976 u104 104),Z6096,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 Z2964 62),(R Z7249 u104 104),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4398,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1388,Z5526,Z1388,Z1388⟩,⟨Z2233,Z6414,Z2233,Z2233⟩,⟨(R Z3104 u116 116),(R Z7513 u28 28),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z506 u76 76),Z4534,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1532 93),Z5654,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z6612 u104 104),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3465,(R (R Z7684 u64 64) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z934,Z4708,Z934,Z934⟩,⟨Z1799,(R Z5795 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z6957,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4159 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1206 20),Z5438,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6152,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3009,(R Z7321 u28 28),Z3009,Z3009⟩⟩,⟨⟨(R u72 Z286 72),Z4434,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1410,(R Z5551 u103 103),Z1410,Z1410⟩,⟨(R u12 Z2260 12),(R Z6466 u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3244,Z7537,Z3244,Z3244⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4569,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1590 93),(R Z5681 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2477 80),Z6751,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3566,(R (R Z7731 u28 28) u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u52 (R u20 Z993 20) 52),Z5105,(R u52 (R u20 Z993 20) 52),(R u52 (R u20 Z993 20) 52)⟩,⟨Z1825,Z5867,Z1825,Z1825⟩,⟨(R u113 Z2720 113),Z7017,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4317,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1317,Z5464,Z1317,Z1317⟩,⟨(R u106 Z2171 106),(R Z6248 u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3037,(R Z7354 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u72 Z332 72),Z4471,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5590 u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2303 45),(R Z6516 u28 28),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3318,(R Z7575 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z709 80),Z4604,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1654 u88 88),(R Z5717 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3633,(R Z7774 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u93 Z1082 93),Z5129,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,Z5994,Z1859,Z1859⟩,⟨Z2801,Z7093,Z2801,Z2801⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4358,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1352,Z5498,Z1352,Z1352⟩,⟨Z2197,Z6366,Z2197,Z2197⟩,⟨(R u52 Z3060 52),Z7496,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨Z455,Z4510,Z455,Z455⟩,⟨(R u93 Z1499 93),(R Z5617 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),(R Z6566 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3382,(R (R Z7639 u28 28) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4647 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u106 Z1749 106),Z5755,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2553 113),Z6887,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩,⟨⟨(R Z1143 u88 88),Z5152,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1937,Z6048,Z1937,Z1937⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R Z7145 u104 104),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4142,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1186,Z5420,Z1186,Z1186⟩,⟨Z1987,Z6116,Z1987,Z1987⟩,⟨(R u106 Z2982 106),(R (R Z7271 u64 64) u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z247,Z4402,Z247,Z247⟩,⟨Z1392,Z5532,Z1392,Z1392⟩,⟨Z2238,Z6430,Z2238,Z2238⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z7518 u28 28),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4542,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1555 29),Z5660,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R Z6624 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3501,(R (R Z7697 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u20 Z946 20),Z5090,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨(R Z1812 u103 103),Z5808,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6973 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4167,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),Z5445,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2095 45),(R Z6168 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3017,(R (R Z7332 u28 28) u88 88),Z3017,Z3017⟩⟩,⟨⟨Z290,Z4445,Z290,Z290⟩,⟨Z1443,(R Z5560 u103 103),Z1443,Z1443⟩,⟨(R u106 Z2269 106),(R Z6480 u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3261,(R Z7543 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u12 Z580 12),Z4579,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5693,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2491 49),(R Z6795 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3589,Z7739,Z3589,Z3589⟩⟩,⟨⟨(R u20 Z1001 20),Z5110,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1829,Z5960,Z1829,Z1829⟩,⟨(R u62 Z2743 62),Z7054,(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3795⟩⟩,⟨⟨⟨Z88,Z4326,Z88,Z88⟩,⟨(R Z1330 u28 28),Z5470,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2177 106),Z6260,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3043,(R Z7370 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4479,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1487 93),Z5598,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z6534,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3323,(R Z7596 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4612,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5724,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6834 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,(R Z7781 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z1096,Z5135,Z1096,Z1096⟩,⟨(R (R Z1869 u104 104) u116 116),Z6002,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2807,(R (R Z7107 u28 28) u88 88),Z2807,Z2807⟩,Z3850⟩⟩,⟨⟨⟨Z139,Z4368,Z139,Z139⟩,⟨Z1356,Z5509,Z1356,Z1356⟩,⟨Z2205,Z6376,Z2205,Z2205⟩,⟨Z3082,(R Z7500 u64 64),Z3082,Z3082⟩⟩,⟨⟨Z465,Z4518,Z465,Z465⟩,⟨(R u29 Z1503 29),Z5624,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6574,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3433,(R (R Z7644 u88 88) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4681,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 Z1755 106),(R Z5763 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2557 113),(R Z6920 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3697⟩,⟨⟨(R Z1147 u88 88),Z5159,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1946 u46 46),(R Z6056 u88 88),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u49 Z2895 49),Z7165,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4148,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1195 u88 88),Z5426,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1999,(R Z6124 u88 88),Z1999,Z1999⟩,⟨(R u106 Z2992 106),(R Z7309 u28 28),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z267,Z4418,Z267,Z267⟩,⟨Z1396,Z5537,Z1396,Z1396⟩,⟨Z2242,(R (R Z6450 u28 28) u88 88),Z2242,Z2242⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7524,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z528,Z4551,Z528,Z528⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5667,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6676,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3540,(R (R Z7704 u28 28) u64 64),Z3540,Z3540⟩⟩,⟨⟨Z981,(R Z5094 u103 103),Z981,Z981⟩,⟨(R Z1817 u103 103),(R Z5825 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 (R u20 Z2648 20) 52),(R (R Z6981 u64 64) u88 88),(R u52 (R u20 Z2648 20) 52),(R u52 (R u20 Z2648 20) 52)⟩,Z3760⟩⟩,⟨⟨⟨Z61,Z4172,Z61,Z61⟩,⟨(R u93 Z1286 93),Z5453,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6186 u88 88),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3028,(R (R Z7342 u64 64) u88 88),Z3028,Z3028⟩⟩,⟨⟨Z300,Z4450,Z300,Z300⟩,⟨(R Z1462 u76 76),Z5572,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2274,(R Z6488 u88 88),Z2274,Z2274⟩,⟨Z3297,Z7548,Z3297,Z3297⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4588,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5701,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2503 49),(R Z6806 u88 88),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3613,(R Z7745 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z1042,Z5117,Z1042,Z1042⟩,⟨(R u52 Z1834 52),Z5978,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2757 u56 56),(R Z7083 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4336,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1343,Z5478,Z1343,Z1343⟩,⟨(R u106 Z2183 106),Z6350,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3047,Z7390,Z3047,Z3047⟩⟩,⟨⟨(R u1 Z408 1),Z4490,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),Z5603,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z6542,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3331,(R (R Z7611 u64 64) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4626 u103 103),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5731 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z6841,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3649,(R Z7799 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z1114,(R Z5140 u103 103),Z1114,Z1114⟩,⟨Z1894,Z6016,Z1894,Z1894⟩,⟨(R u120 Z2818 120),(R (R Z7120 u28 28) u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4373,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1360,(R Z5513 u103 103),Z1360,Z1360⟩,⟨Z2213,Z6396,Z2213,Z2213⟩,⟨Z3091,(R (R Z7504 u88 88) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z476,(R Z4522 u103 103),Z476,Z476⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5631 u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2383 45),Z6588,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3454,(R (R Z7659 u64 64) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z908,Z4690,Z908,Z908⟩,⟨Z1770,Z5776,Z1770,Z1770⟩,⟨(R u52 (R u49 Z2576 49) 52),Z6946,(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩,Z3704⟩,⟨⟨Z1152,(R Z5166 u103 103),Z1152,Z1152⟩,⟨Z1967,Z6066,Z1967,Z1967⟩,⟨(R u113 Z2933 113),Z7205,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1199 u88 88),Z5433,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2032,Z6134,Z2032,Z2032⟩,⟨Z3004,Z7315,Z3004,Z3004⟩⟩,⟨⟨(R u72 Z277 72),Z4426,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1406,Z5545,Z1406,Z1406⟩,⟨Z2250,(R Z6458 u88 88),Z2250,Z2250⟩,⟨(R (R Z3235 u61 61) u64 64),Z7532,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4560 u103 103),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5674,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6692,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3559,(R (R Z7710 u28 28) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R Z986 u84 84),Z5101,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u52 Z1821 52),(R Z5836 u103 103),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2708 113),Z7004,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4186,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1299 93),Z5458,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R Z6202 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3032,(R Z7346 u28 28),Z3032,Z3032⟩⟩,⟨⟨(R u15 Z318 15),Z4466,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u29 Z1468 29),Z5580,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2282 106),(R Z6500 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u120 Z3308 120),Z7564,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4599,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u80 Z1644 80),Z5711,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2508 113),Z6815,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3618,Z7761,Z3618,Z3618⟩⟩,⟨⟨Z1065,Z5124,Z1065,Z1065⟩,⟨(R u52 Z1838 52),(R Z5986 u28 28),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u120 Z2773 120),(R Z7087 u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4347,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1347,(R Z5485 u103 103),Z1347,Z1347⟩,⟨(R u106 Z2187 106),(R Z6358 u28 28),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3051,Z7491,Z3051,Z3051⟩⟩,⟨⟨(R u65 Z434 65),Z4496,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),Z5611,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z6554,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,(R (R Z7633 u28 28) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z830,(R Z4632 u103 103),Z830,Z830⟩,⟨(R Z1734 u42 42),Z5744,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2527 49),(R Z6855 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3672,(R (R Z7811 u64 64) u104 104),Z3672,Z3672⟩⟩,⟨⟨Z1139,Z5147,Z1139,Z1139⟩,⟨(R Z1920 u103 103),Z6030,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2831,(R Z7136 u64 64),Z2831,Z2831⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4379,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1381 u28 28),Z5520,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2224,(R Z6406 u28 28),Z2224,Z2224⟩,⟨(R Z3100 u116 116),(R Z7509 u88 88),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z502,Z4530,Z502,Z502⟩,⟨(R u93 Z1527 93),Z5644,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),(R Z6600 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3460,(R Z7668 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z930 u84 84),Z4699,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1787,Z5787,Z1787,Z1787⟩,⟨(R u49 Z2586 49),Z6950,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3719⟩,⟨⟨Z1160,Z5178,Z1160,Z1160⟩,⟨(R Z1972 u104 104),Z6084,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2947 62),(R (R Z7237 u64 64) u88 88),(R u62 Z2947 62),(R u62 Z2947 62)⟩,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4138,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1170,Z5191,Z1170,Z1170⟩,⟨Z1982,(R Z6100 u64 64),Z1982,Z1982⟩,⟨(R Z2970 u42 42),(R Z7256 u64 64),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u65 Z233 65),Z4399,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1389,Z5527,Z1389,Z1389⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7514 u28 28) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z512,Z4535,Z512,Z512⟩,⟨(R u93 Z1534 93),(R Z5655 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6614 u104 104),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3467,(R (R Z7689 u28 28) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z936,Z4726,Z936,Z936⟩,⟨Z1800,Z5802,Z1800,Z1800⟩,⟨(R u113 Z2612 113),(R Z6959 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4160 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1212 20),Z5440,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6156,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3011,(R Z7324 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u72 Z287 72),Z4435,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1411,Z5554,Z1411,Z1411⟩,⟨(R u12 Z2261 12),(R Z6468 u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3258,(R Z7538 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u12 Z567 12),Z4571,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1592 93),(R Z5682 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2480 80),(R Z6771 u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3572,(R Z7733 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u20 Z995 20),Z5106,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u52 Z1826 52),Z5954,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u113 Z2726 113),(R Z7021 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4318,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,(R Z5465 u103 103),Z1327,Z1327⟩,⟨(R u106 Z2174 106),(R Z6250 u28 28),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3038,(R Z7361 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4472,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1484 93),Z5593,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R Z6520 u28 28),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3319,(R (R Z7577 u64 64) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z712 80),Z4609,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1659,Z5719,Z1659,Z1659⟩,⟨(R u113 Z2513 113),(R Z6830 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3635,(R (R Z7775 u64 64) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5130 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5996,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2802,(R Z7094 u64 64),Z2802,Z2802⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4360,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1353,Z5500,Z1353,Z1353⟩,⟨Z2198,Z6368,Z2198,Z2198⟩,⟨(R u52 Z3066 52),Z7497,(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨Z459,Z4511,Z459,Z459⟩,⟨Z1500,Z5619,Z1500,Z1500⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6568 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3385,(R (R Z7641 u28 28) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4648 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,Z5758,Z1751,Z1751⟩,⟨(R u113 Z2554 113),(R Z6900 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3689⟩,⟨⟨(R Z1144 u88 88),Z5154,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1940,Z6050,Z1940,Z1940⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z7150 u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4144,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1187,Z5422,Z1187,Z1187⟩,⟨Z1993,Z6118,Z1993,Z1993⟩,⟨(R u106 Z2986 106),Z7285,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z255,Z4403,Z255,Z255⟩,⟨Z1393,Z5533,Z1393,Z1393⟩,⟨Z2239,Z6432,Z2239,Z2239⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7521 u28 28) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4543,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5662,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6626 u64 64) u104 104),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3506,(R Z7698 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z962,Z5091,Z962,Z962⟩,⟨(R Z1813 u103 103),Z5810,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4169,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1261 29),(R Z5446 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2096 45),Z6178,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3018,(R Z7334 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z291,Z4446,Z291,Z291⟩,⟨Z1446,(R Z5561 u103 103),Z1446,Z1446⟩,⟨(R u106 Z2270 106),(R Z6482 u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3263,(R Z7544 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4580,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5695,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2492 49),(R Z6798 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3591,(R Z7740 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u52 (R u20 Z1002 20) 52),Z5112,(R u52 (R u20 Z1002 20) 52),(R u52 (R u20 Z1002 20) 52)⟩,⟨(R u52 Z1830 52),Z5968,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u62 Z2751 62),Z7059,(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4328,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1333 u28 28),(R Z5473 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2178 106),(R Z6264 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3044,(R Z7375 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4480,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1488 93),Z5599,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z6536,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3325,(R Z7597 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4618,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5726 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6837 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,Z7789,Z3644,Z3644⟩⟩,⟨⟨Z1107,Z5137,Z1107,Z1107⟩,⟨(R (R Z1870 u104 104) u116 116),Z6004,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2810 u56 56),(R Z7111 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3852⟩⟩,⟨⟨⟨Z141,Z4369,Z141,Z141⟩,⟨Z1357,Z5510,Z1357,Z1357⟩,⟨Z2209,Z6382,Z2209,Z2209⟩,⟨Z3084,(R (R Z7501 u28 28) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R u12 Z470 12),Z4519,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5626 u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6576,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3434,(R (R Z7651 u64 64) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z883,Z4682,Z883,Z883⟩,⟨(R u106 Z1756 106),(R Z5765 u103 103),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2558 113),(R Z6921 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3699⟩,⟨⟨Z1148,Z5160,Z1148,Z1148⟩,⟨Z1956,(R Z6058 u28 28),Z1956,Z1956⟩,⟨(R u49 Z2901 49),(R Z7169 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4150,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1196 u88 88),Z5430,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2001,(R Z6128 u28 28),Z2001,Z2001⟩,⟨(R Z2994 u126 126),Z7310,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z270 u8 8),Z4419,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1400,Z5539,Z1400,Z1400⟩,⟨Z2247,(R (R Z6452 u28 28) u88 88),Z2247,Z2247⟩,⟨Z3211,Z7527,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z531 15),Z4552,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1566 29),Z5669,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6680,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3542,(R (R Z7705 u28 28) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R Z983 u84 84),Z5096,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,(R Z5827 u103 103),Z1818,Z1818⟩,⟨(R (R u52 Z2649 52) u56 56),(R Z6987 u28 28),(R (R u52 Z2649 52) u56 56),(R (R u52 Z2649 52) u56 56)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4178,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),Z5454,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6190 u28 28),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3029,(R Z7343 u28 28),Z3029,Z3029⟩⟩,⟨⟨(R u15 Z314 15),Z4451,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5574,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2276,(R (R Z6490 u64 64) u88 88),Z2276,Z2276⟩,⟨(R u120 Z3298 120),Z7559,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4589 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5706,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6807 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3614,(R Z7746 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5119 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u52 Z1835 52),Z5980,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u120 Z2763 120),(R Z7084 u28 28),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4340 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1344,Z5480,Z1344,Z1344⟩,⟨(R u106 Z2184 106),Z6352,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3048,(R Z7394 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u1 Z415 1),Z4491,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1492 93),Z5605,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),Z6544,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,Z7614,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4627 u103 103),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u52 (R u49 Z2523 49) 52),(R Z6847 u64 64),(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩,⟨Z3651,(R Z7801 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z1127,Z5142,Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z6020,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2820 120),(R Z7124 u28 28),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4374,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1375,Z5515,Z1375,Z1375⟩,⟨Z2214,(R Z6400 u64 64),Z2214,Z2214⟩,⟨Z3094,(R Z7505 u88 88),Z3094,Z3094⟩⟩,⟨⟨Z491,(R Z4523 u103 103),Z491,Z491⟩,⟨(R u29 Z1508 29),Z5638,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2384 45),Z6592,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3455,(R (R Z7660 u88 88) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z926,Z4691,Z926,Z926⟩,⟨Z1782,Z5778,Z1782,Z1782⟩,⟨(R u52 (R u49 Z2577 49) 52),(R Z6947 u88 88),(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩,Z3706⟩,⟨⟨Z1154,(R Z5167 u103 103),Z1154,Z1154⟩,⟨Z1968,Z6068,Z1968,Z1968⟩,⟨(R u113 Z2934 113),Z7206,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4155,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1200,Z5434,Z1200,Z1200⟩,⟨Z2035,Z6136,Z2035,Z2035⟩,⟨Z3005,Z7316,Z3005,Z3005⟩⟩,⟨⟨Z282,Z4428,Z282,Z282⟩,⟨Z1407,Z5546,Z1407,Z1407⟩,⟨(R u12 Z2251 12),(R Z6460 u88 88),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3237 u61 61),Z7534,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4565,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1580 93),Z5675,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2468 80),Z6696,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3561,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3561,Z3561⟩⟩,⟨⟨Z988,Z5102,Z988,Z988⟩,⟨Z1822,Z5854,Z1822,Z1822⟩,⟨(R u113 Z2713 113),(R Z7008 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4187,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1304,Z5459,Z1304,Z1304⟩,⟨(R u106 Z2164 106),(R Z6204 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3033,(R Z7351 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R u15 Z320 15),Z4467,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u29 Z1469 29),Z5585,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2285,(R (R Z6502 u28 28) u104 104),Z2285,Z2285⟩,⟨(R u120 Z3310 120),(R (R Z7567 u28 28) u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4600,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1645,Z5712,Z1645,Z1645⟩,⟨(R u113 Z2509 113),(R (R Z6818 u28 28) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3619,(R Z7767 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u93 Z1070 93),Z5126,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1840,(R Z5988 u28 28),Z1840,Z1840⟩,⟨(R u120 Z2776 120),Z7088,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4350,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1348,(R Z5487 u103 103),Z1348,Z1348⟩,⟨(R u106 Z2188 106),(R Z6360 u28 28),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3052,Z7492,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z440 65),Z4502,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),Z5612,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z6556,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R (R Z7634 u28 28) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4637 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5746,Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R Z6856 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3675,(R Z7813 u104 104),Z3675,Z3675⟩⟩,⟨⟨Z1140,Z5148,Z1140,Z1140⟩,⟨Z1924,Z6032,Z1924,Z1924⟩,⟨(R Z2839 u103 103),(R Z7137 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4380,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1383 u28 28),Z5521,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2225,(R Z6408 u28 28),Z2225,Z2225⟩,⟨Z3101,(R Z7510 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u106 Z503 106),Z4531,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1528 93),Z5646,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),(R Z6602 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3462,(R Z7669 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R Z931 u84 84),Z4700,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1788,(R Z5790 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2587 49),(R Z6951 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3724⟩,⟨⟨Z1161,Z5180,Z1161,Z1161⟩,⟨(R Z1973 u104 104),Z6086,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z2953 62),(R Z7239 u28 28),(R u62 Z2953 62),(R u62 Z2953 62)⟩,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4139,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1172,Z5418,Z1172,Z1172⟩,⟨Z1983,Z6108,Z1983,Z1983⟩,⟨(R u106 Z2975 106),(R Z7257 u104 104),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4400,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1390,Z5529,Z1390,Z1390⟩,⟨Z2236,(R Z6418 u104 104),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7515 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4536,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1553,Z5657,Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R Z6616 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,(R Z7690 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u20 Z941 20),Z4727,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1801,Z5804,Z1801,Z1801⟩,⟨(R u113 Z2613 113),(R Z6970 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3738⟩⟩,⟨⟨⟨Z35,Z4165,Z35,Z35⟩,⟨(R (R Z1225 u8 8) u56 56),Z5442,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6160,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3012,Z7330,Z3012,Z3012⟩⟩,⟨⟨(R u72 Z288 72),Z4436,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1412,Z5556,Z1412,Z1412⟩,⟨(R u12 Z2262 12),(R Z6474 u88 88),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3259,(R Z7539 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u12 Z569 12),Z4572,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1594 93),(R Z5684 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2482 u104 104),(R Z6778 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3574,Z7734,Z3574,Z3574⟩⟩,⟨⟨(R u52 (R u20 Z996 20) 52),(R Z5107 u103 103),(R u52 (R u20 Z996 20) 52),(R u52 (R u20 Z996 20) 52)⟩,⟨Z1827,Z5956,Z1827,Z1827⟩,⟨Z2734,Z7029,Z2734,Z2734⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4320,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1328 u28 28),Z5467,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2175 106),(R Z6252 u28 28),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3041,(R Z7362 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u72 Z380 72),Z4476,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1485 93),Z5595,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R Z6524 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3320,(R Z7579 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z722,Z4610,Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5720,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6831 u28 28) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3637,Z7777,Z3637,Z3637⟩⟩,⟨⟨Z1091,Z5132,Z1091,Z1091⟩,⟨(R Z1866 u104 104),(R Z5998 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2804,Z7100,Z2804,Z2804⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4366,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1354,Z5502,Z1354,Z1354⟩,⟨Z2199,(R Z6370 u104 104),Z2199,Z2199⟩,⟨(R (R Z3075 u28 28) u64 64),Z7498,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z460 12),Z4515,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1501 29),Z5620,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),(R Z6570 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3386,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4675,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u106 Z1752 106),Z5760,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2555 113),(R Z6906 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3690⟩,⟨⟨(R Z1145 u88 88),Z5156,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,Z6052,Z1943,Z1943⟩,⟨(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R (R Z7151 u64 64) u104 104),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4146,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1192,(R Z5423 u103 103),Z1192,Z1192⟩,⟨Z1996,Z6120,Z1996,Z1996⟩,⟨Z2987,Z7307,Z2987,Z2987⟩⟩,⟨⟨Z256,Z4404,Z256,Z256⟩,⟨Z1394,(R Z5534 u103 103),Z1394,Z1394⟩,⟨Z2240,Z6436,Z2240,Z2240⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7522,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z521 12),Z4544,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1557 29),(R Z5664 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,(R (R Z6628 u64 64) u104 104),Z2435,Z2435⟩,⟨Z3521,(R Z7701 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z979,Z5092,Z979,Z979⟩,⟨(R Z1814 u103 103),Z5815,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),(R Z6975 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4170,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1278,Z5448,Z1278,Z1278⟩,⟨(R Z2107 u42 42),Z6180,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3023,(R (R Z7335 u88 88) u104 104),Z3023,Z3023⟩⟩,⟨⟨Z293,Z4447,Z293,Z293⟩,⟨Z1452,(R Z5563 u103 103),Z1452,Z1452⟩,⟨(R u106 Z2271 106),(R Z6484 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u120 Z3295 120),(R (R Z7545 u64 64) u104 104),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4586,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5697,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2494 49),Z6801,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3595,(R Z7741 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u52 (R u20 Z1005 20) 52),Z5114,(R u52 (R u20 Z1005 20) 52),(R u52 (R u20 Z1005 20) 52)⟩,⟨Z1831,Z5974,Z1831,Z1831⟩,⟨(R u62 Z2752 62),(R Z7067 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4332,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1335,Z5475,Z1335,Z1335⟩,⟨(R u106 Z2180 106),Z6268,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3045,(R (R Z7376 u64 64) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4481 u103 103),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1489 93),(R Z5600 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R Z6538 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3326,(R Z7604 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4620,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5727 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6839,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3645,(R Z7795 u64 64),Z3645,Z3645⟩⟩,⟨⟨Z1108,Z5138,Z1108,Z1108⟩,⟨Z1871,Z6010,Z1871,Z1871⟩,⟨(R u120 Z2815 120),(R (R Z7117 u64 64) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4370,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨Z1358,Z5511,Z1358,Z1358⟩,⟨Z2210,Z6384,Z2210,Z2210⟩,⟨Z3085,(R Z7502 u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u12 Z471 12),Z4520,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1505 29),(R Z5627 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6582,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3451,(R (R Z7652 u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u20 Z894 20),Z4683,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1761,(R Z5767 u103 103),Z1761,Z1761⟩,⟨(R Z2574 u116 116),(R Z6924 u104 104),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3701⟩,⟨⟨Z1149,Z5162,Z1149,Z1149⟩,⟨Z1957,(R Z6060 u28 28),Z1957,Z1957⟩,⟨(R u49 Z2907 49),(R Z7203 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1197 u88 88),Z5431,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2003,Z6130,Z2003,Z2003⟩,⟨Z2999,Z7311,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z275 72),Z4420,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1401,Z5541,Z1401,Z1401⟩,⟨Z2248,(R Z6454 u88 88),Z2248,Z2248⟩,⟨(R (R Z3232 u61 61) u64 64),Z7528,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z554,Z4553,Z554,Z554⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5671,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6682,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3545,(R (R Z7708 u28 28) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z984 u84 84),Z5097,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1819,(R Z5829 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2682 49),(R (R Z6991 u28 28) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4179,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),Z5455,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z6192 u28 28),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3030,(R Z7344 u28 28),Z3030,Z3030⟩⟩,⟨⟨(R u15 Z315 15),Z4452,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5576,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u106 Z2279 106),(R (R Z6492 u64 64) u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u120 Z3299 120),Z7562,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4592 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1639,Z5708,Z1639,Z1639⟩,⟨(R u113 Z2506 113),Z6808,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3615,(R (R Z7747 u64 64) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u29 Z1050 29),Z5121,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1836,(R Z5982 u88 88),Z1836,Z1836⟩,⟨(R u120 Z2764 120),Z7085,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4345,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1345,(R Z5482 u103 103),Z1345,Z1345⟩,⟨(R u106 Z2185 106),(R Z6354 u88 88),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3049,(R Z7489 u88 88),Z3049,Z3049⟩⟩,⟨⟨(R u1 Z420 1),Z4494,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1493 93),Z5607,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z6550,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3334,Z7625,Z3334,Z3334⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4628 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1712,Z5740,Z1712,Z1712⟩,⟨(R u52 (R u49 Z2524 49) 52),(R Z6848 u104 104),(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩,⟨Z3653,(R (R Z7802 u64 64) u104 104),Z3653,Z3653⟩⟩,⟨⟨Z1128,Z5143,Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z6024,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2822 120),(R (R Z7127 u28 28) u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4377,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1376,Z5516,Z1376,Z1376⟩,⟨Z2215,(R Z6402 u88 88),Z2215,Z2215⟩,⟨Z3097,(R Z7507 u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u106 Z492 106),(R Z4524 u103 103),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5640,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2385 45),Z6596,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3456,(R (R Z7662 u88 88) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z927,Z4692,Z927,Z927⟩,⟨Z1783,Z5780,Z1783,Z1783⟩,⟨(R u52 (R u49 Z2578 49) 52),(R Z6948 u28 28),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩,Z3716⟩,⟨⟨Z1155,(R Z5169 u103 103),Z1155,Z1155⟩,⟨Z1969,(R Z6070 u104 104),Z1969,Z1969⟩,⟨Z2942,(R Z7207 u104 104),Z2942,Z2942⟩,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4156,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1202 20),(R Z5435 u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2041,(R Z6138 u104 104),Z2041,Z2041⟩,⟨Z3006,Z7318,Z3006,Z3006⟩⟩,⟨⟨(R u72 Z284 72),Z4430,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1408,Z5548,Z1408,Z1408⟩,⟨(R u12 Z2252 12),(R (R Z6462 u88 88) u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3242,Z7535,Z3242,Z3242⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4567,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1581 93),Z5677,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2471 80),Z6717,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3563,(R Z7716 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u20 Z990 20),Z5103,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1823,Z5856,Z1823,Z1823⟩,⟨(R u113 Z2714 113),(R Z7011 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4188,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z5461,Z1307,Z1307⟩,⟨(R u106 Z2165 106),Z6216,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3034,(R (R Z7352 u28 28) u64 64),Z3034,Z3034⟩⟩,⟨⟨(R Z323 u8 8),Z4468,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1473 29),Z5587,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2293 u76 76),(R (R Z6504 u28 28) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3313 u126 126),(R (R Z7570 u88 88) u104 104),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4602,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u80 Z1648 80),Z5714,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2510 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3620,(R Z7769 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u93 Z1076 93),Z5127,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z5990,Z1848,Z1848⟩,⟨(R Z2785 u126 126),Z7091,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4351,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1349,Z5494,Z1349,Z1349⟩,⟨Z2189,Z6362,Z2189,Z2189⟩,⟨(R u52 Z3054 52),(R Z7493 u104 104),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R u65 Z446 65),Z4504,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1497 93),Z5614,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z6560,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3372,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4638 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1736 u42 42),Z5751,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2530 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3680,Z7825,Z3680,Z3680⟩⟩,⟨⟨Z1141,(R Z5149 u103 103),Z1141,Z1141⟩,⟨Z1934,Z6036,Z1934,Z1934⟩,⟨(R u120 Z2868 120),Z7138,(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4388,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1384 u28 28),Z5523,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2230,Z6410,Z2230,Z2230⟩,⟨(R Z3102 u116 116),(R (R Z7511 u64 64) u88 88),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u106 Z504 106),Z4532,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1529 93),Z5651,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6604 u104 104),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3463,(R (R Z7672 u64 64) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R Z932 u84 84),Z4706,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1789,(R Z5791 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6952,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3729⟩,⟨⟨Z1164,Z5182,Z1164,Z1164⟩,⟨(R Z1974 u104 104),Z6088,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 Z2957 62),(R (R Z7240 u28 28) u104 104),(R u62 Z2957 62),(R u62 Z2957 62)⟩,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1174,Z5419,Z1174,Z1174⟩,⟨Z1984,Z6114,Z1984,Z1984⟩,⟨Z2976,(R Z7270 u104 104),Z2976,Z2976⟩⟩,⟨⟨Z244,Z4401,Z244,Z244⟩,⟨Z1391,Z5531,Z1391,Z1391⟩,⟨Z2237,(R Z6420 u104 104),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7517 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4541,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 Z1554 29),Z5658,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),(R Z6620 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3495,(R (R Z7696 u28 28) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u20 Z944 20),Z5089,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1811,Z5806,Z1811,Z1811⟩,⟨(R u113 Z2614 113),(R (R Z6971 u28 28) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4166,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z5443,Z1254,Z1254⟩,⟨Z2083,Z6164,Z2083,Z2083⟩,⟨Z3016,(R Z7331 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u72 Z289 72),(R Z4440 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1440,Z5558,Z1440,Z1440⟩,⟨(R Z2263 u42 42),(R Z6476 u88 88),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3260,(R Z7542 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u12 Z574 12),Z4578,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1606,(R Z5686 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2490 49),(R Z6794 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3575,Z7737,Z3575,Z3575⟩⟩,⟨⟨(R u52 (R u20 Z999 20) 52),Z5109,(R u52 (R u20 Z999 20) 52),(R u52 (R u20 Z999 20) 52)⟩,⟨(R u52 Z1828 52),Z5958,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u62 Z2742 62),Z7039,(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3794⟩⟩,⟨⟨⟨Z87,Z4322,Z87,Z87⟩,⟨(R Z1329 u28 28),Z5468,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2176 106),Z6256,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3042,(R Z7369 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4477,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1486 93),Z5597,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R Z6528 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,(R Z7589 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4611,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5722,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6832 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3639,Z7778,Z3639,Z3639⟩⟩,⟨⟨Z1095,Z5133,Z1095,Z1095⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6000 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2805,(R Z7106 u64 64),Z2805,Z2805⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4367,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,Z5507,Z1355,Z1355⟩,⟨Z2204,(R Z6372 u104 104),Z2204,Z2204⟩,⟨Z3079,Z7499,Z3079,Z3079⟩⟩,⟨⟨(R u12 Z462 12),Z4516,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1502 29),Z5622,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),(R Z6572 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3432,(R Z7643 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4676,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u106 Z1753 106),(R Z5762 u103 103),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2556 113),Z6918,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3691⟩,⟨⟨Z1146,(R Z5157 u103 103),Z1146,Z1146⟩,⟨(R Z1945 u46 46),(R Z6054 u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),Z7154,(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4147,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1193,Z5425,Z1193,Z1193⟩,⟨Z1998,(R Z6122 u88 88),Z1998,Z1998⟩,⟨(R u106 Z2988 106),(R Z7308 u88 88),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z265,Z4410,Z265,Z265⟩,⟨Z1395,Z5536,Z1395,Z1395⟩,⟨Z2241,(R Z6448 u64 64),Z2241,Z2241⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7523 u104 104),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z522 12),Z4550,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),Z5666,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2440,Z6640,Z2440,Z2440⟩,⟨Z3536,(R Z7703 u28 28),Z3536,Z3536⟩⟩,⟨⟨Z980,Z5093,Z980,Z980⟩,⟨Z1815,(R Z5823 u103 103),Z1815,Z1815⟩,⟨(R Z2626 u116 116),(R Z6977 u88 88),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4171,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),Z5449,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6182,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3026,(R Z7341 u88 88),Z3026,Z3026⟩⟩,⟨⟨Z298,Z4449,Z298,Z298⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5565 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2273,(R Z6486 u88 88),Z2273,Z2273⟩,⟨Z3296,Z7547,Z3296,Z3296⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4587,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5699,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2501 49),Z6803,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3596,(R Z7744 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u52 (R u20 Z1008 20) 52),Z5116,(R u52 (R u20 Z1008 20) 52),(R u52 (R u20 Z1008 20) 52)⟩,⟨(R u52 Z1832 52),Z5976,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u62 Z2754 62),Z7082,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4334,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1341,Z5476,Z1341,Z1341⟩,⟨(R u106 Z2182 106),Z6274,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3046,(R Z7382 u64 64),Z3046,Z3046⟩⟩,⟨⟨Z406,(R Z4484 u103 103),Z406,Z406⟩,⟨(R u93 Z1490 93),Z5602,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R Z6540 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3327,(R Z7605 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4625 u103 103),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5729 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6840 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3647,(R Z7796 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z1111,Z5139,Z1111,Z1111⟩,⟨(R u45 Z1873 45),Z6012,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2817 120),(R Z7119 u28 28),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3855⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4372,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1359,Z5512,Z1359,Z1359⟩,⟨Z2211,Z6386,Z2211,Z2211⟩,⟨Z3088,(R Z7503 u88 88),Z3088,Z3088⟩⟩,⟨⟨(R u12 Z473 12),(R Z4521 u103 103),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1506 29),(R Z5629 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6584,Z2382,Z2382⟩,⟨Z3452,(R Z7655 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z903,Z4684,Z903,Z903⟩,⟨Z1765,Z5774,Z1765,Z1765⟩,⟨Z2575,(R Z6931 u64 64),Z2575,Z2575⟩,Z3703⟩,⟨⟨Z1151,Z5164,Z1151,Z1151⟩,⟨Z1960,Z6062,Z1960,Z1960⟩,⟨(R u113 Z2921 113),(R Z7204 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4152,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1198 u88 88),Z5432,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2031,Z6132,Z2031,Z2031⟩,⟨Z3000,(R Z7312 u104 104),Z3000,Z3000⟩⟩,⟨⟨(R u72 Z276 72),Z4422,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1404,(R Z5543 u103 103),Z1404,Z1404⟩,⟨(R u12 Z2249 12),(R Z6456 u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7531 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z558,Z4556,Z558,Z558⟩,⟨(R u29 Z1568 29),(R Z5672 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6684,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3547,(R (R Z7709 u28 28) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R Z985 u84 84),Z5099,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1820,(R Z5831 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2693 49),Z7002,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4180,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),(R Z5456 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6198,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3031,(R (R Z7345 u28 28) u104 104),Z3031,Z3031⟩⟩,⟨⟨(R u15 Z317 15),Z4458,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5578,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u106 Z2280 106),(R Z6496 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u120 Z3307 120),(R Z7563 u64 64),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4597,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1642 80),(R Z5709 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2507 113),(R Z6810 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3616,(R Z7753 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u29 Z1051 29),Z5122,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u52 Z1837 52),(R Z5984 u88 88),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u120 Z2772 120),Z7086,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4346,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1346,(R Z5483 u103 103),Z1346,Z1346⟩,⟨(R u106 Z2186 106),(R Z6356 u88 88),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3050,(R Z7490 u28 28),Z3050,Z3050⟩⟩,⟨⟨(R u1 Z421 1),Z4495,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1494 93),(R Z5609 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z6552,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,Z7630,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4631 u103 103),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R Z1733 u42 42),Z5742,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u52 (R u49 Z2525 49) 52),Z6849,(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩,⟨Z3668,(R Z7810 u104 104),Z3668,Z3668⟩⟩,⟨⟨Z1131,Z5145,Z1131,Z1131⟩,⟨(R u109 Z1917 109),(R Z6026 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2828,(R Z7129 u104 104),Z2828,Z2828⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4378,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,Z5518,Z1380,Z1380⟩,⟨Z2223,(R Z6404 u88 88),Z2223,Z2223⟩,⟨(R Z3099 u116 116),(R Z7508 u88 88),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u106 Z495 106),Z4529,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5642,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6598 u64 64),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3458,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z929,Z4698,Z929,Z929⟩,⟨Z1786,Z5782,Z1786,Z1786⟩,⟨(R u52 (R u49 Z2579 49) 52),Z6949,(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩,Z3718⟩,⟨⟨Z1158,(R Z5171 u103 103),Z1158,Z1158⟩,⟨(R Z1971 u104 104),Z6082,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2946,(R (R Z7227 u28 28) u88 88),Z2946,Z2946⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4158 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1203,Z5437,Z1203,Z1203⟩,⟨(R Z2052 u8 8),Z6150,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3007,(R Z7320 u88 88),Z3007,Z3007⟩⟩,⟨⟨(R u72 Z285 72),Z4432,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1409,Z5550,Z1409,Z1409⟩,⟨Z2259,(R (R Z6464 u88 88) u104 104),Z2259,Z2259⟩,⟨Z3243,Z7536,Z3243,Z3243⟩⟩,⟨⟨(R Z562 u76 76),Z4568,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1583 93),Z5679,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2474 80),(R Z6719 u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3564,(R Z7725 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u20 Z992 20),Z5104,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u52 Z1824 52),Z5861,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u113 Z2719 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4314,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1316,Z5463,Z1316,Z1316⟩,⟨(R u106 Z2166 106),(R Z6246 u88 88),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3035,Z7353,Z3035,Z3035⟩⟩,⟨⟨(R u72 Z329 72),Z4470,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1477 29),Z5589,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),(R Z6508 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3317,(R Z7571 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z708 80),Z4603,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u80 Z1651 80),Z5716,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2511 113),(R Z6826 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3632,(R Z7772 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u93 Z1077 93),Z5128,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1853,Z5992,Z1853,Z1853⟩,⟨Z2787,Z7092,Z2787,Z2787⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4352,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1350,Z5496,Z1350,Z1350⟩,⟨Z2192,Z6364,Z2192,Z2192⟩,⟨Z3055,Z7494,Z3055,Z3055⟩⟩,⟨⟨(R u65 Z447 65),Z4509,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1498 93),Z5616,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),Z6564,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3375,(R (R Z7638 u28 28) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4640 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1737 u42 42),(R Z5753 u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2531 49),Z6876,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3682,Z7844,Z3682,Z3682⟩⟩,⟨⟨(R Z1142 u88 88),Z5151,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1936,Z6046,Z1936,Z1936⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z7144 u64 64),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4392 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1385 u28 28),(R Z5524 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2231,Z6412,Z2231,Z2231⟩,⟨(R Z3103 u116 116),(R Z7512 u28 28),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u106 Z505 106),Z4533,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1531 93),Z5653,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2396 45),(R Z6610 u104 104),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3464,(R Z7680 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z933 u84 84),Z4707,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1791,(R Z5793 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2590 49),Z6955,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3733⟩,⟨⟨Z1167,Z5184,Z1167,Z1167⟩,⟨Z1975,Z6092,Z1975,Z1975⟩,⟨(R u62 Z2959 62),(R (R Z7247 u28 28) u64 64),(R u62 Z2959 62),(R u62 Z2959 62)⟩,Z4136⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31008 ok31008)
