import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s37376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 7969930297422576746566) (lf 57349)) (node (lf 15637749925) (lf 6641602571436743295004) (lf 15637749925) (lf 15637749925)) (node (lf 15772262603) (lf 9298167919530025418806) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 1108015258960576620) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490266249) (lf 3187075) (lf 13490266249) (lf 13490266249)) (node (lf 3288719405) (lf 7895981175048344272936) (lf 3288719405) (lf 3288719405)) (node (lf 65426915254343) (lf 891797947497889800) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662517) (lf 7305586270103599759372) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013723795) (lf 900814494413422636) (lf 12013723795) (lf 12013723795)) (node (lf 12282405033) (lf 7896026213243641315372) (lf 12282405033) (lf 12282405033)) (node (lf 1810525) (lf 936833944576983060) (lf 1810525) (lf 1810525)) (node (lf 17249018073) (lf 1153003977911222292) (lf 17249018073) (lf 17249018073))) (node (node (lf 1335331) (lf 117658683621440) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 9371864819434403758126) (lf 17114325167) (lf 17114325167)) (node (lf 1941733) (lf 127553751547952) (lf 1941733) (lf 1941733)) (node (lf 3457291) (lf 140748494602276) (lf 3457291) (lf 3457291)))) (node (node (node (lf 729663413244969092) (lf 3539279) (lf 1153052359779008582) (lf 729663413244969092)) (node (lf 26941055131661) (lf 9150368772665060474908) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906513101) (lf 1135024762163740736) (lf 15906513101) (lf 15906513101)) (node (lf 1040495) (lf 666607514862911496) (lf 1040495) (lf 1040495))) (node (node (lf 9887652997285959254020) (lf 98966985793588) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308920467) (lf 7896026211044618059816) (lf 16308920467) (lf 16308920467)) (node (lf 135804116066455) (lf 698136016963354636) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975031351) (lf 7969930265536739541004) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 810733704834072708) (lf 900815587817930787) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 417835) (lf 9371846803936382615596) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 1071941933532561430) (lf 15101321431) (lf 15101321431)) (node (lf 141304224719085) (lf 738672805482364950) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044026257412) (lf 1117002666804314147) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1876173) (lf 9371765743541136310324) (lf 1876173) (lf 1876173)) (node (lf 16577798375) (lf 1130522267014070342) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 8707908128071660404772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1220741) (lf 3440993) (lf 8781695132953935151192) (lf 1220741)) (node (lf 130303739076749) (lf 9297978754052024352796) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9298167929425630068808) (lf 1712209) (lf 1712209)) (node (lf 7449944145) (lf 1153012773199069192) (lf 7449944145) (lf 7449944145))) (node (node (lf 95118293049477) (lf 900805692213452828) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685058197) (lf 9150503887250951602216) (lf 12685058197) (lf 12685058197)) (node (lf 8120901705) (lf 1071941932861472780) (lf 8120901705) (lf 8120901705)) (node (lf 140204310192311) (lf 7674584203072756809742) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870385950048390) (lf 918833290969448500) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056347) (lf 810743594733699118) (lf 2056347) (lf 2056347)) (node (lf 17248821457) (lf 1062939682415673380) (lf 17248821457) (lf 17248821457)) (node (lf 141304358887615) (lf 7969885235038023893014) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88859811120682653817520134) (lf 1144026463994478659) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 9298077846437966217268) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751456828358694338600) (lf 1062963871671484496) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326247) (lf 1153035864956862502) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 9150503880653881835548) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728659) (lf 9298167937122211463254) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 9002947931467330224136) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171597) (lf 819747494782369827) (lf 1171597) (lf 1171597)) (node (lf 12282388647) (lf 7527055302971760164908) (lf 12282388647) (lf 12282388647)) (node (lf 1558312547454173258) (lf 1044920335231418382) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 1693419988130267224) (lf 1153030365788028942) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1279072873654419468) (lf 963870381587218467) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12684992669) (lf 918829986595995694) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 1062940781927301158) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 9076861016248450646038) (lf 3162371) (lf 3162371))) (node (node (lf 26940786663461) (lf 1144050655733727352) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 1135007169977516086) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1130537661385048152) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 140751447654448) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 90119) (lf 3342663) (lf 9002947965552190685254) (lf 90119)) (node (lf 1400875) (lf 7527046286976412385308) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 963880277192015936) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1130537662861443182) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9814001136676590682123) (lf 3416479) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 3288703017) (lf 6715398561528040243240) (lf 3288703017) (lf 3288703017)) (node (lf 12618104419557713788998) (lf 972862740790706184) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712114405) (lf 7674584201973245181964) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946329107) (lf 963864889196724268) (lf 1946329107) (lf 1946329107)) (node (lf 12215287976) (lf 9371765739143089799212) (lf 12215287976) (lf 12215287976)) (node (lf 8389369933) (lf 1071941933398343700) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 1062930883168043028) (lf 1024123) (lf 1024123))) (node (node (lf 417827) (lf 136350381572160) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 9371909855430677545006) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876133) (lf 130852286480432) (lf 1876133) (lf 1876133)) (node (lf 3293453) (lf 8781541981979301953572) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 9002983999846767853648) (lf 2483101701)) (node (lf 33538393350181) (lf 7379508363183486566428) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832738445) (lf 1144037459110920256) (lf 14832738445) (lf 14832738445)) (node (lf 8523735087) (lf 1153002877594271752) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797121271134789636) (lf 756690503801831452) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64324987412517) (lf 963862685005905960) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076770979996205891734) (lf 738675560435449868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775538359) (lf 8560262104693537964044) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 450583) (lf 963865983540813870) (lf 450583) (lf 450583)) (node (lf 1548459) (lf 9298077842039919706156) (lf 1548459) (lf 1548459)) (node (lf 1585320401323098192) (lf 140754333909014) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 139104664527037) (lf 1153011674626949142) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517145063557) (lf 1135017065582231619) (lf 99517145063557) (lf 99517145063557)) (node (lf 5839069255) (lf 1008905279020466228) (lf 5839069255) (lf 5839069255)) (node (lf 16040911047) (lf 1130533262130511942) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 936839987327270950) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 9076861052532334362712) (lf 1543577607)) (node (lf 1062944631225090188) (lf 963856087936139292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 663625) (lf 9372081006510169096264) (lf 663625) (lf 663625)) (node (lf 7315726385) (lf 1044909887320358920) (lf 7315726385) (lf 7315726385))) (node (node (lf 7527046286980775231620) (lf 963856087936163868) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16443154581) (lf 9150548923247225389096) (lf 16443154581) (lf 16443154581)) (node (lf 16711885015) (lf 1107970729880502284) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957968232630) (lf 8781388847497343172622) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 5972877333) (lf 1008905279020367907) (lf 5972877333) (lf 5972877333)) (node (lf 4362575917) (lf 8264952088618760306734) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 140748495478820) (lf 827459) (lf 827459)) (node (lf 9445881521099197104318) (lf 8781587010278994346006) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005338443943) (lf 1135024764781297750) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 9298122882434240004148) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835899561) (lf 1098992668690514000) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506477) (lf 9076861025044543668262) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 9150548916650155622428) (lf 96218744414351) (lf 96218744414351)) (node (lf 2007251) (lf 9372063005305799114848) (lf 2007251) (lf 2007251)) (node (lf 68727597867123) (lf 8707836055084459556872) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1712271) (lf 918826693899681832) (lf 1712271) (lf 1712271)) (node (lf 12819292311) (lf 6715425585324827770924) (lf 12819292311) (lf 12819292311)) (node (lf 2056413) (lf 1130534357884059662) (lf 2056413) (lf 2056413)) (node (lf 141303956300009) (lf 1153035863346249742) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12684861589) (lf 1008906378532118582) (lf 12684861589) (lf 12684861589)) (node (lf 1564735) (lf 1135002771931004974) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1098969578946330662) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 747687701318516772) (lf 3293443) (lf 3293443))) (node (node (lf 57727649128487) (lf 6346436651858344083484) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147913) (lf 8265042165009354391606) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 140754334449752) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 140751984590896) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3539273) (lf 8707836089169320017990) (lf 1204357)) (node (lf 11745468587) (lf 9297933718055750565916) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386380) (lf 1144024264971190336) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1067481769849749676) (lf 140754334629998) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 7895990182247599030312) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419007622332438) (lf 1062934733338279944) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549813) (lf 936825693676109836) (lf 16980549813) (lf 16980549813))) (node (node (lf 3556941829) (lf 1116987276527599660) (lf 3556941829) (lf 3556941829)) (node (lf 16644473000) (lf 1008900880973955116) (lf 16644473000) (lf 16644473000)) (node (lf 15101305037) (lf 85222217875478) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 1153030366190682132) (lf 2089211) (lf 2089211))) (node (node (lf 1466531) (lf 138546787147840) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 9298276001523035996206) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 135250333057072) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 8707800041680603316260) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 8781695128555888640080) (lf 9463472261)) (node (lf 59926403915789) (lf 9297969746852769595420) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436399631) (lf 7896125307828606435400) (lf 5436399631) (lf 5436399631)) (node (lf 1144045712696983726) (lf 7969669054559328321544) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112710479093899) (lf 783712101566103580) (lf 112710479093899) (lf 112710479093899)) (node (lf 11363716799950764785700) (lf 1144006672785080360) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 53332287348809) (lf 891797947766325260) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775440087) (lf 6051207674188580175886) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5838659603) (lf 1135002774548742190) (lf 5838659603) (lf 5838659603)) (node (lf 1564843) (lf 9298122878036193493036) (lf 1564843) (lf 1564843)) (node (lf 193520556769360) (lf 137999715532836) (lf 193520556769360) (lf 193520556769360)) (node (lf 9445872513899808129212) (lf 891795194289455126) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526040113757855906) (lf 963882476215304259) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127007083520135) (lf 7527172400960118521908) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 1107994370387132486) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 1098969576328527910) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 9076861061328427384936) (lf 2617368583)) (node (lf 1433647) (lf 1144000075715313692) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 9371909871923351961676) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479536) (lf 8560181037701221892104) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 3154239499) (lf 1116978477548462108) (lf 3154239499) (lf 3154239499)) (node (lf 1499191) (lf 9298167911833444024360) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 738675560569667598) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 7674593210272011567118) (lf 2039929) (lf 2039929))) (node (node (lf 153937533648916) (lf 1116991671687995444) (lf 153937533648916) (lf 153937533648916)) (node (lf 4094074909) (lf 819750793988456494) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 891803996086911014) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358969569) (lf 8560262110191096102934) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 100617059360903) (lf 1117015863829921888) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 9298276004821570879540) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129425576) (lf 140751448268880) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506479) (lf 1062958370958917680) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 9371954881531346681884) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777813) (lf 698136016694919176) (lf 1777813) (lf 1777813)) (node (lf 66528306044981) (lf 9076861008551869251592) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 114358739894408) (lf 1008898686447255592) (lf 114358739894408) (lf 114358739894408)) (node (lf 16577388695) (lf 7896017206044386557996) (lf 16577388695) (lf 16577388695)) (node (lf 2056415) (lf 140754333843470) (lf 2056415) (lf 2056415)) (node (lf 16712130777) (lf 1153049057485979662) (lf 16712130777) (lf 16712130777))) (node (node (lf 8117414155484147122316) (lf 1135007169977540662) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 8265042160611307880494) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 140748629696550) (lf 7852630117) (lf 7852630117)) (node (lf 3482023) (lf 891802890870849572) (lf 3482023) (lf 3482023))) (node (node (lf 57727112224777) (lf 7379454319987958022172) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638143177) (lf 8265060179407863906358) (lf 15638143177) (lf 15638143177)) (node (lf 68726792478797) (lf 1130534363923857512) (lf 68726792478797) (lf 68726792478797)) (node (lf 3350935) (lf 140753058463792) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 9076843028238220197958) (lf 1335431)) (node (lf 15772016811) (lf 783712101364776988) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323595) (lf 1135019264605519936) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 5534653800828964536328) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888523) (lf 3441023) (lf 24740957888523) (lf 24740957888523)) (node (lf 12148170899) (lf 810740296198815784) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1098963530357309448) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827109511255) (lf 7674737324360576057356) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12147925139) (lf 1144008871808360492) (lf 12147925139) (lf 12147925139)) (node (lf 1007677) (lf 7527172396562072010796) (lf 1007677) (lf 1007677)) (node (lf 1810589) (lf 936831194120192022) (lf 1810589) (lf 1810589)) (node (lf 14020088513050675347516) (lf 1153040261795479572) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88253503491431971867082756) (lf 963880282359513160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369609417) (lf 7527091336166825705524) (lf 15369609417) (lf 15369609417)) (node (lf 7986798663) (lf 936857584546742342) (lf 7986798663) (lf 7986798663)) (node (lf 3391773) (lf 1153035864822644772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 9076861048134287851600) (lf 10000375941)) (node (lf 90673421238059478307602444) (lf 7527091322972686172188) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1504262754050588742) (lf 9150548940839411433544) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1144045712696983726) (lf 7674584199774221926408) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13758472325) (lf 819740898585133084) (lf 13758472325) (lf 13758472325)) (node (lf 12148170917) (lf 9298059825442386935848) (lf 12148170917) (lf 12148170917)) (node (lf 5973401673) (lf 1130522263121756172) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421687) (lf 1153003977508569102) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782145159) (lf 819754099167117364) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 9371954890327439704108) (lf 1466523) (lf 1466523)) (node (lf 17248821469) (lf 1130517866685792292) (lf 17248821469) (lf 17248821469)) (node (lf 1720444884832141374) (lf 1098960780235505686) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1368103) (lf 1117004865827602499) (lf 1368103) (lf 1368103)) (node (lf 126457260597382) (lf 9371846808334429126708) (lf 126457260597382) (lf 126457260597382)) (node (lf 8121032777) (lf 1130522267685158992) (lf 8121032777) (lf 8121032777)) (node (lf 3211559) (lf 7969930279830390702118) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3260777) (lf 1153052362329145452) (lf 4765048839)) (node (lf 61026184060967) (lf 9298059818845317169180) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 9298276018015710412876) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 7969930263337716285448) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 1144000075715338268) (lf 11745222795) (lf 11745222795)) (node (lf 11437260579116744491030) (lf 6641611587432091074604) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761939) (lf 891797947900542990) (lf 761939) (lf 761939)) (node (lf 66528306077785) (lf 140747018207246) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269907) (lf 1144013269854871604) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 8264961095818015064110) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 972868789379727398) (lf 1876131) (lf 1876131)) (node (lf 1157564759124410592) (lf 1153040261929697302) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8486285992611741450374) (lf 1144037461594194016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 918834384642506806) (lf 14564270279) (lf 14564270279)) (node (lf 1117020815994978472) (lf 1062968269717995608) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3424565) (lf 1044949469739221040) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11342520455) (lf 3375481) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260750) (lf 6641602578033813061672) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2007189) (lf 747682759421771784) (lf 2007189) (lf 2007189)) (node (lf 16712114419) (lf 666609713886167052) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570207763) (lf 783720904101576748) (lf 5570207763) (lf 5570207763)) (node (lf 135802505322663) (lf 9371756731943835041836) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 85222083657748) (lf 1728667) (lf 1728667)) (node (lf 16712114409) (lf 675621311187435540) (lf 16712114409) (lf 16712114409))) (node (node (lf 19193643022) (lf 109962102112320) (lf 19193643022) (lf 19193643022)) (node (lf 516143) (lf 7896125293534955274286) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 114359611818032) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 1062939679261065252) (lf 3178761) (lf 3178761))) (node (node (lf 11342766217) (lf 9150341751067296202780) (lf 11342766217) (lf 11342766217)) (node (lf 128107668906121) (lf 8265105215404137693238) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315497005) (lf 140754334580840) (lf 7315497005) (lf 7315497005)) (node (lf 3473729) (lf 1099009158747635760) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 8560226107782356140102) (lf 90117)) (node (lf 128104447385737) (lf 6715389547731715719196) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 9371954895824997842998) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 140753327317100) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 900812293645844612) (lf 3219847) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288719401) (lf 8264916056523206393896) (lf 3288719401) (lf 3288719401)) (node (lf 48934106488855) (lf 1130512367248523272) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028069) (lf 7969669056758351577100) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 900814488306475052) (lf 14161207443) (lf 14161207443)) (node (lf 16711606453) (lf 8264961094718503436332) (lf 16711606453) (lf 16711606453)) (node (lf 6510321741) (lf 1044920335634071572) (lf 6510321741) (lf 6510321741)) (node (lf 16712016089) (lf 738671705970737172) (lf 16712016089) (lf 16712016089))) (node (node (lf 303139) (lf 117653516083264) (lf 303139) (lf 303139)) (node (lf 139650796011694) (lf 8265105211006091182126) (lf 139650796011694) (lf 139650796011694)) (node (lf 15906676901) (lf 138004279394352) (lf 15906676901) (lf 15906676901)) (node (lf 3178765) (lf 7674737337554715590692) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3359063) (lf 8560262142076933308496) (lf 1089541)) (node (lf 24741897609229) (lf 9297942725255005323292) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432077) (lf 1144031961552699456) (lf 14027432077) (lf 14027432077)) (node (lf 8523735087) (lf 7305577260705321746440) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797112474035109892) (lf 109962102112323) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929043885775664726162) (lf 9297978760649094119464) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571270) (lf 698139315498287116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113038991888536552793096246) (lf 8560226075896518934540) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1237015) (lf 918829992434565166) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025017898) (lf 7896125292435443646508) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17114603743) (lf 1130534358420930582) (lf 17114603743) (lf 17114603743)) (node (lf 141304224719037) (lf 7674584207470803320854) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99517413531813) (lf 1117002669690388552) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679493) (lf 900818886352961588) (lf 1679493) (lf 1679493)) (node (lf 15638257863) (lf 1044943975603830854) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 8781695104366632828964) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1351813) (lf 3473761) (lf 9003056061838852423768) (lf 1351813)) (node (lf 130304812884109) (lf 9371765730346996776988) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223437) (lf 9371954905720602493000) (lf 6510223437) (lf 6510223437)) (node (lf 7449944113) (lf 891787497708060680) (lf 7449944113) (lf 7449944113))) (node (node (lf 112710479093893) (lf 918823944650850332) (lf 112710479093893) (lf 112710479093893)) (node (lf 16443220149) (lf 9298077839840896450600) (lf 16443220149) (lf 16443220149)) (node (lf 12691900407449987498056) (lf 1130534357749841932) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 135805189939383) (lf 7969732108252646506510) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117659959222406) (lf 918833285130903604) (lf 117659959222406) (lf 117659959222406)) (node (lf 9224227824150015983770) (lf 7379508373079091216430) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9445746397716005191888) (lf 1071946881670430756) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445881521099734106334) (lf 8560181045397803286550) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88859811120685952352403462) (lf 1008923970718318659) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 9371864822732938641460) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915945) (lf 1130533262801600592) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162411) (lf 8560262118987189125158) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 91277957880799342247591950) (lf 9298077833243826683932) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309215443) (lf 9298276023513268551766) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 9076734907762302648328) (lf 16309182643) (lf 16309182643))) (node (node (lf 14026924173) (lf 819747502097350696) (lf 14026924173) (lf 14026924173)) (node (lf 12282388631) (lf 7895990184446622285868) (lf 12282388631) (lf 12282388631)) (node (lf 1827037) (lf 1130531059349127182) (lf 1827037) (lf 1827037)) (node (lf 141303956300021) (lf 7969930266636251168782) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1279072875734867988) (lf 963870386754863158) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 16980091053) (lf 963865983540789294) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 1130533259983028262) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 1153051257046138902) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 1144050653250650179) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 1144014369366474806) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 1108004265991782488) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 1044953867785797680) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 9076734941847163109446) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 7895981168451274506268) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1008916274136809536) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 1108016360619688046) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 4362477613) (lf 783718698434543656) (lf 4362477613) (lf 4362477613)) (node (lf 12617969311018801217558) (lf 1130522262853320712) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16712114357) (lf 7969732107153134878732) (lf 16712114357) (lf 16712114357))) (node (node (lf 3556941843) (lf 963864884029186092) (lf 3556941843) (lf 3556941843)) (node (lf 16644489396) (lf 900814488306450476) (lf 16644489396) (lf 16644489396)) (node (lf 6241755165) (lf 140754333892628) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 140747420860436) (lf 1040507) (lf 1040507))) (node (node (lf 1351843) (lf 136347495456832) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 9150593962542034059310) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892455) (lf 138004682096688) (lf 1892455) (lf 1892455)) (node (lf 3424531) (lf 1153030367264423972) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 9076770976141740277840) (lf 1409392645)) (node (lf 26941055082509) (lf 7527082315773431414812) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 1135043453861691456) (lf 15906480269) (lf 15906480269)) (node (lf 140203773485231) (lf 675614714117668872) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537246859) (lf 774708756574732316) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412501) (lf 1008898681950699560) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061472918) (lf 747682759690207244) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204444672231) (lf 8707836057283482812428) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 712727) (lf 1008901984982138926) (lf 712727) (lf 712727)) (node (lf 1548443) (lf 9371864818334892130348) (lf 1548443) (lf 1548443)) (node (lf 1585320401323098192) (lf 747687708499165220) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445872513900345131228) (lf 747680004737122326) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517413499013) (lf 1144024267454660680) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912925767) (lf 1116991671687970868) (lf 6912925767) (lf 6912925767)) (node (lf 16040911015) (lf 1071965573368102982) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 972868784883105830) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 1153051261475323992) (lf 2617319431)) (node (lf 1062952877763674252) (lf 1008892084880932892) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 794705) (lf 8265105227498765598796) (lf 794705) (lf 794705)) (node (lf 7315529777) (lf 140746615554056) (lf 7315529777) (lf 7315529777))) (node (node (lf 1171471) (lf 1008895937198424092) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 9298122875837170237480) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509769) (lf 140747891376140) (lf 123709622509769) (lf 123709622509769)) (node (lf 9150697582724241866934) (lf 9002749776382260445198) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5972877321) (lf 1008905283517022260) (lf 5972877321) (lf 5972877321)) (node (lf 4362575901) (lf 9150395804158429397038) (lf 4362575901) (lf 4362575901)) (node (lf 827427) (lf 140754334023716) (lf 827427) (lf 827427)) (node (lf 9408965512754617893054) (lf 9002947939163911618582) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100616656707719) (lf 1135024762163740739) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 9371909858729212428340) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 1130537660848177232) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359023) (lf 936857579513495600) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3178869) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 9298122869240100470812) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728661) (lf 9372081019704308629600) (lf 1728661) (lf 1728661)) (node (lf 66528306159669) (lf 8781623031379431981064) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1155209) (lf 918826688061136936) (lf 1155209) (lf 1155209)) (node (lf 16577454263) (lf 810742495222071340) (lf 16577454263) (lf 16577454263)) (node (lf 1810587) (lf 1098963530759962638) (lf 1810587) (lf 1810587)) (node (lf 17249018103) (lf 8560262105793049591822) (lf 17249018103) (lf 17249018103))) (node (node (lf 12684861581) (lf 1116992774085738550) (lf 12684861581) (lf 12684861581)) (node (lf 4362592311) (lf 1144009971319963694) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 1130537658029604902) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 7674593222366639472676) (lf 3326211) (lf 3326211))) (node (node (lf 57727112241161) (lf 6420223628153316507676) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564335817) (lf 9298059833138968330294) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023324234301610) (lf 1062977065811017832) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440955) (lf 1062977062656868400) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 8781623065464292442182) (lf 1335429)) (node (lf 11611234443) (lf 9371720694350722990108) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 963882476215304256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 140754334679156) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13624500363) (lf 3359103) (lf 13624500363) (lf 13624500363)) (node (lf 7717953587) (lf 8264925063722461151272) (lf 7717953587) (lf 7717953587)) (node (lf 119311441748119) (lf 1130533257969762312) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298276040563618513076) (lf 972854491231944716) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29139004465157) (lf 1135001675037114412) (lf 29139004465157) (lf 29139004465157)) (node (lf 516157) (lf 1116987273641459756) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 137998776008726) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 7969930269934786052116) (lf 2056435) (lf 2056435))) (node (node (lf 1351717) (lf 139648916504640) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 9372062977818008420398) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 138005219033136) (lf 7986864231) (lf 7986864231)) (node (lf 3473689) (lf 8781587017975575740452) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 9003056057440805912656) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 9371756723147742019612) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449747471) (lf 9150503904843137646664) (lf 7449747471) (lf 7449747471)) (node (lf 131407344877742) (lf 8781325793804024987656) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112711552835723) (lf 810737553593761820) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716799950764785684) (lf 7896107275837910876200) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66526963769431) (lf 936833944040112140) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775440055) (lf 7305586271203111387150) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47832446984211) (lf 1135002771931029550) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564827) (lf 9371909854331165917228) (lf 1564827) (lf 1564827)) (node (lf 15101321433) (lf 891802896575283236) (lf 15101321433) (lf 15101321433)) (node (lf 9335178535360133824700) (lf 936831191234248726) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412490009117514285188) (lf 1008918477656555596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044231) (lf 7896107282434980642868) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 140750777180230) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 140748628820006) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 1153051262549065832) (lf 4764852231)) (node (lf 26941189349415) (lf 7896107269240841109532) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432137) (lf 9150593979034708475980) (lf 14027432137) (lf 14027432137)) (node (lf 1657385143260282928) (lf 8707754990291166740488) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3154239495) (lf 1134996726765027356) (lf 3154239495) (lf 3154239495)) (node (lf 30239992635415) (lf 9371954888128416448552) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 747682759824424974) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393833) (lf 8781397854696597929998) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 153937533648904) (lf 1135006073083625524) (lf 153937533648904) (lf 153937533648904)) (node (lf 8389107765) (lf 7379517380278345973806) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 1130512369261789222) (lf 1892581) (lf 1892581)) (node (lf 141304224751841) (lf 8707836062781040951318) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 127005875364007) (lf 1117015860944044099) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 9372062981116543303732) (lf 57730333745161) (lf 57730333745161)) (node (lf 1049465172316979368) (lf 140754334384208) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3522863) (lf 1107994367903711280) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4899020807) (lf 3277175) (lf 4899020807) (lf 4899020807)) (node (lf 855780147877691534) (lf 9372062967922403770396) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443449493) (lf 698139315229851656) (lf 16443449493) (lf 16443449493)) (node (lf 68727329300533) (lf 1153051256106614792) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1204243) (lf 1116985077504344104) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 8264952087519248678956) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 698140415546802196) (lf 1826971) (lf 1826971)) (node (lf 141303956283625) (lf 9076861011850404134926) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 157234323701774) (lf 1144014371850010678) (lf 157234323701774) (lf 157234323701774)) (node (lf 4228309039) (lf 9150485876150976970798) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 140754334040102) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 936838887815643172) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128457) (lf 7527028272577902870556) (lf 57727649128457) (lf 57727649128457)) (node (lf 14564270217) (lf 9150503894947532996662) (lf 14564270217) (lf 14564270217)) (node (lf 7315693645) (lf 1099005862830047336) (lf 7315693645) (lf 7315693645)) (node (lf 3375425) (lf 1071986461069115440) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1153049061244076102) (lf 1204363)) (node (lf 8633859947400709554314) (lf 7379481341585722294300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906480331) (lf 1144026463994478656) (lf 15906480331) (lf 15906480331)) (node (lf 909419) (lf 7674476113383164837896) (lf 909419) (lf 909419))) (node (node (lf 42333143932939) (lf 3473791) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308936883) (lf 7527082322370501181480) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 1107970729612066824) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827109511223) (lf 7969885229540465754124) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 99516339626117) (lf 810743593928343587) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 7896107278036934131756) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 1044920335768289302) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675216444) (lf 8781695095570539806740) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274414894044227608610) (lf 963880277192015939) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13758963845) (lf 8264961099116549947444) (lf 13758963845) (lf 13758963845)) (node (lf 7986798631) (lf 936857582399258694) (lf 7986798631) (lf 7986798631)) (node (lf 3440925) (lf 8560262117887677497380) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 1153051260938453072) (lf 11074117765)) (node (lf 95119232770189) (lf 7896026204447548293148) (lf 95119232770189) (lf 95119232770189)) (node (lf 1504246260973486094) (lf 9298122893429356281928) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7449976937) (lf 1153011673687425032) (lf 7449976937) (lf 7449976937))) (node (node (lf 11611119757) (lf 89620667170844) (lf 11611119757) (lf 11611119757)) (node (lf 12148170901) (lf 9371846801737359360040) (lf 12148170901) (lf 12148170901)) (node (lf 8120901719) (lf 1044920335097200652) (lf 8120901719) (lf 8120901719)) (node (lf 135805995245751) (lf 6125057700878335901710) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100065692762246) (lf 98966985769012) (lf 100065692762246) (lf 100065692762246)) (node (lf 2056371) (lf 9372062976718496792620) (lf 2056371) (lf 2056371)) (node (lf 141302345441489) (lf 972867689868099620) (lf 141302345441489) (lf 141302345441489)) (node (lf 1720444884832075838) (lf 1107967979624464406) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 56628003266567) (lf 1135019267223158860) (lf 56628003266567) (lf 56628003266567)) (node (lf 1035945575462789254) (lf 7896125296833490157620) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8121032745) (lf 1044949473161969744) (lf 8121032745) (lf 8121032745)) (node (lf 3227943) (lf 8560226090190170095654) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9076897092324469669996) (lf 9597689991)) (node (lf 61026184060943) (lf 9371846795140289593372) (lf 61026184060943) (lf 61026184060943)) (node (lf 7718232147) (lf 9372062994310682837068) (lf 7718232147) (lf 7718232147)) (node (lf 7986913395) (lf 8560226073697495678984) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 774711505823563816) (lf 11745222791) (lf 11745222791)) (node (lf 11437512784544503578646) (lf 6715398563727063498796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761931) (lf 936833944174329870) (lf 761931) (lf 761931)) (node (lf 1693419988264583272) (lf 7674737325460087685134) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269899) (lf 100066497396790) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 9150404811357684154414) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 1130522264866586662) (lf 1925351) (lf 1925351)) (node (lf 141304291885280) (lf 8781695096670051434518) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 8486322021408760414342) (lf 1144037459110920259) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012103) (lf 963870381587300406) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 1130533263338471512) (lf 1925227) (lf 1925227)) (node (lf 3506485) (lf 1062963868517138480) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13490004103) (lf 3424633) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176664227982) (lf 774711499179786280) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269854691476) (lf 1130494775062216712) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 136905641320629) (lf 7674512144379207122956) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10109185075051545919507) (lf 810742501865848876) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 135802505322647) (lf 819749694476828716) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056395) (lf 137998641790996) (lf 2056395) (lf 2056395)) (node (lf 16712114393) (lf 7674521155976508391444) (lf 16712114393) (lf 16712114393))) (node (node (lf 157234323701774) (lf 109955995164736) (lf 157234323701774) (lf 157234323701774)) (node (lf 1040447) (lf 8265060175009817395246) (lf 1040447) (lf 1040447)) (node (lf 1908965) (lf 138002668585008) (lf 1908965) (lf 1908965)) (node (lf 3211529) (lf 1071946878650023972) (lf 3211529) (lf 3211529))) (node (node (lf 15637749927) (lf 9297915703657241051164) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769480) (lf 9150548930943806783542) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792429645) (lf 1130534364192292972) (lf 68726792429645) (lf 68726792429645)) (node (lf 3506497) (lf 140753461166128) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 8707800060372300988486) (lf 286725)) (node (lf 15637749897) (lf 774704902110019612) (lf 15637749897) (lf 15637749897)) (node (lf 15772246155) (lf 9298276005921082507318) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 140754334613612) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 4362477615) (lf 9297933724652820332584) (lf 4362477615) (lf 4362477615)) (node (lf 65426915254295) (lf 936833943771676680) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980582645) (lf 1153003977374351372) (lf 16980582645) (lf 16980582645))) (node (node (lf 7748434236364146507923) (lf 918828892922937388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711606441) (lf 9150404810258172526636) (lf 16711606441) (lf 16711606441)) (node (lf 8389402717) (lf 1130531059751780372) (lf 8389402717) (lf 8389402717)) (node (lf 9445854497302812360920) (lf 7674584206371291693076) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 319523) (lf 123156241842240) (lf 319523) (lf 319523)) (node (lf 1441187619047702576) (lf 9150548926545760272430) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2007269) (lf 129752774836272) (lf 2007269) (lf 2007269)) (node (lf 3195149) (lf 8560181053094384680996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3408215) (lf 8707836094666878156880) (lf 872488965)) (node (lf 59926403964965) (lf 6715425576528734748700) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323533) (lf 1117015860944044096) (lf 130306155323533) (lf 130306155323533)) (node (lf 909359) (lf 7674512142180183867400) (lf 909359) (lf 909359))) (node (node (lf 9887797121270128132100) (lf 136350381572163) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 900812289283194920) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 1130484879725854732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204444672243) (lf 8707800028486463782924) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 188435) (lf 918829986596020270) (lf 188435) (lf 188435)) (node (lf 1564861) (lf 8265060173910305767468) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 140747891458070) (lf 17114587351) (lf 17114587351)) (node (lf 141304224653533) (lf 7969732112650693017622) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 95119098552453) (lf 1117002666804314179) (lf 95119098552453) (lf 95119098552453)) (node (lf 125358017413252) (lf 918833285130879028) (lf 125358017413252) (lf 125358017413252)) (node (lf 15638257831) (lf 1130531063107223622) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 1153049058962374692) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3490145) (lf 9076843038133824847960) (lf 1105927)) (node (lf 846771849111306380) (lf 900805692213428252) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 663629) (lf 9298276015816687157320) (lf 663629) (lf 663629)) (node (lf 7449747505) (lf 936823494652854280) (lf 7449747505) (lf 7449747505))) (node (node (lf 112711552835717) (lf 918820090991370268) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148056213) (lf 9371864816135868874792) (lf 12148056213) (lf 12148056213)) (node (lf 15101272279) (lf 1098963530625744908) (lf 15101272279) (lf 15101272279)) (node (lf 9372063017957968363734) (lf 8560027918612425900046) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 963870385950048390) (lf 963869287243235380) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 7527082325669036064814) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 1098968479434702884) (lf 843877) (lf 843877)) (node (lf 9445881521099734106302) (lf 1153030366324899862) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100617059377319) (lf 1117010366271782998) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 8265105214304626065460) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608430249) (lf 1071971070926241872) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391789) (lf 8707908129171172032550) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 9371864809538799108124) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 9372062999808240975958) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 1153035862943596552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171593) (lf 92369916002344) (lf 1171593) (lf 1171593)) (node (lf 16577388723) (lf 8264925065921484406828) (lf 16577388723) (lf 16577388723)) (node (lf 1810643) (lf 1062934733740933134) (lf 1810643) (lf 1810643)) (node (lf 136905775554793) (lf 8560226076996030562318) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1279072875734867980) (lf 963870381587324982) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 16980091037) (lf 1008901980485582894) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 1071947981182058534) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 1153052356557783062) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241189) (lf 1144052854756982908) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906183) (lf 7527172402059630149686) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 1130538760896692312) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 1062968266563715120) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1153035867104346182) (lf 1106053)) (node (lf 3020251147) (lf 8264916049926136627228) (lf 3020251147) (lf 3020251147)) (node (lf 12249124504285802504266) (lf 1117002666804314176) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1135037413930598604) (lf 1130538762373087342) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476770955) (lf 3473789) (lf 11476770955) (lf 11476770955)) (node (lf 4362477609) (lf 7379481348182792060968) (lf 4362477609) (lf 4362477609)) (node (lf 12618104419557713788950) (lf 1044920334828765192) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980549861) (lf 9002749775282748817420) (lf 16980549861) (lf 16980549861))) (node (node (lf 29139004465171) (lf 1008900885470511148) (lf 29139004465171) (lf 29139004465171)) (node (lf 136351657132200) (lf 918828887084367916) (lf 136351657132200) (lf 136351657132200)) (node (lf 8389369885) (lf 738675561106538518) (lf 8389369885) (lf 8389369885)) (node (lf 1007723) (lf 7674737328758622568468) (lf 1007723) (lf 1007723))) (node (node (lf 1368227) (lf 138546787123235) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 9298167915131978907694) (lf 175926223028272) (lf 175926223028272)) (node (lf 7986815079) (lf 134150821412912) (lf 7986815079) (lf 7986815079)) (node (lf 3375385) (lf 7969930278730879074340) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 1153040265822011472) (lf 2483134469)) (node (lf 59926672416805) (lf 8264952078723155656732) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132620) (lf 1144050653250650176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452463) (lf 7305586267904576503816) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11610988683) (lf 774704902311346204) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 1116985074618204200) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 85221546786828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672215) (lf 1153049057351761932) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 5838921751) (lf 1008901980485607470) (lf 5838921751) (lf 5838921751)) (node (lf 2056381) (lf 8265105209906579554348) (lf 2056381) (lf 2056381)) (node (lf 193520556802136) (lf 1130494776941264932) (lf 193520556802136) (lf 193520556802136)) (node (lf 9445872513900345131196) (lf 7674593214670058078230) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229502117) (lf 1144024264971190339) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 1135006070465888308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1130534361642156102) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 1044926379994775590) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 1153052360986968152) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 1116978477548437532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448841) (lf 9150548943038434689100) (lf 5436448841) (lf 5436448841)) (node (lf 7047094321) (lf 7674737322161552801800) (lf 7047094321) (lf 7047094321))) (node (node (lf 3154239499) (lf 1008892084880957468) (lf 3154239499) (lf 3154239499)) (node (lf 134702322458773) (lf 9371909852132142661672) (lf 134702322458773) (lf 134702322458773)) (node (lf 136904298930391) (lf 140754333827084) (lf 136904298930391) (lf 136904298930391)) (node (lf 9372063017957162926262) (lf 9076536752677232869390) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5972860937) (lf 1008905279020490804) (lf 5972860937) (lf 5972860937)) (node (lf 8389140541) (lf 9297969756748374245422) (lf 8389140541) (lf 8389140541)) (node (lf 843843) (lf 91269867372582) (lf 843843) (lf 843843)) (node (lf 141304359002361) (lf 9076734915458884042774) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 127005875314855) (lf 1144031964036055126) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333810761) (lf 9298167918430513791028) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835670185) (lf 1107999867945271376) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408175) (lf 972886377069330480) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3195253) (lf 13356032135) (lf 13356032135)) (node (lf 105015105872015) (lf 9371909845535072895004) (lf 105015105872015) (lf 105015105872015)) (node (lf 1810649) (lf 9372081032898448162936) (lf 1810649) (lf 1810649)) (node (lf 68727329415221) (lf 1153040260990173192) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1712269) (lf 963862690173468712) (lf 1712269) (lf 1712269)) (node (lf 12282290327) (lf 7379508371979579588652) (lf 12282290327) (lf 12282290327)) (node (lf 1827027) (lf 1107970730014720014) (lf 1827027) (lf 1827027)) (node (lf 136905775456473) (lf 8781623034677966864398) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14832345229) (lf 1116992771199623222) (lf 14832345229) (lf 14832345229)) (node (lf 4362592303) (lf 7527172397661583638574) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 1107976778201088038) (lf 7852597349) (lf 7852597349)) (node (lf 3416479) (lf 7969741127546529169444) (lf 3416479) (lf 3416479))) (node (node (lf 26940786647049) (lf 6641584557038233780252) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638077641) (lf 9371846809433940754486) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 1130533264412213352) (lf 1941613) (lf 1941613)) (node (lf 3473723) (lf 1071984262045827120) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1153040265150922822) (lf 1138823)) (node (lf 15772000427) (lf 6641611578635998052380) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153036) (lf 1008918473160097856) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298226494919463764140) (lf 140754334695542) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691405331) (lf 9150368779262130241576) (lf 3691405331) (lf 3691405331)) (node (lf 122610110881943) (lf 1071941932593037320) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 1098955282677366796) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 1135001672419401772) (lf 99516339626131) (lf 99516339626131)) (node (lf 499763) (lf 1135001672419377196) (lf 499763) (lf 499763)) (node (lf 1810637) (lf 891797948437413910) (lf 1810637) (lf 1810637)) (node (lf 2056427) (lf 1153035863748902932) (lf 2056427) (lf 2056427))) (node (node (lf 29140078370853) (lf 139646432993344) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 9372080992216517935150) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 17181138992) (lf 7449927751) (lf 7449927751)) (node (lf 3522841) (lf 9002947946860493013028) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 1153049061915164752) (lf 11074084997)) (node (lf 90673421184014633310388236) (lf 819740898383806492) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5033746447) (lf 9371864833728054919240) (lf 5033746447) (lf 5033746447)) (node (lf 139654017663150) (lf 1153003977105915912) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10537246853) (lf 810733699330375708) (lf 10537246853) (lf 10537246853)) (node (lf 11363716796102272647188) (lf 8265042157312772997160) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510288983) (lf 1130517865075179532) (lf 6510288983) (lf 6510288983)) (node (lf 136905775308983) (lf 7674521152677973508110) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5838921751) (lf 1144009973803499566) (lf 5838921751) (lf 5838921751)) (node (lf 2056383) (lf 9150593961442522431532) (lf 2056383) (lf 2056383)) (node (lf 15101321425) (lf 1130512369127571492) (lf 15101321425) (lf 15101321425)) (node (lf 2089087) (lf 972859988790083606) (lf 2089087) (lf 2089087))) (node (node (lf 8412526037914533249156) (lf 1008918473160097859) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126458200129735) (lf 9150485879449511854132) (lf 126458200129735) (lf 126458200129735)) (node (lf 1908841) (lf 140754334302278) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 7674737338654227218470) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 1153052362060709992) (lf 2617434119)) (node (lf 26941189349391) (lf 8265042150715703230492) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101206733) (lf 9298167931624653324364) (lf 15101206733) (lf 15101206733)) (node (lf 1657385142991847472) (lf 8781541966586139164680) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 122887) (lf 1134992876326379548) (lf 122887) (lf 122887)) (node (lf 34638307581975) (lf 9298275998224501112872) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930377) (lf 85221681004558) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440393817) (lf 1153012773601722382) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 153937533632520) (lf 1135006070465912884) (lf 153937533632520) (lf 153937533632520)) (node (lf 4094009373) (lf 7527091332868290822190) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 936839992360697894) (lf 1925349) (lf 1925349)) (node (lf 1157564759124410592) (lf 8781623039076013375510) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 127005338427527) (lf 1135030262339436640) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101532535098593321030) (lf 9372080995515052818484) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 9150634525732254580904) (lf 1044953871208480856) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375413) (lf 140750776483888) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4899282953) (lf 3309943) (lf 4899282953) (lf 4899282953)) (node (lf 1071961176664260774) (lf 9372080982320913285148) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2007261) (lf 698140414741495816) (lf 2007261) (lf 2007261)) (node (lf 13724918087124272316468) (lf 1153052355618258952) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1543675923) (lf 1134999476013858856) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 9150395803058917769260) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 738675560972320788) (lf 1728715) (lf 1728715)) (node (lf 17249018101) (lf 6051207677487115059220) (lf 17249018101) (lf 17249018101))) (node (node (lf 19193315342) (lf 1144014369366499382) (lf 19193315342) (lf 19193315342)) (node (lf 516151) (lf 9298059828740921819182) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 108862053597232) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 972867685371478052) (lf 3547567) (lf 3547567))) (node (node (lf 11342766245) (lf 7895963154052764991516) (lf 11342766245) (lf 11342766245)) (node (lf 15638012041) (lf 9298077847537477845046) (lf 15638012041) (lf 15638012041)) (node (lf 8389501005) (lf 1108013062084804712) (lf 8389501005) (lf 8389501005)) (node (lf 3408193) (lf 1108015258624950320) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 9076861042636729712710) (lf 1335435)) (node (lf 1417261) (lf 7527055294175667142684) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 1008923970718318656) (lf 13758980237) (lf 13758980237)) (node (lf 909415) (lf 7969624018563054534664) (lf 909415) (lf 909415))) (node (node (lf 42333143932933) (lf 3506559) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282388627) (lf 8264952085320225423400) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 140747891343368) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440148023) (lf 8560181039900245147660) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10537312389) (lf 95668450885678) (lf 10537312389) (lf 10537312389)) (node (lf 516139) (lf 9150485875051465343020) (lf 516139) (lf 516139)) (node (lf 14832738461) (lf 1130531059885998102) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050138345532) (lf 1153049057888632852) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274378863047984037892) (lf 1008916274136809507) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1876169) (lf 9150404814656219037748) (lf 1876169) (lf 1876169)) (node (lf 6912794663) (lf 1130517868967493702) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 8707836070477622345764) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155205) (lf 3375457) (lf 1153052360450097232) (lf 1155205)) (node (lf 130303739125925) (lf 8264961085922410414108) (lf 130303739125925) (lf 130303739125925)) (node (lf 1504262754050588686) (lf 9371909869724328706120) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7449976913) (lf 747672308155727880) (lf 7449976913) (lf 7449976913))) (node (node (lf 13758603405) (lf 85766403784732) (lf 13758603405) (lf 13758603405)) (node (lf 99517816152213) (lf 7896125290236420390952) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 1130531059214909452) (lf 6510288969) (lf 6510288969)) (node (lf 140204310323415) (lf 738668407435853838) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117657878806662) (lf 900818892459933748) (lf 117657878806662) (lf 117657878806662)) (node (lf 1400987) (lf 9372080991117006307372) (lf 1400987) (lf 1400987)) (node (lf 15101272273) (lf 1044925283906158628) (lf 15101272273) (lf 15101272273)) (node (lf 141304358953199) (lf 140747555078166) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88858040197222780681601030) (lf 1135019264605519939) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 126458200121478) (lf 8265060178308352278580) (lf 126458200121478) (lf 126458200121478)) (node (lf 7047028777) (lf 1044949471014486096) (lf 7047028777) (lf 7047028777)) (node (lf 3260711) (lf 8781587019075087368230) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 1153056760375722092) (lf 10134560903)) (node (lf 25841409253391) (lf 7896125283639350624284) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761491) (lf 9372081008709192351820) (lf 1761491) (lf 1761491)) (node (lf 16577896691) (lf 8707800026287440527368) (lf 16577896691) (lf 16577896691))) (node (node (lf 95667109314694) (lf 774711499381112872) (lf 95667109314694) (lf 95667109314694)) (node (lf 11437512780695877238806) (lf 783720897457799212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1007709) (lf 1130517865209397262) (lf 1007709) (lf 1007709)) (node (lf 1693419988264583256) (lf 7969885230639977381902) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1286173) (lf 100060054945846) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 9297978763947629002798) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 1044926383417786406) (lf 1990887) (lf 1990887)) (node (lf 141304291852512) (lf 9076843001849941131286) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 8486322024707295297670) (lf 1135043456478969976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 1008906378532094006) (lf 13490512009) (lf 13490512009)) (node (lf 7449976939) (lf 1071975468972752984) (lf 7449976939) (lf 7449976939)) (node (lf 3522869) (lf 1071971067906097200) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11342520453) (lf 3449251) (lf 11342520453) (lf 11342520453)) (node (lf 8781505959233624260750) (lf 7379472340983537303592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 85221278351368) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 7969660049559096819724) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 94568939257900) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 7379517379178834346028) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 891797948303196180) (lf 1663131) (lf 1663131)) (node (lf 141303956185305) (lf 7969669061156398088212) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1843357) (lf 112161125400640) (lf 1843357) (lf 1843357)) (node (lf 12819292335) (lf 9150503890549486485550) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 118757658394672) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 1098968476816900132) (lf 3293449) (lf 3293449))) (node (node (lf 128104447402121) (lf 9371702679952213475356) (lf 128104447402121) (lf 128104447402121)) (node (lf 630859) (lf 9298122883533751631926) (lf 630859) (lf 630859)) (node (lf 68726792233005) (lf 1099008061853302892) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522881) (lf 140753863868464) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 8781587036667273412678) (lf 548869)) (node (lf 1044928033423917192) (lf 7379472334386467536924) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128656552321162) (lf 918844280247222336) (lf 128656552321162) (lf 128656552321162)) (node (lf 139104127590573) (lf 1099009161364930670) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2885787659) (lf 3391869) (lf 2885787659) (lf 2885787659)) (node (lf 35737416605737) (lf 9371720700947792756776) (lf 35737416605737) (lf 35737416605737)) (node (lf 65426780905495) (lf 1130517864806744072) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028021) (lf 7305649320498383061004) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220629) (lf 918828887084392492) (lf 1220629) (lf 1220629)) (node (lf 16711590057) (lf 9297978762848117375020) (lf 16711590057) (lf 16711590057)) (node (lf 6510321693) (lf 1062934734143586324) (lf 6510321693) (lf 6510321693)) (node (lf 2056315) (lf 972858889278455828) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 123151745310784) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 9298122879135705120814) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 138004547862576) (lf 16443547813) (lf 16443547813)) (node (lf 3244301) (lf 8707755005684329529380) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 8781623070961850581072) (lf 1409359877)) (node (lf 59926403964941) (lf 810733699129049116) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906611405) (lf 1135030259721961536) (lf 15906611405) (lf 15906611405)) (node (lf 7449960495) (lf 8781316786604770230280) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887797121271134789642) (lf 756694358065217564) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 29140480991253) (lf 918826688061112360) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 698140415009931276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775538391) (lf 1153035863212032012) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 188423) (lf 963865988708352046) (lf 188423) (lf 188423)) (node (lf 1548467) (lf 9150503889449974857772) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 140747555692566) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 9076536757075279380502) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905692598437) (lf 1135017068199903304) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 963869282075672628) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1062958374113345606) (lf 16577847527) (lf 16577847527)) (node (lf 3440927) (lf 9076861023945032040484) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1153049062452035672) (lf 1006706695)) (node (lf 1062952877763674276) (lf 918820090991345692) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223433) (lf 9372062992111659581512) (lf 6510223433) (lf 6510223433)) (node (lf 7315726417) (lf 972852292208689160) (lf 7315726417) (lf 7315726417))) (node (node (lf 112711552966797) (lf 963859940924637212) (lf 112711552966797) (lf 112711552966797)) (node (lf 16443154597) (lf 8265105207707556298792) (lf 16443154597) (lf 16443154597)) (node (lf 14564384969) (lf 1130537656284774412) (lf 14564384969) (lf 14564384969)) (node (lf 9372063017957968363702) (lf 8707601871202370748430) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1543675913) (lf 963869282075697204) (lf 1543675913) (lf 1543675913)) (node (lf 4362575925) (lf 7896017207143898185774) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 1107975678689460260) (lf 942181) (lf 942181)) (node (lf 9445881521099733975230) (lf 7969930271034297679894) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 96218610196615) (lf 1117010363385823299) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745223) (lf 9150548929844295155764) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835899593) (lf 1130534362313244752) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457325) (lf 1153049059096592422) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 8265105201110486532124) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1777875) (lf 9372081014206750490710) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 8560262102494514708488) (lf 2007157) (lf 2007157))) (node (node (lf 14026924169) (lf 900812295390167080) (lf 14026924169) (lf 14026924169)) (node (lf 12819292327) (lf 9297942734051098345516) (lf 12819292327) (lf 12819292327)) (node (lf 1810635) (lf 1071941932995690510) (lf 1810635) (lf 1810635)) (node (lf 16712130805) (lf 8781587005880947834894) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537312397) (lf 1008906383028650038) (lf 10537312397) (lf 10537312397)) (node (lf 1135011022027194524) (lf 1116988373153087534) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1089999768121016482) (lf 1130534359494672422) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3219847) (lf 1153055655092715542) (lf 3219847) (lf 3219847))) (node (node (lf 26940786663433) (lf 1144052852273938499) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502125705) (lf 7896107283534492270646) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 140751985139800) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 1108004263508508720) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 8560262136579375169606) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 9150359765465805717532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249052440094493458444) (lf 1135017065582231616) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1135037413930598572) (lf 140753461534830) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 7527055300772736909352) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713690646) (lf 1130531058946473992) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 139104664461493) (lf 891789696731316236) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3557007381) (lf 1008900880973979692) (lf 3557007381) (lf 3557007381)) (node (lf 16644489384) (lf 963864884029161516) (lf 16644489384) (lf 16644489384)) (node (lf 1843421) (lf 747682760361295894) (lf 1843421) (lf 1843421)) (node (lf 2072827) (lf 8781541973183208931348) (lf 2072827) (lf 2072827))) (node (node (lf 1400995) (lf 138549404860480) (lf 1400995) (lf 1400995)) (node (lf 175926223011888) (lf 9371954891426951331886) (lf 175926223011888) (lf 175926223011888)) (node (lf 7047274567) (lf 138005084799024) (lf 7047274567) (lf 7047274567)) (node (lf 3408153) (lf 8560226089090658467876) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 8707908152260916215888) (lf 2483200005)) (node (lf 59926672416781) (lf 9150395794262824747036) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747527) (lf 1144052852273938496) (lf 7449747527) (lf 7449747527)) (node (lf 139654017663206) (lf 7674521149379438624776) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13758472331) (lf 783715955829489692) (lf 13758472331) (lf 13758472331)) (node (lf 11363464594523139899412) (lf 1134999473396121640) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1777753) (lf 137998104920076) (lf 1777753) (lf 1777753)) (node (lf 140204444672183) (lf 9076861010750892507148) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3691175955) (lf 1116988376039227438) (lf 3691175955) (lf 3691175955)) (node (lf 1564851) (lf 9150548925446248644652) (lf 1564851) (lf 1564851)) (node (lf 193520556802128) (lf 90170355744804) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445872513900345000124) (lf 1153012774138593302) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905692565637) (lf 963882481382768716) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 1144013269854847028) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 1130537660177088582) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 1062940778772693030) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3260771) (lf 8781713156148537688168) (lf 1543626759)) (node (lf 1062952877763625100) (lf 1134992876326354972) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223437) (lf 9298122895628379537484) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479568) (lf 7969885227341442498568) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 122891) (lf 1116982328255512604) (lf 122891) (lf 122891)) (node (lf 9002857884217955877012) (lf 9150593959243499175976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 698140415144149006) (lf 15101272265) (lf 15101272265)) (node (lf 9372058511608756486326) (lf 1153011674090078222) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 153933104447496) (lf 1116991674574110772) (lf 153933104447496) (lf 153933104447496)) (node (lf 4094074925) (lf 9371756733043346669614) (lf 4094074925) (lf 4094074925)) (node (lf 843811) (lf 137999849750566) (lf 843811) (lf 843811)) (node (lf 141304359002337) (lf 1153035863883120662) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 127004935774343) (lf 1144031961552699459) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933703852041) (lf 9371954894725486215220) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117020816129425608) (lf 1130538760359821392) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457327) (lf 1044943972181000240) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 3211639) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 9298167905236374257692) (lf 131404458746023) (lf 131404458746023)) (node (lf 2007257) (lf 698134917183275016) (lf 2007257) (lf 2007257)) (node (lf 68727597867061) (lf 1153049057083326472) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1712265) (lf 963862685005930536) (lf 1712265) (lf 1712265)) (node (lf 16577388711) (lf 7527082324569524437036) (lf 16577388711) (lf 16577388711)) (node (lf 1827019) (lf 140747891392526) (lf 1827019) (lf 1827019)) (node (lf 16712130793) (lf 1153040261392826382) (lf 16712130793) (lf 16712130793))) (node (node (lf 14832607389) (lf 1135007172595253302) (lf 14832607389) (lf 14832607389)) (node (lf 532543) (lf 7896107279136445759534) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 1130538757541249062) (lf 7047258149) (lf 7047258149)) (node (lf 3449251) (lf 1153012775078117412) (lf 3449251) (lf 3449251))) (node (node (lf 57727649128485) (lf 6715371533333206204444) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027399305) (lf 7896125297933001785398) (lf 14027399305) (lf 14027399305)) (node (lf 8389501035) (lf 1071984265065775208) (lf 8389501035) (lf 8389501035)) (node (lf 3506491) (lf 1099005860212703280) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 8781695123058330501190) (lf 1204359)) (node (lf 11745452171) (lf 6715398554930970476572) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285802504204) (lf 1117004865827602496) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1135037413527748780) (lf 5460866824533992112136) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 9371729708147047514152) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 1130534357481406472) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827109511271) (lf 140746883989516) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 10537312403) (lf 1144008874291871788) (lf 10537312403) (lf 10537312403)) (node (lf 499755) (lf 1144008871808335916) (lf 499755) (lf 499755)) (node (lf 2072797) (lf 936833944711200790) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 8707836061681529323540) (lf 2072701) (lf 2072701))) (node (node (lf 29140078338053) (lf 918844280247222339) (lf 29140078338053) (lf 29140078338053)) (node (lf 1679561) (lf 819754092523339828) (lf 1679561) (lf 1679561)) (node (lf 7449927719) (lf 17181925424) (lf 7449927719) (lf 7449927719)) (node (lf 3375389) (lf 9076734923155465437220) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122437) (lf 3490139) (lf 8781713142954398154832) (lf 1122437)) (node (lf 90673421238059478307651596) (lf 7379517370382741323804) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449665551) (lf 8265105225299742343240) (lf 7449665551) (lf 7449665551)) (node (lf 139654017630382) (lf 738665108900970504) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11610988677) (lf 819744752848519196) (lf 11610988677) (lf 11610988677)) (node (lf 11363716799950764670996) (lf 9150485872852442087464) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 66526426882121) (lf 972862741059141644) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310421719) (lf 7969669057857863204878) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782145171) (lf 1144009971319988270) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 9298167914032467279916) (lf 1466539) (lf 1466539)) (node (lf 17248821471) (lf 936838892849070116) (lf 17248821471) (lf 17248821471)) (node (lf 1720444884832141422) (lf 1044917583901753366) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8412526040113556504708) (lf 1117004868713644108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117661167575174) (lf 9298059832039456702516) (lf 117661167575174) (lf 117661167575174)) (node (lf 8121032805) (lf 972891879123910736) (lf 8121032805) (lf 8121032805)) (node (lf 3162407) (lf 8560181054193896308774) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 9076870070726705397868) (lf 4764917767)) (node (lf 26941189316623) (lf 9150485866255372320796) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206729) (lf 9371954907919625748556) (lf 15101206729) (lf 15101206729)) (node (lf 1657384043480219696) (lf 1153030365385375752) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 385039) (lf 1144003926019784732) (lf 385039) (lf 385039)) (node (lf 65424633159703) (lf 9372080988917983051816) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454570696) (lf 137998239137806) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528440295513) (lf 936826793187737614) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1286299) (lf 1144013272338382900) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 7896026214343152943150) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1130517866820010022) (lf 1990885) (lf 1990885)) (node (lf 141304291885304) (lf 9076770944255903072278) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 8486322024707362447522) (lf 1135030259721961539) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027399367) (lf 900819985864589366) (lf 14027399367) (lf 14027399367)) (node (lf 1117020816129196200) (lf 1130531064315183192) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3391797) (lf 972891874627551280) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205152082650513412) (lf 3342711) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071952929991475342) (lf 6420241649148895789096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1810581) (lf 738675560167014408) (lf 1810581) (lf 1810581)) (node (lf 139104933028083) (lf 5534689831825006821388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 1144006675268616232) (lf 3422724115) (lf 3422724115)) (node (lf 105015642742935) (lf 9297969755648862617644) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403)) (node (lf 136905641238745) (lf 6124994653782087483412) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 19193643030) (lf 109955995140131) (lf 19193643030) (lf 19193643030)) (node (lf 8523341879) (lf 9371846805035894243374) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 138001997414448) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 1044925280483147812) (lf 3383707) (lf 3383707))) (node (node (lf 128104447402149) (lf 8264898035527627112476) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668971721) (lf 9371864823832450269238) (lf 128107668971721) (lf 128107668971721)) (node (lf 8389500973) (lf 1130538761970434152) (lf 8389500973) (lf 8389500973)) (node (lf 3440961) (lf 140753326932016) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335443) (lf 3457359) (lf 1153051260267364422) (lf 1335443)) (node (lf 26941055131685) (lf 8264925057125391384604) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 1117010363385823296) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449927727) (lf 5534689829625983565832) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308953267) (lf 9297969753449839362088) (lf 16308953267) (lf 16308953267)) (node (lf 122609976533143) (lf 140754333794312) (lf 122609976533143) (lf 122609976533143)) (node (lf 65428660084791) (lf 8707754992490189996044) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12147990677) (lf 95662008434734) (lf 12147990677) (lf 12147990677)) (node (lf 1007679) (lf 9298059827641410191404) (lf 1007679) (lf 1007679)) (node (lf 16980353181) (lf 1062934734277804054) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 9076861015148939018260) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414891845003001860) (lf 1008916274136809539) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646725) (lf 9297978767246163886132) (lf 1646725) (lf 1646725)) (node (lf 16040927463) (lf 972886381565771846) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 1153040262869221412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 8707908156658962727000) (lf 11074183301)) (node (lf 130304812884133) (lf 9150404801462079504412) (lf 130304812884133) (lf 130304812884133)) (node (lf 1504262753647902734) (lf 9150593976835685220424) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7449976881) (lf 7674593206973476683784) (lf 7449976881) (lf 7449976881))) (node (node (lf 13758734477) (lf 900809546141335580) (lf 13758734477) (lf 13758734477)) (node (lf 12685058213) (lf 8265060171711282511912) (lf 12685058213) (lf 12685058213)) (node (lf 8120967257) (lf 1062934733606715404) (lf 8120967257) (lf 8120967257)) (node (lf 140204310323383) (lf 7305649321597894688782) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117659959222418) (lf 900818886352986164) (lf 117659959222418) (lf 117659959222418)) (node (lf 2056363) (lf 6715425586424339398702) (lf 2056363) (lf 2056363)) (node (lf 17248821465) (lf 1130531060825522212) (lf 17248821465) (lf 17248821465)) (node (lf 141304358887647) (lf 7674737329858134196246) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88859811084653856798556166) (lf 1144026466477916236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 9150503893848021368884) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 1130531063778312272) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 9076734924254977064998) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3359083) (lf 11208302727) (lf 11208302727)) (node (lf 34637770711055) (lf 8265060165114212745244) (lf 34637770711055) (lf 34637770711055)) (node (lf 1990867) (lf 9150593984532266614870) (lf 1990867) (lf 1990867)) (node (lf 16577880275) (lf 8781587002582412951560) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722761) (lf 783718705078321192) (lf 9597722761) (lf 9597722761)) (node (lf 11437512784544503480342) (lf 7379481350381815316524) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 680011) (lf 972862741193359374) (lf 680011) (lf 680011)) (node (lf 1693419988264484952) (lf 8560181040999756775438) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1279055281468375052) (lf 918834384642531382) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 16980091061) (lf 900815587818078254) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 1130531060959739942) (lf 1892515) (lf 1892515)) (node (lf 141304157634784) (lf 1153049058022850582) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1384489) (lf 1135043453861691459) (lf 1384489) (lf 1384489)) (node (lf 119311039013063) (lf 1116992771199598646) (lf 119311039013063) (lf 119311039013063)) (node (lf 109412288176133265261412394) (lf 1130534362850115672) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359031) (lf 1098992666072973360) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13490004101) (lf 3539321) (lf 13490004101) (lf 13490004101)) (node (lf 35737416622125) (lf 7527046293573482151976) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106587207) (lf 137997836484616) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664576181) (lf 675616913140924428) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013707411) (lf 900814488306286627) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 7527091331768779194412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 1130512368053829652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249018089) (lf 8781325800401094754324) (lf 17249018089) (lf 17249018089))) (node (node (lf 1835164) (lf 112155286855744) (lf 1835164) (lf 1835164)) (node (lf 17114325175) (lf 9298077843139431333934) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 138003205521456) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 1107975676205858852) (lf 3326217) (lf 3326217))) (node (node (lf 11342749833) (lf 6420241642551826022428) (lf 11342749833) (lf 11342749833)) (node (lf 614411) (lf 9371909859828724056118) (lf 614411) (lf 614411)) (node (lf 139104127639757) (lf 1130537662727225452) (lf 139104127639757) (lf 139104127639757)) (node (lf 3547567) (lf 140753998102576) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p37376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47b632d86a2a3d714fc26b51e1a3c2135a8f4c14d1e09479e09683aca3cb20ec3df51e38e023e628f0c53f1f3112562d3873d092a463a8efc56b0b8112562b08638800f125424984fe800b458442a400180d23dac0358f830b3a018c7608001000a001c12b81bf0f821fc440483ad08fa120409f82f11f2d47760138f0501fa476e178813aa3b309640df44ab8e7a3e62254c4a909da12aa8ebc06d21d9475622e84a6a3a719742c28566a3a30b5c8dc51cf8052009474451cd8b32121c1d651cb90761df28e4c05d0105471e2d68061077547162bc86f90ba9470e0278085001546e60c291b8a383094431a51bf89320eea8dec011001a04ea8ddc00d027946e62c88055038146de32e86e70d9546d603383b8a3671c2c1bd8739236341b40bb50d580da43528d7c3ed235b15ec2e751aba3522eb41ab8aeaa3530d341a3834915ed050e27484e306fe1d1a09fc143002e04fa8d3c6af224545161b791448c2f03f409046138c2e155430951a5865a0c943a78748a34722343e3c8690f8d46862c785c0a33f16240db519d88d613fa8cdc5850d250b9617582e50685466607e813ca32f1fc442e51958b02431a3acc58f0b223ed20cec183005a08c40ce46cd81fa022c01046c98e221c3c3ac455d8d92157436651939fb63f7431d8fd883bb16bc0ee4fdf9fbe3f6436c8fd6a3230b6c44c87e390fa1f8a8c7c5a70e7a1b1a8c6c6c70d8a0bf4252518b88be19928c4c12108f5461e15d8120a30b063c1098020a30700642b351818a8a153c0ce517f872201641d6517d852e0d0a8bdc32b067a09128bcc18d0b56159a8bbd0810ef145ae1e2916aa2eb07e42d5805f03b145ce03b87b18f62220c3bd516fa10221528b5d16b22de01da8b8c077100245be4408778a2db0f441e18c828cbf159c389865f09fd45ae1c881850f6e20040e0869d075945a61f885cea2cf167c2e8488786da0e1a3b6c8870eda20fc296516586da0e2243dc34b07111dbe3b7887aa2c70d3438c5161910220028afc18303391c663848718a2bb09cc319515b8e120d4c38c51598b3e173a8abc7870f651cfe39f846909fd4556348872ea2a70ff4281840ea28b451429651518e2214943608746a29f0dd40948176a29b0de406b8178a23b0db488e514b8d1a19f42b3514986ae17f438e51478a5e45161c59143908a211c3fd44178bc244ea208c41109b6105a8a0c70f0a2e1a14399513f891a44f641387a68e63146c398513b8e1e1cbc398865d0afe159a89cc18b006a161c16381ff036944de00587678ece1d9289ac5e7080d44ae035912aa2671c44352874709da1992898c52f0e7644be835883ca25b21043c8c87d0f2144ae25085ad077944a61c0874aa24f063417681fb03b544962b7819ca2470dfc3a2447588d211d427f45478d46151c2e05121853e0d0a88fc515085944761a6838aa23712641de5119803604f288bc88110a9445607e81408e971c443a551138316010c010511188ba13fa887c3db21f944361088244a21733a467384fea213441442b51078b12010c1d2510591061ec2881c2a50615440624c83df076d43fe1f090fd8b460ee287dc49907be0eea867c0ff068502560ad8094905f218441747a3a19e1e8a87cc5a921ef16c413a50e5a1ca1e8a87ac61904f110ee21d90f38ee21ea283ec01b0275207e83e881ea1e3178431750ef8fba2212876c5b1077143ae2d781daa1d306340ee4101820204ea873c0fd0275206e40d90e5912a20f2871c11d022e0082870c21104f1437e868852ea1bb16c41de50db831a16c40ee50d98c3217b432948718ea21d34613478790e21e1a3eec89510351dd63ba87dca1af1c3c39850d58b62076a411c8951045434e3cc883e8ee31dc440f47c591121f12868d077107d433e44a88849057211c41548278ede209a866c82b108e1f92865c7d910fa1e6a3a2c7110e89432633783530e35431e2f0860e9127224c32950c58b4e18ba861c21104e943062d085ce8bb3084430481a7048d175e2eb85530bb142fe2ae85610c5d42f62a985550c5d42ee3b9888ea173025c85bc5ed215942d62d386c69127224c44a886290cf1dc4433509586aa4252859d06b11091cde38586210e6d428e1a890a2a1630bfc19b827ca15f063c0c88342a1571c2c1b8862121560e22856c2110495419e3859066a1571e7c39d50678c42419a854c40309fd429e38783630c161cca852c5bb0ca942163849084a1471c24286866f0e35428684383888f871fd43ccc8890f311d8e8438386841f1d8c3e1820ea13f068c84ec35b0489426e15987f50faf22243eb5099820e199c23d509780d60ee284ac50d0bee1c72849c297211d42461a6834b14b1423e108835b068542362868162a117041c0a850898e1219bc1c38719210f41dc3fa47778eee208c24650858a1a1c6a841c7af210322043db46378f3e0e3231ac6350ab618da83fc3870ffb1dd43fe47d38eea1f4a425c7631096154283ec86911351f3e43487ce8f9722543e5507b81fa008283cc45d08f541de4448886a0e31c2c83850758fe641ce44a87a2a0e318841bd873b20df05e4836c89d0f57211c3d5506b912a224a834c35b048d419e1b8873b07161e7e44988950fe51dce3b9879e871f112c297438d871e0c4c1c650658a0e0d2c0b1506386de05da830c36b0719417e2f5833d09fd) (ReplayFast.packedGroup 6 0x21843de81c103be052478292171c7201843f352179f1e485c92151bf80d646fa921cf8f0af6490a84bd0971e45490e00083bf1f1e001c2d185cea47b01ac25083baa46b3e3c00385a300020efc2368f6aa463145423d521980c20ee2249c3bf077111b603683b8800f3e3c7c18007008a11b436884931c72017402f805b1e463dac76081850b3a1c0c37786f91f1a3e5c7ca848305ae196c351887310c21ef40e182571ee5189e91c85d2892711b47c180011f1e0f2490c8f8c88db124c71c846d1f1d124e0038f8300023e3c1e48f8d08e23c14313859f1f26051c7918063086e3b02003cf8300020efc7c780070e06124a0fec1fd0105001e7c18001077e3e3c00384939f1a0f249218e38800f3e3c003846d840a00041df85d71f1d001e00083bf1ee638e47c7857b0c4e167c7c984711e0a051c79192310022156c69c8d37027a124c007846d0746101c00352319a7234dc1d2851508ce001c20d863f1f21189e7c78001077e46b2003c0070c4e13fa912c185241e06fc16882510276488600d80dca41b051c79147e78066020a17cc8950fce0c8a000c2f9241a000290bc703244948360308e3900d648c2893c5a3224d000617c80451f1e3e0c000805d00be3c8c7b5920d0b3a1b4438186ef0df23e347cb8f95090647c432d82d72441483602f8f6b00b63b047b98257008a0174791859d030a08141c8920d1f1a120c1d6880710761efc0e182d71f2e1684913520d80be3dac02d8ec11ee6017479180eb1d12482407a802b2479000617c8f83241a3dac2ce8e39246a3dcc0318ec1008a079c90187b711021de403b921700023e32901c18503ce480a91ace391e46052c7c69217241a3e0c7b58045246a01dc2ce83910efe1df43f8883b10121efc1d6812d241d493e32e86c4a41b38e40348f23244a01a4906524d8aee47d2925c1491e4549262d183e90771491e0c690d4a47f1a8c91f87c0a48b1ad425442f985f238e47c783f52487081401b8082a47b167402c81850722095c8e1876b0ed21fc441d88090f7e0eb409a81c2a4731554319523789ea13bc2515233866e09ca916c0e51d8148a61948272a44f0fd491c51ef807a47ba910c807247a1a8a909c2c106214806178830e85770b0415d8342a37f168c1f291bea3ff157c01051fb87220b5c8e6920f23cb479440351f78aee00f41ed91ef88560e92214c429083a13fa893c57b23dd189e29984d685f33e3c313922105f248dc17c81df0ad221362d285d085f3488417c454b8d4a159a2a4c04d23e10be62a5854523fe15249008f8d05f247fc2a485a324590be67b5804b24250bd617a82f9068515262a585451f0601342a485a50b3e16847b58f9323f6485c03b877d10761efc91381be8a933e0c8ff884d0a9247ec9168f6a8a9301348ff921700ee15247b591f71ee515267cb804d0a92485c03b877f0fe220248e691271e45477629f875e909b3e0c8ff92291f1a21347b5804d1ee647dc03b814b23ba3c8a8fbc54b0a8a1df441d87bf037e09448fb52298ad245a28ffd10f1f2215c47ca8f8323fe16942d08f6b08de47ea8ffc04d1f2215c47ca846f1f1a473c3bf87f1101247c47cb865d23fd473e03b814b029a008c8e78f231e0a059c1648616a3ff15242a2877f0efa1fc441d88090f7e0eb48ff847d090648a47b546279f1e48cc313524187b6174a91fc7f110ed48f641d8874a47706340ed52398af61752919d233246f3dac91ac1e71ee548ce2d2912724633c8c905922582963e32313cf8f221e189a909d2250efa20ec3df81bf04a2168c7b991f784b219647c951f58bc218428f7c3db0b9d21360c681fb0d3f0bbc0ed46279f1e47d47b58627243247bc8fd46598bc218ca313cf830c4e009c90b8f051f1a47ec8fb814b21ce3c8a313c59d030a01341c880770ef61dfc3be88830fe220ec42688090f7e0eb490781bf04a219647cb869f0aa2176c31392128cb316740c281bf04a20e4432c522f88fa0b440a051f59f1e16948fa8703224e47cc7c651f59f1e16948fa922d8aee48aa32cc5a123fe158432c85510c4e18cc7c9522b83f61742914c6cb05fa3c8a8facf8f221e47d2913c2591ee548962d18d391a6e01dc0a5814d0046473c7918f0507b615ec1d283bb08ba11dc20e849f09fd488e39e8634a4431bfc7cc521f8f321e9290ec2190685486e0c2859b05ae0702900c5a307ca0ee28facf911f1e3e0c90091f4a41f06142ce81c0895712ac7c95201809a485c03b877f0fe220241c8920f1ed648047cb91cd242a3c8a90cc6fd1f3148562d29126a403013490b80770efe1fc49078f6b10121bb417785a51ee63e6490092150b2a3e4c39e90bea42b0e441d6847d0aba1cf431f8f92a41f013490b8077241e485290bc027241148567cb859d030a0e443bd877f0efa220c3f8883b109a20243df83ad038206fc34f82510aa2176c2ee92139f2648462cf8632a41f481c906cf232417051c904c4711e09481e24d920585e204fa901c257037d48061c886cb231e11f47c98595075947fe1c881850b3a07041d682d108fa1b2a8facf8d23e63e348fa8f6b23f60bc48fcc14d23f147f612880dca3f73e0c2ce81851f1a01347cb91f1100e20ec3df81c105a20b5c0a68f2323f3439c78251f785e247ca8facf8d0b4a449c8f9c14b1e4547c61c8859909020eb28f7c6e91f31)) (q (ReplayFast.packedGroup 6 0x1c3c397472d8e1e1cb2395c70f0e550a8e0c882a28e671c3c3994f6b86b24212791c06921d53c162d6923c9d8301a490a4e8986fe454269bc06d21b5108e28d90a683b7108c1d2400180023e0c0ed80531a6d34e622e84a290030a9430b40018a8e0f742a3880100ba0ee42d480011f2534de9328ec0800349a4000424f83f243520e0c591030a478c0e0424984920ca412748018a8e200402f8d371f1a3a2469c81da9d13151c69b8f8d1002017c79180571f0634e62d883e7077134de2a38f231a6e013c9164d378a8e20040fc805f1e46076c0a48f0507ba1f9a436c3dd0771200679185471ed601540ed80611ee620040ed83dd0a8d20061dc921700011d961ee80828e4f01842dfc5a90771126e1f38497238d076e2df81db0da2000424d8f8d0dae1b647cb8f951f320bc432e918e89373dcc0ed800109363e5c369925c89571784306449b8b7e076c368800109360bc42ae8643095516fe0ed86d100023e0c2c783910a8e3c8c3b28f0501ea05247c687270b7e11bc7ca86d31f2e3e6493b8f6b030a03940758ec11d1200ac8e187691ee620ec3df91b88e4f3dcc79187651e0a05247c688010e4e3daa3b2cf731f0600043b283c724b51d9679187651ed620067c1800103d247ec92a8f968ecb076c368854703f249dc92f8f9685f70bec09d473f8b1e48bc88b91a083b700047c187651f1a0f1c0ed858f1a7234dc7b981e90c863e4c400888110aa17048ef91e91f3215a47c88f950e42178437a860d0eae109c20d873e90031d947c681db00023dcc0f488011e463e0c1e381850b1e0e44925480180023e0c3b28f8d078e076c0a487b7241a3c123b2cf7308e21d9478247678b0247ba3b2c54700023e0c3b381db03d211bc7ca9267030a163c1c880eb01ca3a24760802b010a095c0df87b9240e220c7cb87650cb6002c085886c8ecf076c00081e9030a3e0c2c783910a8e3c8c07a80e501d63b047448257005606fc8e187670f711ede0c2858f0722468442a88810f6e20048f381c0a1270df484941db8a8e3dac02f81db077e21d601b81f9010521b6436867483b7151c7b580011f06163c0ed8f0524ee495c7cb8807107621d48ba8f8d090247747b9854724ee3e5c0fc805f031a00047cc86f51f2a196c351864305a249cc7c951dd9ee6151c0fc80011a7234dc909826f24b145d62a381f9000234e469b8f990e02484c935826f83f2017c0c691750b5609ac137926e83b7151c7b5805f031a00040fc91dd1f1a47cc0ed85ab24d547767b58f730e4f3e64380854703f2017c0c680011a7234dc32486431f223e4c8ba85ab04d609bc0ed82e106861c9c8ee52578a8e49dc7cb80011f06163c1c883ad239a11f492b5267800215b492e51b9800246e41689266a4ef017c0fc869ea4ab00043218f930b4e49523e0c7f10f8149d639e855ca45f06141c887b71002070491783aca4e716ac0ed5271880610b2937c1db24db0b841a1518f8002463c935cf9324d3190c7b95267830a06fc1288259092a3e4a932c0e50a8d1df62d3877ca4c700dc1f991c8a4971edc40081c1075a482e16891f988fa04fa8f9c2ed249547ae2929128a3c745bc2e050eb831a0bf487551e1831a0bbc2d781d68d3f063434f51cf8e0247aa8cec7c3070938e61c891e288ef11dc8ce45478a8e3dca43bc18503811df639e86c483bb01a40c682fd03b9151e71c800103e61df41e991e108fa473c7c191f9241647cc7b5814b1e4601ac2508f970dae0534782854710bb0b4487345478b2206140e087c10fe2217443b8546a3e743548f951f99c721df48f0847d239e3e0c00085b5040e01b40a58f2305da47e28e7c00107a607cc1c8858f009a0eb440388011076220442d877923d2473c7ca520582ce04828f4c56d0db246828f0c0011c721df41e981f323d24814905814b1e4601ac86a8f6b0b2247843e087f110ba0534782911505e23e5c36b85c1241b15b423c8f94a1ab063486a51e1800216440f991e1241a0ef2902d1e9000216d47c78206a3d3000471c877d095e16d47c183fb23d2081c00081f307a62acc2408f970906481479152618a1e150a8f4d1e902963c8c03482ed2229478e24183ac8efb3e348f1877ca41b16c42d48f6b1f2647660c291d8a3c3000403680671ed64824760477d8efa3e3471c925b1e0a478424c920ca3c33e343be83d923c1482e025920b031a3daa92fc0010da63e541648310a4b711c47c652178b524962905c04b00923dac79190d585da4352904c59124051ef603383bc8efb3e3471c800103e63e0c1e587bd0de21bec7cb8f9524b6216c41d877d24111ef67c180011c720f2c90b81f30f7a3c8c2388f05004e48047cb920b24b649762378f94a4b715b436991a0a417013400083cb241549663218f928d3f16bc34f5257a46a3c8a92ac0010c92190c7c88f991f26494e2f0873d0c5d49462f184fea42f00042da82070f7a3c8c0349217248716c488d5217800216d43de8f23040e38e490b8f82a46b0bb409f5217809a00041e5858f07220bb409f847d075a20044408779241348240268001079607cc0138076a41707cc8cbc85b212f20ec3be80769f1f01b486e47bda41638e2003d1970efd00060038001077e3e3c2d190971f1e490c37c8f950dde3e5c32d92350b361c0c7c686d1030a001c00083bf00aa121416b86a310e6) (q (ReplayFast.packedGroup 6 0x8ac052524b877e039c738925f203a4a0478f803908e241241e7924aa53b039c73880230052009c7d38f1f253708042be9299858a06d294bc59710c14a562bc86f30b9d4a4e03590fca507168c941528d8b2e009494652918df2416a947c3ed0ba517ae20085eaa4bf00f492f528d84c24a2e03b927ba2ee06fa92dd25b24f641440738e711fea079c0f68fc91f4e3b0401f9289a41a3d82943c14d20914a1638183f70bad4a0e1f091b4a503039c7388147029a3d848df9048a4ff1c0c2e8527d828e3d8292cc0e724b239c293dc0e71ce207cc7fa527987b60e92935c5b103b1496e0738e7124b63e9c0f68ff4a4bf039c73883bf078a492a92dc0e71ce2496c7e481e71fe9496e0ef80e71ce23fd40f990510afa3b040da8f6124b30b14906c1471e3d039e07580e687c71b4490684d681cf0f8c0ef81f91f923fd49358f6100aa0814828859103fe3e9c757802d0456213c3d7908123c6039a1f1d25907c63fd492d803724be020a92dc06100b6496c80e527580161e0c052525f87f2497a935ceaf07c6498c7fa81df03fe08140fc8fa720a23f242b7925d0f5e420488b80e79de6039c91e526988fa14f426b525d805a08ac8af520f88de416a904c58703690f8e92e920f07c649ac904520fa4ba0184934920f1f4e49ce01a8082a4df0d6c856526ba4264972934d20f03fe3e9a933c05f010549962be81b2a4bb496480e80e524b710c4779520f81ca496492d8f611de6017492e84310866483c80e525b81d6496a92ecff507ea497a92dc0ef03263fd475782490456496c81c925d00c200dc7fa8083040a497e3269050a4bb048c824901d0952120c1e08b1aa4b73fd4757822b03260924091904907ba0fd4040901d0952414424181ef150149660779038a4af3b047e452558c86483a925d0390af6076a904d20920a1492624183c1075948f63269038a45f16942be923b03b206d484981b2a45b16240da52178662092a90ac5890365484e0309248a41f16fc82b520d8a764172904d0390c9a3fd2875c59103d606fa853c20b06e61d843f082daa12b1cf48754f8b84e216ac8744f8984e2429a71cc0571c713b3e33b85669d9714b4764c7e9107d3b1e14f8f909d8b08642b34ebb8ab61832758ceb100023b2c75e864d0c9619147628ec71d9e48247644eb1800210c40008eb11d963aec7c490951ee2192c7c38f8b24131bfc8fd4ebb87d20184904864d1d7548260308f770c823b347bd52038a4e05fa8fdc59f23e715dc2e851ed86fe0d0a8a9d0bf0d9d4546289872aa29316043064fa380ba4662766c5a907793b2e0408eb09d871bac93a4ebf8bc2474a75dc433077a16a47d14eb19d6221d602f8874823304640824eb1a292454c0009151111247cc7588ebb1d7e43242cf8205238a3b2c76691df1d853b362ce805509060eb440288350bae1b443778ecd05ae47b28f9c0010862454444482051f161bfc2eb51e9825604a45f35151800247a48a851ef825a0eb28f4d18d000210c484a51e782562aca8f1c257037d477e38185d6a3bb0c9417f51cd806e471e2bd83a4a387168437785d48dcb1684372924ea3730a7408251a5874a161423d519f8516419a8c7c0f50056021489b4f89886610c47c4518d80c20eda444c0611111462e20180949a6b34cc69a84fea1630df48585187866e0bfa8bac87722d71da43df5153a2a600448b4c05d027945562bb85d2a2a701748a982050105454e02e83b70002425421891519d8a193475e441d811e107489a514988920002892d07302ed445e02882570b2206fa880d1e51f2943ee29f8f808ddb16041d245c98b921bb437b86650acd02ae0558020a1d742fc3be50db8b3e43c2864c431085e3b22853c5ab03b142567b8864d1f09421637e8838a0bf0b4409f48958b620eea444c5a30775220e2cd916a910316bc8c6487d8e2a417a439c3c723d121a6023920890c3012c901485f80b247ea429c3912399214607f9186909f060c89248478e124522422c70f22a920ee2219152907315ec8b4471f8e121c7a0cdc183033506860c181a08333060c0cc419f8306067a0e1c185038506f60c281bc875b0e441d641bf830a06fa39cc70b0e7120de38490948fff1c24864471b8e121c6a38ec7090e391cee385873a8f5b1ffc3d647a18ffe1e823cac7ff0f291fae42387ea9033211c42247f1908e20623b5c7f10ed51dfe3f8877e8ed320ec3b448079076201a3c4c83b0f1102264348088902f21a440b480f90d2203a07dc87d01f51f6643e87d88fd322243f4476191121d8240ac8891029177e44a85de8fdb22543f647df912a1f7a41ac86110e51e1644187848017220400545df90be177a2a8c8530aa120ce42885509063213c2a844e1907213823f7c83509c11fb641884e08fd720dc27047e990661382191c7ef06451e2e3f583228f031fb419147618fd20c8a07dc78b01f502263c0808880171d8400547698ed2002a3b5c76b00153e662b0860e9f2f16a41da4f9580b2483a2a4c3c90a913e4e0c5919e9f231c4c8c5419d8ae606727c6c52323491cc638787309f0701ac8804f7380d643ea082c1590209199638986648437063c10d47438e221d0a3a3c7110e8d1d26388874883b306340ec41d7831a075a0b8c15702e106de0c581b6836b062c0da41b1831606c20d9c18b036517ae38a85ea8e5f) (ReplayFast.packedGroup 6 0x3c7e23f80e724ae39c223fc0e71ce211fc7d38f1f0092012c0268f611f92435480e4f1fa0a23fd478f901d000e019c907505b81fe0a8a78fc0e71ce2446c0138f1f244241442c780e71ce20f2c88d80271e3e48941d688552102416a910d22120a14896828880710b6488692d84712551446e0738e7120a20f2c2c792b10ef242048b0905b075943360328f8aa14f018c9108144a0bf018c09e505b88fa11fc7d380f920b63d840fa925b1f92417682f8f94a0b703e492d812d1f2a07d47e447cf825a3e5223fd05108fe40743e78eaf01ce39c492d804d07963fd47c4c02922e64b0a3e7d051000e3fd4071923c88ff001c23f80e11d5d1e2e13880dc88ff414482b85a9000e019c24980e71ce200a40c980f924b63fd496182070f6a3e2c8e582ed00ee01247b0425f8b22012c875825f10ed03e607c8ff484bf0a441b982650f9e1e0207cc25f01ce39c482b800701a23f24025925b01f23e9c01480770ef644143c583bd08fe3abc96183db20a11e2e80e878b20ae001c0688fc90b3a097c0738e7101f23e9c014804b24b6032c30c8e0100ee1dec3bc91052102457c0cf8f95037e0d3c148837304161d843e6828104c93bce1a78291214d1e2e07c8fa70ade414482b85690aea416c82e859f0de6174223fc0e1000d0f8e291874684bf001c82b80e71ce20efc1de901d0796097c82843bd80ce16fa12fd0570b3e4aea07cd05701ce39c407c825f077e16fc80e83cb20a2167c2be85d284bf097c78f8295807e162494c425f81f2097c80e90570b520ef40738e71029a412424c927c84bf415c00380d11f92167407c80e71ce2012c92d816724b20b147b08f1f244a039c738802720ae001c0688fc90096496c12ed0970f7d059e2c48043036903e60738e7120ae001c0688fc90096496c006806700c640747b080f920a20f2c92c81b50ad21edc368831081f716241f581da81f3001c0318f61001a15f492c81b481a301947c4400781a2010407c8007253d03e606883e31f92039c73881e303d63e9c94d9050800f001c75780d101f641449529039254203e207dc0e71ce20f4c07cc0f9000e3abc068804101ce39c4779804700ee052c0148f6102ce3e9a07cc3e31f92039c7388ef30ef2420407c905110d23fd207cc0071d5e3bcc0738e71254a40e4218901d07b603e2003c0d107c63f2477980e71ce203ec82881eb0b2211e482d856d04ba41241e986d9256e001c2e0425d88e2034207dcef3219a407407d83ed086240e207dc0d108e241240738e71219a40741e483e31f9216741c8857b20ae167c7798085004a01040838185008e38041d284090ba6077c95b877b0ef21e1489b908122c2029405181bf1f2a38e41d6835504ba097c14a847f01f61e2a866c0d107b611c482480e71ce203e687e806b02963d82068cf1f01ce39c4068928681ef440c0cf40d181ce39c40a38ef3249641440738e71004e011c1f18fc903d64a0403b8779210243ac0c28591095e21dc12f80d1203a415c2d48f6100d6446a068c027008e01dc3bc91610ef60e441d680d1226e03d407c80f705b64334246528181ce39c482b83d1079640e480e85a91ee649f2925c0e71ce2009c1f18fc91de6011c82b859f24963e9c0f19281029a4074824859d0e063fd48f187bf239601dc1e291af2071492e7fa82010afa415c2cf80e71ce2009c1f18fc91de6011c0f39281029a4074824859d0e0621842ea920d8f7e0efc84b43e381ce39c41f190511d823d84925920ca54f1ec40cf524b87c64144760924aa51300fc94d524b9ec2039c7388471249511b60fb81b487c70f8c82b85ab24aa039c738928907c6415c2d5846d24ab01a4176923a88db11b41f180e71ce23bcc7fa80471ec211e492a92a7004600a49168fa6a54f039c7388ef3008e3fd423681f300ee1dec88292a71f4e4b0c75780ed24794a9e23680e71ce23bcc0238ff507c63d8423c9255007e48b292ad05b0ada039c73881f3054a4b043bd9105254e067c92a52a781ce4a9c73852c181ce39c403b92a78052495692c8fa688db415c2d580e708da39c2166c03f0b0e0b340da43e387c640747fa806d241f495432683d720710f8e0738e71254e412496083e30ada483a1f1c0e71ce20f2c2c78ef3008e3fd40f980770ef245841d6847d086240e41f591cb10b60f8c8d052a781ce39c41e5858f1de6011c962877922c238e47b08069075a11f41769115254d4b160ef80e71ce201dc960c02925814b0e2b7925ca58307d47d352bf811e44d295ec7f507114aee1df92b98af6174a236c3bf079611b480e52b7804a4ad60238076a1ab07d486a52b3809200948cb52b1a4b6039c03b8e70a497052c8245057a0ae492c82886431fe94abe13090eaa55b0f5c0ed416782ce03f4955c2c502414aa623c904910e6416a953c14d1e3d4a962bd83ed03b54a5e1e292a4a45f010c91741db807a076a925d057252e4074925842f254b03a481c47ef8826205c3f752578092012c92b8f60a54715d492e52a181ce39c41e7929f88e2412294bd24b00ce443a917c1f7245d497e2bd9278a3b3165c8ec524b9fea415c0738e711de6492c84092971f9210cc21b9039203a01b487f524ba53a039c7388ff5008e496c82b87790f0601dc9258eaf010a497c78f9281086e407292fd24b1d5e0efc94e857b00824a6c1d28fa70812)))) (q (q (ReplayFast.packedGroup 6 0x4d5e660802309fa13ac0ef819d0f661e1c01b8041192a34249aa9349885a37142059348a6ab055c0a68ddd26a714f40bf534989fa13cc27584f902b62b8405280cd01ba442a04ec15902b6444c04e533781d23392379d353266e32fa04ed349013a0cac19e824b02b20ccc0ad8021031a09d49a7935126724d4c3798cbea6a708ac1178d40a6a34d4412d82571ac94d4627e84f309d613e4669825922154d3e0ad80dca6930274195833d04960564199815b1b0a32b46c48d2f046200840c682751a9a4ce4130928f81ba335204ec32b067a092c27e815909d6056c04e8d85195a47f46978231269210b4010818d0abe353494781df268a06746ba87af0b3a016484081bf04a2037406b8cd4a51f06346a6855f0ab2236c0f2928f1b014d26697823102b2056c2f9840b1af200840c685591a9a0e941f783ed18fa081c0f188daa3fb05640ad91128de732ac6508ca904ae08b499c409d8de605640ad809d045a08bc8fe8ca8a67f192c659533b867a0ccc8ae528b82b60374128928aa3fb062c010490586de0e222f9c15902b62414010409d8de60cac19e824b267e13f40ac84eb02b6444c010855f23fa4d242168905269a236c9a28081077e055c45585f3088a32cc64280011b32027499d534da68e0fd49a5d34b03c207b463c534b9a56079c63b534987da0fbc10388db268f4d1c0f781e91a554d1e69e81e11ab947f60ad81590042156499f84fd09d60e94216815b02b200842b1855f067a0ccc31980e904e51bce195833d04964cfc0ac84f30666056c65f8d610042062c2ac855f0ac6350411581e111b64d146d3934712020ea48fe89090f724414961925d1bd615d42e78dfd0c5e1ab43798746a68f062c195833d049613f42759347120a10b41f683ef040d4d1e0c58081040e0fb42228dc0a68b0ee49a1c3dd07b6081a9a0c081040d47f60ad859d00b2478c0df91fd19c94cfe0ac815b031a008299ec64919754cee02690d4a67305640ad88f900414cde1168ca8a66b04ac0ba48458a2e0d7c4225333858e06c2998c09f02c94cbe2218503013e05947d39320a65b1414850871ca6571c54994c5e709fd4c9e0c7818d04e54c962839048a647117425641cd839a081a990c50308254c7e33f868f0acd4c7687285308187030c0b844ef89ea13bc253531b82f208e6872852c846b08e418b8234a63314643a9868526254c5e0e28276a58b1c2496253158bc6101a989c3650e5d4c4683592cea61f16d410352e18a3e4b82986c329064a071c940530b8b0e06da984c38104f71ab4292874684ef09ec1988276a58b4b1438e52d7888a4b5a983c5230ea24c161c087488f3f1e7c39c53038a0a1ffa980c4650209099610580d704c94bfe31192fd86f61cea97dc5bb05123fc297cc5bb0dc11dd63ba86e0a5ef0d3c0ca82b68fa709943e9843ca5eb142438e52f3843e0aba978c2ed00d2439a87ac0cb21e94bbe3e88264a5db160c0d852eb8d5e1d1a974c7610fc20b623e8c7ab0fa14b9e0e2827485630a4415852e58b0e160c39952e384160a0411b471f8bfa142438f52e186ca435a96fd06b24b5211e2848846a5bb1f143eb92dc88270ff420952dd846e0c8415952db8ea61a1c39752d98afe47d296bc37125614b56291874a8eeb1dd443f52d386e21ce2948c51306c6148c3a7837f21ae1d1c3a4860125214b3605b92cca5a308441c08278a59f0dec92d52cd815a0082965c77108794b2634292a0a58f13bc21652c58fd6223a960c3872577421c38e52b18c42224a954c4f508594a861b18753253f144c3974f619ec2103294ec3fd08194a6e3f187a6a52f019413c52918b4e44ea7d6c1e31f594a1e0e8928181b609ca93ec7fd10fd496e310873aa4b31a6439c417b81ae05ea92bc2452497160c0da524990ce1952920c45d094948f61fe843ca44b019401043ff8aae0ffa910c0bf0495224e449873aa34743cc21e51538b4e454a88dd1a3046541ee2598530a0af0dec8378738903f207c21c5049821e058a81cc73b103e10f22f4c24b012617a420348998ede226280ec6a10e713fd609682da8d370ddc34d87389f9316940eb47d38fa620827d3c8170f3920ae415889c9ec31fc4447488b91163c7e3b786e09d5f101c27f4e71911a205c2094e01848a222610a860c8f0311ec23fc0410dd90ffe2b0860c85ab071413942298afa06c2099c06b076d03e62be80350365039e1f48888811315ec9204007a0ae001c07c847f20720ef480e80890b3a07ec7e44089a44a41ec7d3904920ae001c81c83bd203a3c7c23f80f924b6032c0738e711c023abc7b08ff521aa07ec7e4807703060e443bd8779220a42048b0915f1f2a0eb4114821f05aa0b4c0998781226e0ffc0444eaf9fea415c0039039077a407488d877921024884031922520f63e9c8248f1f24b6039c73890d51d5e022c06e511ba0f6412488d52259f4e40e482b847f0b3e15a42ba92910b9d41ee82b800720720ef480e80e7252e39c27d3c47f1f4e03e2828c06320f540e61df8f1f24b6039c738903900ee412694e847ea07311fc1ed901d0ef24204910916107da40e41f89049077e3c7c07c925b000e07ec7e4859d1f2a492482852219e3e496c003905704a209c47e4920f8b3a06fa828c3ad20a23d8288dcf1f256143568b9925ca14f0944828c2d108fa429a7d3c2011f4d) (ReplayFast.packedGroup 6 0x4d9a9b6c1e503d634bc01a8c7ca6d334449b48033029233e29b4d3691a214dae2c686d70b814da60a58c7ca6cf00dc63e53658ab618429b1c159093204f29b0c56f008634ba9afc1ab048923a64748d7ca6af077c0f892991a5d4cfe2c083eb210b10841d248e99b2a22860ab853f02fd0fc60ac815b07e200841f891ff00a615dc19e832b09d6062c2b1824511d235f445083f710fa183c7b9c6f71ee522864748d7d06560cf40c5824507e2014c2bb8cad1af2062c697802d23fe0cac0ab833908e233e42378d8d059e15d415688b311f6026493f88a102ae22cc0c68d4d031634bc0c081df210a067c63e87b501ca335408480510ed123a6656818b1a5e00b40c683f123fe014c47481df26ae0efc9a183f51aea31f4026933f0ef201da9abc18b06560cf412285630aee13ac30792278b9e1a1437f872e91d312bc4748c7d07e247fc27584f9244e0fd437c87e708f54cfe0c68d4d00b216740ac91611c7247c41d68d111b2211f4178814491d332b40c58d2f005a06346a6832b067a09141f891ff00a6055c03881e30096236c4539155013e0efc474845301e20f6c6f38d74a3ff05640ad91fea67b335421b8d88a66709d406e4dc99aea10bc6bc487d8aee0fdc2e743f180a615dc43e83f11b924ccc2e745c98bc2173c2e485d2a10b012c8428d750b3a0f14218928b19a94a3e1f8832b09d610848d786f70c263dce37e872e9b930cf4199815b0b3e16942d18d8904ea35d421b928e813b1a1423d4053813a014c02180371a5e31f443e8dc903be07c40f18d811a9a15ec1f887030bab16942ea4dc986560cf4125809d00a63614656887d008634bc118804119f200dc63e8023033a1ecc3da878723964cf46c08dc91af2102c1e880a5001201da6e4cd811a5e06743da91cb18fa0fac99f8dc91aea01341e580769b933dcc6e4533f9b0231f499f83cb1aea31cc31d8d88a67f34bc1188c7d02b229f40a381cd0276344299ec0431a5e3614656819d0f5e42040208cf9006e31f499f9085267a35d42d28d4d1f2a051c16891bd1a214cfe6568d851a5e08c467c832b067a092c27e84eb067210b46bc840b08de363416782ad15dd4cf68d793338dfa3652842d1bf1b93051c688487d806e31f40208cf9029a35f2029c09d00a621f2665c0ef1b8131ce1ef85be90fb008c021803700821bcc6a08c911a0e07b443e814d1bb2051c68f8c731bd6213c3d7908102b246f409e82d109320bb46d38f951ac131ce01181471a3e055c8df8da7009a01dc1e293531b8121f60f6877b220a457c2ba8dfd08de06c60a68dd880a7027401b8053013a21f40d881a1008231cc3248c8c98e713ac27c933308f520e604280a480a702740d8803700a606863258c8480a7027443e81b1006e20e41178023210a060c02083eb18e606841f585bf19020e4402980e918e20214665405380a64d5a0d0c573032608bc0ce81a103be4d2c0f782ad0b5632348e28c9899974d846394839806e31ba37bc5790dee173a0d8cdc9267a37240d88cb121fe372499f41b19b9221f404e86491976167c0d8935f079232dc41c86fd19954d7e011804d00ee1dec88291fd195215cc9af41b199760cac19e824b03be079c0f68cab195248ec2be81b1060617429afc6f322be32a26f3c59d2515372643e809d1b92379c9af804d26c61924670934f04a209c46ae81e70b3a06fc3dc9105033a010c69e5363809a0e441178023010a192402180411a7a340c0c181ed033a4d863d787b300161e1c08480a0a6bf4d743248da2a6bb16a41eb83b8a69345dc95b4de79bce3724038887d013a008c0ad80f10c9636ec6cc81f3077a0efc06e82711aaa012c2c8928a9c1f0efc1e883bd1b45379e27e84eb085a3724117809d06560cf41258e0f1bce0f14941c39f1631383e2058de78c9236ea6e4c22f10fa0274011832b067a092c27e815709d60ce47078193030615cc0f6925d0f5e4d246f3842d25060e4402690d5078a372402082cf1a020ab45008aef013604240055283a692167c038802326ba0efc07883bd25054d760f6857324ba1ed48e587b30f0e08bc86a92b7001202942058cdb1b320f6c1de4de79c1e07b42b9925d0f6a472c43e809d0046056c87f8de721aa4adc026804b19b21e2c6a84de7a692167c94183c926ba46bc37f8de6a6bb167c9adc70310714a0e94188390dfa36ca941c4eb09f24a0a9a4c1ed0ae649743d987870b3e08bc01185792692029400490d5077e1be42e75359a6b236641e78d9ea6b30f141e48db6a6930104205846f266634040a68db6a667167c37c91ae9c1f21f40ac815b2226383a941c04108f5383e2cf8e0f1a921bfc8d74e0f8c96000246ec15b0f1521f604e801306560cf412584fd09e60ccc275833909f221f446e82751c1e077c94181ed03e618fc6a18def0afa169434f856726661992941c33d0666237413c863f01ca3252707c09d1c1e18fc9a45085808600dc63b4e0f867a0ccc46e827504f2027401191fd26b215cc324863f0c9637bc6608e0f1b8a16949418dab009a43541e490851bb94d6631f8d4291bb0274195833d049647f431f88dca6af03a463848dd8de6350c46e9349806e325246ed35703063304011815703da067446e8a7713d21ecc3da878726920104684534999824d240748ce7010a034c0848768a693330427e84eb2691)) (q (ReplayFast.packedGroup 6 0x4ccc0784d4786560cf40c982450132014c3c5809d0926443c2bb85e10b3e49343078397065613ac9134c998aee32621cdc05301321e2c04e8493221e15dc19e81590656056c1cd83bf078a4d6488982450c8a36ac64cc5e10b3e183c480cf730b9d17ce3c291050152043c0cc439b813202743c58493221e05640ad85f319620e6c0f68900873705640ad839b1203444c654439b809a014c2bb8099067a0cac0c98029048a191466085e1249a183c1cd8cab086216749458ca08be7351c64c832b067a064c1228901250617ca480c32b067a064c122815902b60e8c01083971201326604c809d0f16124c887805309fa0cf419584f309d613e48fe82451a6a00942bb842f1a861784926860f073632626a3c025013202743c58493221e05640ad822b24561de48b0911309fa13cc27584f91a6a013464c81fb1d821a7c68688531a8d3266026934b1a5610c42ce928b19a10e6e2cf8159065613ac19c84f902b606348bc8021073632642e7522b813202743c58493221e48ac026804b009235447608d14a4570094915807699fb34540a38cfca4570a2404c4d099a864a24684510f82b2056c65d910f045648aa887ccbb191a36ec6d1815902b6443c915d1131a79443e222804d078a00940ad81ed085e01dc86a8def0ef615143c2883919c24a2c06e82711ab9124e3c58493221e32340ad8159031a00840208d03028e346c921922aa6ab051c68d52c38cee1992947c18d03f643b20fbc1f70ba1476e3228c94a1db15dc19c84f90bc247ec2b386f90dde1992675c07722ee476264cc6770cca1ba43974493a21e0e9c04e878b013205640ad8cbb191a36ec6ae802503ce012c3228def222634f40788e0f21aa1514945409d8f160264675809d197637bc646802523b643b49478d5d03ce012c8ec87bf239601dc1df8c9919c2124c02091fea51f05640ad818d00820082249c493256d43b68ed878b013a323404c8cbb19d637bc19e815906560ccc0ad928f193209e4670825b2586444c1228d3d045643b453b52c383be079c9358d5ca51f340c1ef922b829a37528edc78b013a368c3c5809d19d637bc21b80e919c1473e6b28d51086e334a8bad143071d02760ad815906560cf4703809c88ff1be4915409d80a615dc27584f908420fb423f86110c26156c947809d235d455e8ab80a49ee70cac2758f72a2e300a40128ca899d7014c67588dca1ef01348b885489f17167c3174e07a22609126c6c6a50c5d33ae195833d23fa09123c5c053067a0564195815b19d61e2c889824511b91e2e675878b077e363464283c323b632026c6c78b19d60efc1e883cb23b63662675cd8d0f16026467583d122e936363c583bf0132014c6c68643084211fc9aa8d0899d7190c64a4c99867a0ccc0ad80dd21ee46d23c5c15902b6444c3c54c738c8636aa3c5ce070132014c19e832b048a190c3c58cc111bb1604675478b8132190c7038c9903e61e2c01288dd1f16163c0268f8900ee34ec6a4877922c2228c23e83eb239d237604c81f309fa13cc27584f911ba31cc6a18f89008e03a488548dd91ba34ea876d0ed040d381e04c8e070c9a32ca703c15902b6444c70351758c863712703c099193207cc3c591751f164d74961864311ba1ed48e5864d1c0e37129aec0990c9a00028edc3bd01e145d601281f302b6163c0268f89000210bc2188d4319a24a2c06e82711a553e2e0f984fd09e613ac27c8d351f12190c0258047009236ac6a88cd91a2a0bb47c548dd83e63e24321804b008e37746ac88dd19bd381e01292b700ee012c02493631a1e23746674d8d992a190c04c4d6981d23212662c1ef2585326604c8053067a0564195815b222609143218c950bc21604308842111d31934642478b8132014c19e81590656056c3c58c6f0b02444c1228c7703de4b0c3219105192a215c2f088e90db2326464e87210c1d23a60ad8159222631dc0f7856f23421934640935d19091e2e474809903e6014c19e81590656055c0ad9113048a1e2c654856f0052331442b9105033e0a940a5814d194e328c679c0410c2d33160ad8159222632a42b78643234219346608cb126ba32ca3c5c58103e633cc662878a99e7056c0ac91130b02190c3268d43000233ae21091f4998b15bc961910926d51e2e01281f304564b0c7c486430f661ed4004804d00961e1c8e580a5081218443c585e11b5523a604c81f302b2056c36c86d7222633cc4748cc51a8a3e24321804b008e381c6b48ceb05de3e2a679c1f31992351c7c486430096011c7058d6d11ba33b2474c47902b2052c0a691db19e522fe45f85ab0b4e35b245fce0b0b5e35923c5c78b0b5216b470548a3809a0eb23c5c15b114635b47058cc90f164adc67648a3a256228c929814b1a41228e0a58d248f6f17848bc43f183ca34ba04cc8e907e236040298159013204ec16882ed05e235346c887b726de4db49b086d70382012c9b347b79b221b5c0ac815b26ea00840c58d2f0ade07940e0804b00a231f40728cd4813305640ad9369013200840c68d4c8133344402a83f11b02164402988e926d24dd4656833d02b20cac0ad911300420914697802d0ade079404c814b029231f467c83dd08f235d46c686d90f6d026602a818502ae228c45f8901013204940949174a6eb0efc1e693739af24dc62c09084a6d34da4474536f87a6) (q (ReplayFast.packedGroup 6 0x361413982570de62b6299bd2a5067a0cac100824b242949e60298dc101de32440a3814b1a0e11c46ec4ccb825e380c036805f00d229f66d38c911a3e0f2493c8dd8825f380c00680531b820cf4195936d1996324499b806500da01a46728da71a3e03b46c2824b197e009495b80850ef604bc53e92150de504be1c880450396071c097913701ae2482097c12f01ae2d4a99bc0531b824cdc6b08ccb19224db470193771a3e01ac6d3859d00a637040768d85197e4d2443053779ac2332c648936d1c0601140298dc101da361465f8257004a4adc04293758a9a1de29b6c0531b824db49bb93751bd54dde0f98d84a6eb380c00680531b824a940ef833d0656361412581ed24ca3502665c05319954db60778c90a107420c8af4e0380a63704076809c80a736140298e031b4d4d860ac815b031a01b40104e038c9a37ac70186ff224d45ce8b9915ea4f311c40a38d0680a7014c2188ce480a7014c0708cbe80a7025c9b68ce524f24dd49b08c9100a6079c6c24053a6c232449b68ce5012e014c012804b00ee1de48b0908100ce018c6d38d1f23df16748f78f94a6eb3584032809ca4f34d84648809724f14dbe0f18076a6c34db4672809726c14db604b936d192210c46d3806100a54db6065844126d3025c9b3c07101e149e622084fd09d610b41e283d11b4e37ac2bd9279001a014a2a6c185210206fc0de854d025e002a9b1c0db01394d8602d8052a69f019c9a74e0f878a383a9aecd791b8a47646aa53539a42052c6ee53398a1a0d6438e53339b2a079c6b85283869649ae8a69243a0ea0e22915cd81079635d28f2c0d71519476e5ab913b886610c46d54c9b80da49aa63ac50d0e392d5e27e84f309d613e466d910b085e336234dcce103d2334a1f0c3e11a9a07cc6ae43e183ce07ac6c041d58d3641b48a741a198fa075463883e101d2068464843e196ae02740ea8c7100ce32040328c790b3a018c63a8c7d008a0cf419985771936325413a82590c8a0f846428c9d0b421ba42e885cf10fa077c1df8c8923b2479471c4c9b96ae02740ea8c9b18e143b6929913aa10b168437785d09ad300642cf90ec9937167c64d45c98aee006419c84f90b3e172264dc5e101b618ca5abc1d518e231f4646864d1ad10f8663a8c79190213cc199833909f2326c17f84ad090e0b5c5ab41d598fa02740ea8c8100da0ccc065833d04e601ac27984f9210a168c8ed8c9101e20f8431f8c95193a18cc31a83b50aaa1cf491585cea3b7075464090850b4631f404e806d0666032c19e827324860f8432c91db1909490e842857703aa32042d1809d00d6173c2d184f309f20ed464e86e924571bf42535085813a07546408c7d00da0ccc065833d04e632343248c910c86325464cc5a90cb131be883842104952b8e06580f083ab075464480cb01e2055c9a941d5819603c406b809d193231e40348c75095e13cc27c83a7094a2b8c0e881d5090631bc63e833d0656092c648822f02522c020eac33d01960ccc13c88dd067a032c19982790bc202740ea81c70032003419584eb067213e4122858322f206d4210860d263e1994929872e95c72b8c21b8c9495c731f42d58ae3191a19643248c9095c702740348c75090612bc27984f9074e129457183ed16dd32662578c7d013a003427584f9037232640ef934b03d232342be9289036a379e163847a9933032c04e81b906660cf41398c7d04ae167402291e30f7e10c421b8807190a325457191f1193618d439e8c9c95c712bc1d38c6f18fa0cf419584f309f20f1c1d48c8d0b3e18d48d78659049632441178ae30d5a128a47cc15902ae009c8b892ab19451ece2a0872e8f17160401b83ef2109027604c80ef0139026604e8099031a3dca04ccc990131124e27e84f309d613e4658822b1a6902663c5832b067a47f4122809d0132014c19982731bce23e49a890c9268e48ac016822b248633143d987870b0200dc2498081074a102441c8cd9006e47fc436524399c2095c6ae522b9a56095c66850c98bc2484247cc0991bce0ccc19e82730f160cac8fe8245013a43242af88f9045621b4699510f9a564d1c88b8d3ca19302747b9c15902b600dc0104de786660cf4139878b23fa027404c8cb11956328465481e104ae379a703c74d0e5d379e0ac815b006e47fc01083b90102237a3c5c78b1932379c19e8c99065647f4122878b013a0264199833d04e605640ad803723fe00842b1863326a223e411590c89bcf10c46504c9981ca02723c5c09d02b2056c3c5818b006a00823c5cd551966027404c833d06560ccc122800104560784072827319b6095c53b807d2671124e0ac815b11b600821cdc0e504e5027619e833302b6027464c8f73013a0e6c6428493013232cc3c5910f067a0cac8fe824503f600041158d991bce13cc27c8ec10d3e12b468b8dcd090e2a026f3c1ed00024a247608d479a02051c68b4c99813a0e6c642809902b2056c64c81ed2226000264ccc9900a6178404c878b013a124c887859f0c660e6c6428d99009a351c19e83331c0e09cc6f38d549c0f014c2f080990f160274249910f0b3e18cc13880f099330274249839b190a02643c5910f00a60cf40ac832b02b60efc9ac8e0719310e6e222839a9a8f05640ad911322e10e6e0ac815b0736351c8898c769a8f0e6c2498c811a8e489e2178c949ee7) (ReplayFast.packedGroup 6 0x4c40e788f91b4532862798333067213e433287210e8d23e666c8d75025e32c40298493256e1de484091171aa21dec3c28025010a160c04e8019001a0ce427c8c730bc216ac8bc86330c5e071c0da81b3043a0294204860d194236ca249c3d119ca36620e7c1311a920274022800d025e124c1e58ced00d223e401280770ef61de43c2916119de33540e7864319cd073e0348ccf19aa186432681ce99df027403480530b060064006833909f202142188437039e34842f085ab22f218cc31781c7036a06cc10e80a5081218346928ca1a63e1cf433241cf8b1e01141d6847d0372014c2c18019065613ac4298e39117e33bc6508ddd1bc6178421081ce99df37146e682ef1d863742650c00d267e014a47cc58f079604bc0298ca1194e23e43bc91611c7210c465b933f196533b62c783cb013a01140068053067a0ccc1398ced004a32b46508cab10d210dc21887bf198232cc40385e1267e0eb40d88cb709023322676c071013a01bc2c783cb008a04bc03b8779210245841d6847d1a1a41746694ca999da169c6548cee9a1b0f2c2c7809d008a04bc03b877922c20eb423e908106660cf4139807100de003421b8d0d20ba3532686c12f079610c40299117239e35542f08633117e43dc99f8d5889270274022800d025e014c6c08cbb19c200946e080770ef242042498d1b00d235742ce88608927338465d809d026235240388123092601ba654c5e10e7a18c2249c053001a370421b8def0b56178402285830032124c10e81b311c3071c319449380a617840428025025e0cac27580770ef61de43c29161014a214c2048df5039f43b430641319a920274022812f00a60cf419991711ad201dc3bd8779220a45842498391039e09cc0e8827900d2071c4708d811a7a32ec6708d1b0306435404291370a8a04c41d648e187220274022812f22e201dc3bc916122f6163c1d68d6119a232a46868085026204d4470800a9ac30274022812f00ee1de48b0858f075a0e443bd81831ac233546568d11010a04c489b4d61825e014c7c4864d11ba32ca249cda31aea124c4278d32839f02746b08071040e073c022812f00a635246b48deb1bfa369c6c28f891c07190c6604dfd8cb2014a6f5c09d00e2081c0e78069008a04bc8b880531a9235a403b877922c200646c08d3d1976338468d90d5086e214c2ba8def1bea376675f8df29ad345ec04e800d245635a41e58dc19b820f146dd4d699b460f446cc88dd18e535868bd8d49013a0034038812f00a603c46b48d851ac237042498cd901ae29da6e0c3cb07924cfc6ea4d61825e35246b484fd09e601c4078917b02ae13ac27c8d611b82369c69a4d6193d629dc546845708a60d546b04dc1813a01148b880770ef644146c286250502213c6f74da799a210dc6a14d85a67a35d26b4c07101e245ec46e80529ac32a4c9978a8e9a930274038806701e2027400680531a830f5c9b84d2b8b2e47640df826119a9347e6ae86431ac9341e1eb8c769a07019c0784cf999b6345c6598d5511f20094042825726e923e603b92b711f133961df8c76993b437c38e4c778842441a1f0c5a90c65075e6aa825719b504be02981df03ae04bc63b85830de6027400681b5058a0f840348c9d03e64d546814c9d83ae04bc1f081df18ee1bcc04e8069193931de63b8d8103e234ba63bc1f303da34f2097c1d7025e077c0d08c7d191a1bcc0f78c76993b075c0ef8d111b0207c469785830de602740069357028e33e20ebc1df193a1bcc09781a103ae169467288a12665339664e81df0aee1bcc04e800d036a0b1c94484f909d611ea0ebcc9d03be1bcc04e800d0aee06d409781a11a0e35a42e8830326660cf4199806504f2075a379c03b0de5327609781df192216946728d07193933960978c9103be33942d28d491a0f15dc6654ce58b4a15dc0ef81ed1b2a332e37f85d0997f0cf419991e1252e1a7a648d34b1a9a34bc0f18c7c98f334ec0c6815902b60104010806902963432400ca7d1002323253eca7d1aba078c69e4a7d83d607c4695480198f2079463b46f38b0609040d9469b80f602621f7c0df013904be0ef83ef0132017c02e8d0f1a2207a40f08d1b1a1a4a2489c812e87df0fbc006803101390fc60ac815b0ac6008204cc0ef01d602621f7c3ef01de077c1f880831ee6063434d43f18b02048c0ef84f309f2016c02f80610d360fc46b491c3095a3ac437981e11aaa44ec66946f39af244ec66a43f1a68e0fc234dc3f5269a0fc66c083f11a990fbe07781df067a13cc1998583227206d40d982c50482027402d805f04e604bc1f785e10c6a06c43a384eb09f2228423d43ef813a016c02f869b07de018489d469b8d3633521f7cd791aaa07a46dd41b18b4e18ca097c4eb09f20fd48ef847a80a7014c6e0812f01da32fa097c0531b8204bc1f78c9107d637640d8814d1a0d06c60d88d41008605640ab92aa836306c4683804100a6370409783ef192200940d88d0707da37ac0f8856f07ae369c1f58dd9077e055c3798dfd10e6215c95991051a3e20040cf46f3836211e468341b180a6370409783ef19220fac0d8412f9c0604bc3798ce500ce016c0318a7c8de7332c6b0812f1c0600340298dc1067a0cac1998339019649e468f805d00d632446d383cb079237ac6ec92a508e211bc6838dfd266e350412682cf055a))))) (q (q (q (ReplayFast.packedGroup 6 0xce609788f90926073c04e8339008a36649b0806b00ce33e219cc09d00e20ce4681809d039e124c09880530b9211b219cc09d008a073c24988f9026204bc02983db1962009403b8779210211b42cf833900ca018c6a88d151b66494c90d8db088db19146d541cf826211b40128027039e45c49448ca2839f014c09888f908da31cc01481cf0002038421888a0839f014c47c815702b6073a236c8f90262014c639867b08da0e9c0708b5723b610dc6e2467b88da014c09885770bc219ec30680bf0c1d19ee098859f00a617842368577067a0ccc2a7863301c245e4139454f8b3e17842b2886888db0274029813111f2153c19c806300ca167c2f0804d025e01dc3bc9161210218cc3178251241e343c4298d6d0e7a35c219cc59f0bc20cf4199915d013a00642bb859f0bc2159c19c84f90f9e47ec43e86650cf619dc236917b0c1d21f600c85770b3e17846c685668f9f167c2f088e10139153e64c804d025e01dc3bc90810ef602741c88493026213f427984eb09f21f3c43e8069194215142a785951982442c69090d5010a44dc07a8d089943013403b877922c213f427984eb09f20eb4650910b1a4210c42418dc507ee3772650c42f086e336c66783f70906337a3e7c04d00ee1de48b09081013a01940318ca1075a1f3c21791d91aaa343c1fb84831ab11f3e02680770ef2458404e806519420eb403190811aca1f3c6904ca18b2a16746b24c99809a04bc03b877921020274098807100a6172463c80f100ca018c9ae842f22c242040268d6523de348243ec3a7239e4d4490745c9803215dc2f0859f0ace173c31784f306660ce427c86a50e8e4a54332449391f204c409780530b9235d443e8c791af2124c6558d89194e027464c8ca0995731e42e48dc8892700942498cac994f31e46bc85c91aea03842188cd49943013403b87790862458466a8063195532662cf92531b2931e602988f9026231ce1f6937090fb0efc1e293728b9323e40298c730b9235f41e78d411af1172663983bf18f2019c66a81310b46014c2e48d89086635e443e84c9076931ce63c806719aa23e49b08d4d009604c4097805318e635f41f285c91b124a346958cad0f7e124c84b4c7398f201ac6394c798262014c8fb809c98e7052c68848f9801a00f404e48bf81c20272434c32b09d618bc8768ca084bb003404e8577084a1c0c43e855b016e18420d8c4f9001a168c02984f303f63b049478cbf094e4372098c053026206c41df8766836304c40d8825d1b01151e2188ce084bb04bc029815902ae056c01e842b0ece032410e82411a7a00a412e8d5d031a4d840108da3008a0194034807719c2346c3bd8779220a45848af843710a615d46f78df5117e376212ec02900e2012c03b877b0ef24414840915f0a8a15d443081bf1be63384128846f01c64d3c1fd41b1826201c4029815702b606c447c825d004600a421580c918e609042a3425d91f206c4098805304ba31e4434803d26c131e609881b111f2014c6398dc50c8635e2639c58125590976029812f001a011403680671a8235e412e8d5490d331cc6aa804b10d131ce19e83331932038c13948698b2231ca12eccdb04ba21a2639c12f00a60cf41998c99251609ca47cc131007a04c447c842b00a523e60d8936111f204c4097815702b6032410e8c73109e1ed48e580770096011c0708cd298e7014c0ad8157019209043268d2e91f304c4029864d092506c60988053036223e463980230052009c653864d00e204bc029815702b610ac66480c90482151c67a933f08f234ec63c8d45221e45bc4394c738c9a00f4097805302ae056c639804d00ee1dec882842b019232ec10e884f199132ee097804d00ee1de4840877b220a014c2f0815709d613e40ad80c9043a09044278001221e06342d58581267e183463c914b08f531ce097805302ae056c6cc842501c6032466c821d0482011c69980770f62213a47cc12f00a6055c0ad8d75009a124c03b877b220a23e4215803d019123e60978053043a09044278d2e8927055c0ad8492836304c40d88cbb18e604bc029815702b6013403b877b220a190c01e88f90856213c10e80c8999310ac0ab815b114203240718241000132ee02980230052190c47c4ca789fa055c27984eb09f2056c0e78d3491f3055c0ad81cf1a8522860ab815b039e33420d8c1b10261124e0118492836335d46c4843703623352249c0291a5e073e2158241019106c60718dc88263027409880650362073c68f8d4c839f04bc04e813100ca06c40298d49039e124c45080251c0632b2450c09d008a04bc03b8779210243ac312809d008a04bc2c880770ef2420443b82d122c20ccc03184f31b5634849a9885f075a382c23e86f10aba22843a44493813a01146c08cbb1aba37bc0128cea839f02740068d69039e37046d141cf8796124a0d8c13101d2014c2f0809d0262018c0328d49025e23e49b181cf1b46357468d885f036237d20e7cd49026223e404e8063008a04bc0e787bf2396201c03b8025004e32c46538ca308e2163c71c8cb6839f04bc6a4813111f24d8c02985e1013a018c03281b1039e354468a91d11b61073e04e813100c60194022812f039e009403b877922c232ac3268d551a2e217c6e64cab9a22214c6c848f99c1e36ec1e58d98839f32ec6538cab19920f2c42f41319a92) (ReplayFast.packedGroup 6 0x47c7054ec38f560c8a75fc89d0f56151a75bd06b0e6d38f62c190c69c1f0dc41c54e0b899241e2701d0871ed537f63128d1a9beb1dcc44e4dc18b3e37026f9c7c3071137ae6f58f771f5a39226f5cdeb03d607c47b44def9c963ecc0f18f809b930d6c15c8dc89bd738dc0f28e3c9bc70d648464ddd82523ae26ecc37b23624bf26d3c37b1b4d37467258f0b028e3cf26b2c3590a1a35926e6c1491c51372611e83429b8b017409d4dc18b421d2a6d9c3370489330628c8cc09b6316843634dab86f6328409a91b0857b0af41a14da7842209cc86180cb0c32367c0bc46318b3e18c26d1c3bf0b81367e83692fc9a3f0e0468f4d9582520b6a672c51919c936461b583889a23041c6884d8d842a091a6c4c337059d36161a6871a9b031b043a54d7d86960d245064d798c5a44a268fc62d0c56347a0a1c74d0d5e050c3974d75812e09326b8ccd5113d35b60c88d2a9ad34bf487a81789acb1c7485d84269ac3138c9634d5d8e2a08541a14d17818e345a6acc1590532423a6aac50d06b2058c85d8f6a8f8f1f1c3ce4d51822a046c0104d4d86de490c2a34d49a0ea05e26a3c35b066e0af41224d458aa648e26a1c12d02a134f619b8329067a343a69dc12b17f134d614d86649a6717dc5924d2f8d5a47aa695c2990041348692487f89a3f0d6c84790af0536159a68dd14d06f24bba68bc51d02e1345637982ce9a23199c1674cdf8d7e337a10dc4010806086a687d0af1d8a0d0a686c03b24c933e61b68cf89a131f0c1c64d03a5360b7267ec1a3040d33e61b58b58997332e41674cf5868642bc10a856699df490c8a74ceda0ea0e12673c2b90685339608f817099c318b42b34cdf8d72159a66dc2150bd533661b590a099ab1ff41c44cd386de05e2668c62b0bd5333e09a817699931ff41c64cc186b6047c0638170997f17d497a4cbb842241a265cc33704991ace35486b30acd32de108824699671c2c8984cb1869a4cb2656c3c921ed075e2b681d6839f15d40e7447f8b4a11fa655c443264132a62bd927e994f0d44824470d80964aba028c05123c5177e38685de841f061c1074ca386aa2402650c3772039109e1ac84269933016490740898b46022238fc3570e3d32560f4911699030d3484447638ec6456a1f7c58307dd31f6021921498f3147c98940f9840603e2639c3f523992256036889498e3010c7c94a9186f641cc8358a9096af4b3c897838e95231cdc0bb86950246129a546c503089e14ba480c50b266123e628583890f864cc2474c44b2561238688387670489228608e81708f3f0dc434c879f071921f6291837f0e8d21a67a4814b204d214e7eb814b1e651f3e345847a8e730d6c0ab80bb212613a40b8469b8252418a33dc5070a5913f622584fc8b9332e465b84fe8a9f44fc0bb454b86620c941234547825605da27ec4b50a61124e296912f0e710b561be82d488db09d413c808b2449109e2868164884b120475b43f98c161cc21fbc6ab0a950fbe01d8241036d0b7e20d842709fd0b7616f831b05b90f9621d817487bf012c87543398b5218ba0ebc58d0da617020e7c2ad033d06c636c85c083431a14397413188421832029c06301b900c6029833d066604c40d081d718e20ce464283df039e32042d1803104e610cc32c8c94806300c409881a107be073c64081b126c1073e0d08131067232140eb81ce87bf06840988339190a31f43268c8c867306841fb41d7826210940d0c1a100b60fba0d0c0530062026403081a11b3e337c3c584311b6d06860d0809900be01e402e806101de13cc27c8031094a0ccc19e8273025e0ce46cc81d71a2e120c5484339877e014c1e083cd19b2368c2e484331b550686018812f01320cf4279833309f2018403d805f00ba01e413984a5151a479c6888d0f04ae333a018c1a10062018404c425d817e18320d0c13104ba00c41f28c8d18fa0f7c474403182620ce40d080ed067204c401888e918f90ce604c80ef00620ce4097846d07f219346cc43f9825e00c4077833300be0cf402d827309e613f402e805309d613e41fc8cdb19a6333c1e1842f10be32a488543f9825e0ce401880ef08da0ccc02f833d00b609cc02e804507f20e4409780530786355468b8767030a445c2388cb30f72463c680446d8666017c19e805b04e635d46bc8cd507860fe603c91e4806300c40988c8d01de00c46d18131191a36ec1fc809886731a6c19c43f980b6151a19cc131034232041fb833919090fde09880ed03410ce621880e118e1075e0eb8d78839f10c46384031826200c41fc83f700a60ce40e785e10b3e4cec09883f9084b03840d0433980a615dc2d281fb24fd00c602985770062167c38185ce806300c412e807923bd097609880530ece0682018c13100a6027419c803104ba073a19cc053013a15dc09883f123fe24043068425013a03ac0e7cc81244e3212098c05311f2073c19c813108da31cc9ac446d80a6073c19c83bf00e231e43b38471013a03c40318d47078a33f219cc071067202740338c7901e10ce60e783bf0ece014a0e7c053026223e463981cf092619ec6cc846d00a604c419c87cf0b4a06342bb85e10856159c2a7860c8f9f0ce402981310f9e080437947cf8cf6073c6a8804b09260ce40298131025e34cc01480770ef242048ec8dab0bc2167c070933a8cf70ce409891f700a5)) (q (ReplayFast.packedGroup 6 0x41e265cc35b034632e2928c5810c1a1c54928521f9bc6487c0bb53e9994e487c2a3437785220dda133c26707194f9e145901c99ab335442452bb869a0a2c2fb92bb20394f9625f8530a7c70e249b1d3630ff51d161c08744a7c3168c1da51438a62450c93c512fa25e14c22f5c5ff0bd54f7e302868d0e654f761bd9258a7b70d1c1c451a381ae468a259c4b30a591a0e1b1868299a3086466841cf805e073a23fc57908fd4c961a89324a7b30cf401885ed0656092a9ebc0290001097e0f5825e8e7f016439f446da21611b22a6c04f0a994b161a692c4a5bb0d3c96e488380b2220a64ec50519394f5617484eea7970d2c9e54fbb83de07847dd42a182b20a829e9c6b509454f4625f84b5165d4f3e1aa8164a79b005400680c8a79737cc0b253c99c8a078c7d453c78a0e140c4f953c5a176211a9e1c36f0a8d21ee1b7887aa7834e2429753bf8b62159a9dec4bf097a311a791cf230945139e27a84e708f54eee1af8732a6f34de444e4f179e2e08bc73e53b98a62450c1c653b783c207b471f53ab83164eaa9dac51f0e654ece6f58ce71b0631fc0f58d4ea7630dc465953af8a0a140c5614ce586ba339208cc461023105162308144a73b0a6c9ce48f986aa23e29d6c34b02c94eae0c782469c1f0d3470753a9824612a298dc37b26353a96116822b1d494e9e83a901ca74b1a747ab53a386be4c7c39953a1874a004c2b34299999e260205cc0b90041046614c8118847308e40ba539f8a0a141c2818a62a73b1a047c8539b897e12d425e8c3899eb0d6c67a5399864a1d2a9cbcc171626328c526539597c2333c610539386f22d829c8d00120460f2c72c538f86fe1d2a9c6c34d07114e2e1a58349069a28429c4d0e502ed4e1e11c81769a930dbc6a4538599be1d2a673c2bf19cd47b6388829723d94e0e25f84bd156d4e061a4834d12254dfe282850318314df6839914ea6f70d740ab8d2ba15e34ac1a15379903214ba9bbd08707193a4e74982311ee94dd61b793738a5e43940bc5371a48605e29b6c36f26353c1e79a8e47028e3c1a9b1c8190a61214e4298e44a3bf12d425f8c1e9ad341ac839821106fa35a233cc67923bd4d7665187c32039240628b89008f8f027c2fc87c6a6a304ac25d837926a14d661bc8546a1ef43dc44d52d998f24b649705357832a0a247c04c7586b21e6483b842718ea025c963535589764d4e09593519f5a151a9a7c45d152142ce859871c9a7704a469d533786ea4cda9a6c577218d161e2c38692a697160c0db4e7b8c8e3f8270dce1b1d42053473d472d8322007c00c813d05fd1a0e30386830e594d26292930485b70dd416d5191832a2aaa44cc8990dbd345e1b08d16914304a48c840c18a320d8406088a0a66317dc998534784c23eca99ec347056532062fb8c80a6770d3438e425384a60b6232fc5ad0cbd4cde3d387e31b294cce105834f0ec14cc633787189b2b0a446ca4ebf86f63afc92c532fa0ee32fa996d0770e320aa63e28761055208ca699cd3318aa17e459b4d338bea34ca1fcc36307f103160d280c4a6430d8c33b872ea6270d8c1a152f5848a17842c1860ca5df024420352eb8d5a49fa971c5550d254b1e2f68248a56f16d403882069a8712ec6a147db86a21f543ed82f90ee6137465350cba196329a062c0c50489198e85c87f48547198c23282a2a3b7476c39652b3820e0aba958c37b19dd369e0e2837d1b4d4abe0e292ab86fa430a887c371221d4a967328f15028e3d3a150c71305420d0a94dc55f0ac618ba94bd07320d635a294ac34724f1489e3428422a11b42347b58107244d4a3e1a98cbea51b37cc65341a18a2e0682945c6210c4a2e3a1bbc12d06ed49fe26491d484cf099c3f9527986e20e22932c7f320d649628b5c39122d5494e1b583711805492609581509d9f13743b04d818f32057a398c51b0c0a1a0c395467186fe3602335c51b0e621cbc2ff86051d9d154633586710aa148e62d1856692031a1439547c7a5c61f1c480522b838a42c28b5c05922d63262913c6671c1546461ba8f938fbe41cc16c81730372032c139479b9f261e6a851d0a323f50dde1bb86a123223282912c36f070948761798272a42b0a741a1520f8afa06d2133d073231d098e133831d04c548262be8248a1471e8444890a28d131a2433c8ce0a3f7143465351f78fea36428f7c45d23dd42e61ac850d0f3241dc85c4d6986f635a28f7c695094d00ce0198120999f0dd466750b9884e42e438e51eb86ee496a16dc13505b64a6c0bb47d98fb21e9a8f3d0cb056547967b5850d23c7223c3b98ca6a3bf1a242b351db8496091c01d92089d6f3adc3f951cf86e2496a670c62b19c147361bd8176a3630d7c34885170e65463e1bd8178a2f741d48a75171875e0fea058c2170162462a8b7c4b9183908961128718a2bb186413b513f820e05c289dc619019609da898c7910f4d445e2d786caa22301a413b510f9ae21cea885c18f031a09d287bc8670ca143d694d82d8a1db4bf41bd906e9b3f367c8a750eb8b06183a86fc715243943762bb85d121ab156c30750978b5648ea703c35f0d0e381a844c515222141b6343874d18f13fd634e8ff4a0bb117423d84c70ecd412623284fea03b0d241c54fad8f4e3e4e3c881509f1326cc0104ec58d1614647624f7386fe4baa0a0c06b028137f61058dfc9d8b) (q (ReplayFast.packedGroup 6 0x19246b140e383fe038c63f808b0b1206c207dc7130e1e03ea0d8c7150e1e19343248c870262324a0d4c5ad092e1b12071c08b03520f2c071908110aa077ca0a81b1037a14ec6c741bd8116038c3df91cb210221540d483cb0362201c8bf847d0096077c9fd8649037a21cc66383390b0d06f604584fb09e213a427b81bd0c2a10ac6ed83ef0b9118563689415074e022c10087110602068c19c855d0da616cc326800711ba373a215c7870c9a10aa2c3c3ef1bfd10ae6e183ef196906f604581df234215b43268de106721e1c6e541b18e261c3c16385870c2a11e437a842b1bd106a6071908110aa022c0ef81bd036206a2215c14d1a1506a60d4941483631104389870f036210ac2b541b18e261c3c0d8842b858e161c21586f50d9906c62c881b10eaa21841eb8d768363341c63b8daf1b420efc0d848618eaa0f5c3248da88eab162419f832d09d213dc0ed847b049634120dec08b008650540d483eb267e32f43248da9287a504a0d4c1a90c9a505a0d4cd7b1b3a16a43218dc681c7012c04581df01c60efc1e883d3079606f443081a9060e012c6758d7b192a47643aa4ceb87be0944388933f197a18d4a104cbd9aee361ca1e863b1b15218643087871af5218664a91d90eaa1e1e3868c708eab371c6ce83bd19b91c36021833f065a50fa366d41b285236d22b5c56b0ada37fc6e58d071b5d1856389870f058e1bec2c341bd9afe4764a1340e38116077c38a84fb0e260d0427884e90e1e062c2c480e3037a185432f8d9303ae363c16385870dea365a30ac1bd282a35dc29d842b1b1d14ee38787110ada075c43991a11b2635fc36885a71b2e362c3aa86410a7635ea215c47908de33ec0a68d7e837b50542c8804b10ee0b4442a81bd1b1616a42d38d771b264744a1d8d12837b1c3466b885b2396012c03b802501c232ba071c04b0116077c8ec80e3037a19346e343398b121c5438782c7034637fc663842b0c2906f60de808a81f70b1c2c340e383be022c64a804b23b203ec42d91cb27f6038c0dec3df04a21c4431a40e399d2038c66140fb83be012c8ec94150b12010c045820103fe1c5427d8713068213c4274870f0316192407d85a70cbe37ec6d6933f0842377c30a887319fa3824373858681f7192402591d9282a06f42d480fa837b50542d98d071bf503eea0a83df04a21c4431a85b2811708040ff81df0316360c6478d5f01161e1c19c8ceb008650542c585a90b4e36946fb885f1a3a03ec3df886119c61b340de40fb8096472c40393fb0a9232f407d8dd6837b012c38a8711037a37dc2cd81bf10ee094431c85a91b4a38e43bfc8090efe4ff271cd20b22fd06f638a87130e22169c85a863905a209440de4ceb86721e1c10081ff191e077c6af804b1b0637c48ec87bf23964fec65e803b100e165c0c5858901f64ab46eb8da5086e38e46718d1d0d9a33aa19cc2011b0636fc19c86451be134161628c70867308046df87871abe1c543889441067250541008da50b3a360c0ff8c8f0096077c0c585a71bee217c68e80430d9a4ff485387788d9b018c0128027197a1b3468254418e2a0cfc19a871104e6338c31c84310b523692a1ec715067e0cd438885a9077a09cc31c4787877e08040ff8c8f1abe360c0ef8589282a441c2c58409287a51046d283c9078a375c6df847103b631dc65e8ca51bda08bc3c380e919c5510610084e909ee50e463882c7058a508c23d543d840207fc6478d1d28823694a1c8c71058a50f2a20c20103fe323c1e48dd708e250f60a38d04811708046af81ff191e0cfc196830701163474a1e804318e250e46d283c9078a375c6df943f81f64cfc125543d860e08040ef8c712872369442f943d1bed022e1828307040207fc64781df011533ae6af804b1b0633ac6f8408b98e2022ca1ec6eb1bf1022e6af94391b4a5054021804b1b060cfc1968df70b66022c65e824b004a32b46eb933f1b7e0f149fd8779287745848fc917e811750e46d294150b16010c0c580ed00961c446df83c50862338c031808b004203f4682802700ee1de484091c1037d50e6a0a8d830b5237c4a1c8cbd048218fc6f65439a82a16a46f88d83067e0cb404b824b1a0e19146df54378e261c4436286c708fa0b44a1954358d323852a19d10122fd48e638a87132471329601280271949429e84091611f2a06fc85383aca86301ac24c83d9076d50be12c942d8c422ddaa15cd571aa6341c6b154298e2a1c4419c54279b42377c2d49414a84b375c1e58c8aa847126409954218e1e1c443ab941aa83f076c125541d81de374aa0dc6431c2150666c586411af5505e3208d770b52362aa0ac7150e26062c2c48566a827190c6fd5411a822190c6745411a10232546b384371aa5503e116915e9d1708b4745540d8b0a41e2a05c44f0bea3272a04c59f0b56081aa03c5910b81487619b921ca80b0dbc8a34dfd81ae37f2a01c3570bee327268fc7111a3d4dce2829372a70b0df49c252db86be144c96d540182523eb48a753ff86b6423c6ae86328f7701743f3478780a220e43c387baa7f700949fd536f80524dba9fec04b27f7079c03b517f8b3a45fa9fcc25119314fde83b93389ae335c49695379a6f24b4a9fac52124814fce2768542a7e3017c0ec53ef817e09229f6c5f915091d8e1a3828b0bee1d8a9f5c12906ea4e1a83cc50f098a) (ReplayFast.packedGroup 6 0x482e065931aa38308c41158fdaa2f338141168d96a2e71db438e4fe7867e3f9a8b6c001276e4f22896cced278542ee7c090b39f4a07a47b750a7a1664bf2852c36f27cd428605d81709fcf016c12347c786aa1f1a7e8c44b27c93f0e1a68cbe9bcb141c6f24f8386ca06827b0d07512093aae75593c29bc3112c6f04ed38a0a4faa755d0e509f93a3e283834b280939c6282834d280938e699787f49b9f0d846e74e0d8e9a0fe2704c8171085378625a8de1278537fe25a812b270d37de6fb8dfb897e14b26fbc34d19a937c61b78cd49bcb14ac86993249bc343942954ddfa1ca4f926edc44507fa39c26e7c0bb2159372e0aa87910fee0e226e3d3c302563eb26e1c27f0416346e06b8d1a882711142094daf8ffa24126d6c0bd19c936a697f889d0f5645326d2d08712091c7e48290870e3d368628e80bd02e1362e1a38d4c9ac70dc46b14d898a3e03b46c3c36502e135be1c090c29ad70d346a64d67817633926b1c3471ab7499493c42db85221a7416d47c38f86058a6abc34d1b21354e0fc923a89270dc42494d2382461a542544d1d8246418a683c52324c1080e10181b49a0b142c9f44cff99fe10dc2178ed099ff3ef42188ed299fb144c291874f0a8533de29084a299d707bc0f08fc28de71bcc7e64ce98a421292671cfd11ee208c47474cdd8ae6503a66bc0eb0491331e1158eaa9987149427f4cbd86ea4f0265ad12d02a132be1ad81a31b12427a441c8831bc532969e28ca2992f12f42984c93850a4472647d0732299322e2868f612671321e3d08891197d320e3338d5498f7032c99a4c7785064292637c1071bc52ad61ac8cbe910742ec99c486b8df21a4a379cfe7090e3cd2366c0ef01d61b26750800104563f5a173c2e724d9162e2f085e504f115ae2a99364892f017c3f342c7808e0f4403b41bd809a00a48b941b186ae17dc282871c8263035c495408b907e0e3a02dc08b00b603ee163816680b7022c02d85890a7613a427b847a80b707cc02d84971ba5016e045804301f604c40d883f30106016c36681bc87d70d648509338836303ec2c4808b09d213dc0d8434187ba46320f5cd771b2612046bf413181f6022c2c484e909ee04c41f981b1a2722ad2098c0fb0262022c0b38589008614ec041805b0d9a06c46d28ce3086e37c20d8c56b0bad04c61ee81ea81f7162404581b10a760d041f58131282a162c07d8da519fe167c2d280271aee36b44358d5287d706c41f5864d1aed0faea0a85a903790d060d8941519060fac2d483408ceb05740bf41b1a82a162438a8713036216948bc81bd085e37c21a0c1bd191d07ce29f8674836350542c481f318fe06c43228c8f0b3e325a0f9c341282a03ec04581f30c9a191463b8df11bf6359c63785a10de631ec7068025195a220c22586c91bbd31dea0a858b01f6022c3888c7683e701341a094150116059c07d87111b0e353c3798caf004a321c6c181bd03e601dc3bc908127f218d2643c59f085e362a63bc59f1bda357c3798c772382218263dc42f198531de2c4808b0a763292637cd8b03ce359a567c53b24612ad629d847a8683022c55a8c7d0bda0cfc196824b01c21b320f9c071067e0d0419a81f327652ad6325863d1b1521ae12c886183ce012c93d93fc8f0f475ca1e47558e2a167c386c7110c5d1b3638a833f066a1c4431786350b5609ca364c4d3156e134455a44d389a6133c56746c78c92370a33ac7010d91197e38987110b5e0bbc36346158e1e1c442a0875a8b9338143248d968b0f190c6cb453b807e4a6227dcdf90da6384a07dc3bf01f6441a215c7150e1e183207dc58709f6022c01f857d036610ac07d83bf067e0cb4238853b0b92320c6ce83cf1b41161e27d83bf0116161c2eb45c98b92321c1e08c8a8b930f141e48db88b0f13ec04581670ad713a427b868b0e0611ea27dc4fb085603ec6478da507920f14a1284971b7d13ee07d842b09f60efc045833f065a31f4883853b817e31ba27dd16d190e0f2c6ce442b81de10ac07d8335067e016c02f82730e2218d427d8d9d1aee19146d644fb866a0cfc13987110c6a13ec66b84371b1513ee388863509f633743228ce889f71c4431a84370862371a24bc08b0e1a31f2215c3bf092d06160c2916a81f70efc07d853b03d7022c21540fb81f604c61f5808b287231f207dc3d107a615ac07d813103e607ac0c585890672353a07dc08b0da231f427d86d301f6372c3868de089f713c40c584e90e2a13ec1a085890cbe022c63e8de50e1a373a098c3a701161c5427d834109e213a40c5858902ce505419c865f054a16a42c381311b8e377c706846f1c12196c33a886b210247447c18d228263162431d86430261161ea15863b1acd15ae1d3808b02ce0b1c2b5453ba82a16a464b83bf07d6323c3208c87011631f42c4833f065a341ca0f4497811649ca215c06124e50fae0c5857d24710ce638a8713277d04c638a870f1b0e04c46bd41bd8c9a19046c5408b83ea022a0d4c7130e2216bc36240e38e261c4437881a88117038c6a7808b282a06f46a985a9067106f60718d4f011606f43268d56837b038c0ef808b1a9e07fc63d81bd1ab60e9ca0a83eb004e33dc23c8d6b10e621548b085491ade169c074941087d7038c0ef808b1a9e07fc63d81bd1ab650546568d6f0b4e0ce63218d66837b19346ab83eb18ee)))) (q (q (ReplayFast.packedGroup 6 0x16c698856f1a9e07942c886190da21bd437585c11b1e364c42b8855220a42040e791d119f6344c07e825f0f760174182813a84bf216c8e588552102215c8828d8300b634c42b78d4f03ca1c1c3878c7f040e00a41ef8ab9058e213c0cf820b06ae097a19cc3390b561c5438643398382037ca0c8d82849f439c180861683e307e493341db83de07846af41c181be07040ed8dbf0c9637b20edc1c10c9a1b1a0e0c1c10e2a1c3c2c0860e83af096401288608383016c19f832d048a1d9c7f340df81be00120ccc6250c422e22071c6252859037e38787110dfe1d5a002c0e303be00146fc805b1a96037c65485a50331037e06f8db5000a37e407181df0af6470c70a84971a16016c6a587150e2613c427b8de9094612040e089990ace16946b981e3193e00dc8e481491a5107066f480e301be36d402d8d4b276e06666b981e11b2d038e0028df901be36d427884f701c606643778703049e128c6f481d70792327c1028037239106a610285d6833300146fc80df1b6a13c427b81a90b42197c6d881c11ae60bc42ce84a5033232a20d4c0e3000a37e406f8db509e213dc70a8599035207c425184ad1ae606649318c9f078a4a146e9419981be36d402c80e3000a37e402d8d4b0e22081464f8d9700520f142bd84711ba6076c6858ccd045606643d79081037e476412886351c21066602d8d4b0e261c3c0e781991c260a9443541d79a52385419a833b07924edc64f8d7305fe081416b8aa0835306a407180051bf2175c0028df901be36d402d8d4b067e0cb419d8205193e365c1e483c50af637a46e9846f08e2076c7098d0b059e333412282ad04562bc20e0c7130e22168436241a981be36d41d480e3800a37e406f8db50e22038c23e824f038235cc0fd81a9157650d455b41c181be36d40028df901c6093c38a87130e220704708859f0af6159c0eb89aa849f1bbc3818e15090237a20ebc47d0e261c4436294351345070630c81b9067e0cd43888d9704ea50ba071c0051bf2037c6da81c101c638442ca81d710121f040f88d7300b247646cb41f189e213dc76084ad094a1bc432f41d7a2fe0eb46b980571d8234a2071c0051bf2037c6da87150e26167c07188e72765038e02d80e31a9507060028df901be36d402d8d4b1566038e0fd82051ae6327c6cb917f00521dfa002c0e301be36d40eb8de9078e163c02d8d4b0e2613c438884f7038235cc2d5824f11020bbc93b86e70d9e327c709847d03e2228c0028872849f1c5406f8db503ae37a40e08d730b5606341e385b509e213dc70a84a309021b5c61c86790e0907061e3805b1a9615bc0f28059038238549b5800523e1070602c805b1a9607941e3858f0ade169ca1b86d1280e070442a82d122c24e320ebc0df1b6a0ce464f81d70786374c3c585c883af075c378865f1ae6093c06f8db5286e169c071433983ae1bc432f8d73049e037c6da858f00b6352c01483cb286e154c2d38e110c82374c19c926911450ce602d8d4b0e2a1c3c4019105109e087431d860f1c09075e06f8db503ae327c1e5805b1a963854127856f0b6a0ce48d0846f09f50ce61e5805b1a960134014919683af3854127842103ae07e417691bd2391075e06f8db51ae6093c6cb84e900ba016c6a5856f0b6a11bc70984fb03ae1cfc42b80fd220a0ce468544e981be36d41e18dd30f16192470244219c2a037c6da805b1a960cfc19684f1066a0cec27b8d29095a121c43a8d7305fe217c16b83c31ba61e2c6cb82471c0a08b4580424f80b6352c0f78d9681bf016c6a580df049e37e40f293c0849f037c24b81df0b46471427484f7195211ea06fc0df1bd2093c6fc85a3237e11c46548d291a1608140a38c9e849f093c3c38e1108421c54387863b22923812210c42127890ce602d8d4b005e1c4c387819f039e0a9470986fb2335093e6e9864d1b2d038e2c38e1081bf0ce42d18df901be0f4c1e6941d193d037e07183390b62168c42e806b00b6352c6fc856f1ae638549b5824f10ae215464f91052102037a42ece151bf21b5c6b984af09e20cd419d84f71a52129c17f848505ae2fec0a493bf0e090ce625780e31c2a016c6a584f109ee3c146fc856f27924dac42a9081067234a425391d1112a35ca19cc0e31c2a3c146fc805b1a9615bc9e4936b10aa420442b910500d6037c64f8029109e093c6b9818d067216048bc424f80b6352c70a8df90ade4dac42a90810b1a012c0a6887710ba342a06fc05b1a96093c6b98d97192a331467880df19994f267828df907a60f3464f8dd300c216fc3c58e11278b18ec7024f058e2a1c4c2bd91830771038e2d680e32432327a071cf051a52038c0a58de8a783475c6b953bf88f2342a6d8c7130e2236c29dbc18d0e2a1c4c1e38df90b4a4ece2bd8566a71b169c3898711216a1b3c23e83ad078e1bbc6fc44979b2e077c02d8d4b03da078464f84971ae548b60218c7d24de48b211ac195046902e605780b8815702d405553878b061eda8ddc01123754d962fc8a0ca2870d1c8a153478fe6241299fc44b0a6132ce1b8844b0c4232ca872d0e52785348e839906b20c6348c969532f8a0a0d3466accd50a594c761b8938ca637148c3a15279869649e2956c37f0e914a663068248a4f70dec2a384b5263949ce76c93471ff549b605d8244a4cb04a465e52398cce1b82918c37b0a8d) (q (ReplayFast.packedGroup 6 0xc8a19ac2990ac61564009818f003206440c5801d02fe26bc180850f1dea1c3c1af93bb108a0b3c2f6874f020e00c43088c831a560cd44b181d513993bd614c938b1a9a24143f987f520e61e646bd914f116e258c709cde31c23041c83c4d7ba29e25ba641c4bb1b8d26be14c8eed003e004c090817f041a41e466689af190533366668e111b8e24224d7d07906de3bd40878d7b0976384c1cb88f9135d3bd66a689449af706340c58dc70d96055403882071dea1e646bd4ef5a0f2157c2ac8ca3135e36061cb85ce8d971e443fb8904853308340098019003e062c4c488fd1e1226140be88bb06aa0a64180893b0242043c83c8981027a04ac25d8ef91dea05441158d810f1d0a6600c801f061604ec4ad81291312157c0c6801903161b2c08382990a4213149a292408533256c4c082992262350a365c95b1312157c2b2819103160b3c83c835f0d96260414c898f0d3a1e942868f3b1e4e1e6411593ce9e13149c4c484bf02fe3c244c7850527d614b44ad883f060241dc3ff893a9e130d9467883230616348e1bf837d1c110c8e0c8818b023e0b3a12dc26104b63ea2106c307060a22cc69188fd1276256c14889850032007c1ba81290276453c3d287a70f561e443f188271b2a0b6434a834f03be060478489811bfe12d426e84d902a6054419193330916009c085820d22d53c262af818d0032062c26493450951348e1838eed060a007c00c813b0abe06340c58f051a9a24144b187f3099233cc4b993451a453c161838eed1dfb36443f990730d353bb61a3834911f5259e4a589671dab0dbc1a38cee9d6f4c944574e9591864c944a04e8d8bda32c273cc6dd24fa0e3270ac62f04ed384e4e284c11331384648884bb121138264c98da9123938167818e7904623c220b5c16b0685361e28f8d869bf33adc93c4ded916605fa6c1c357281535561458ff69a9f0d5c2fb8d549a7f1864939825b04b23b52698c7a5229d0cd619a833308ba148416f41db88ce10a206fc18d0316037c6c18d3103ca353a06fc18d0316037c0ed8d3e9bd31cec31e852e9b7f36fc118822f1ef936fe746822d1d2936d67b681e91f3536c60c6818b2175365e0c6818b1f423f140f08fea9b1f0fd40414d778a1a478c99c4d5588a232726a5c9d1129619bc4ea49bb8c160d8c9d549a78c1a4eaa4abcc7523ed22ce4d3817d12ae22cc087893b09a2364c1a58945278641cc3f98d77127614ac6c88938916722cc45d84d11b260d1c6414957934e05f43a88957116626ec45d4957821e24ec4ab8d13869642aa4d3c17d134e22cc45d84d1068e26ec6c98c839a9a231a4ddc34709a21d4429b89051a9a235c3f9934f118d269e0be801f002604846a58c83134e263c2868de30a1e1e5c83989bb0ea235544c9866706f6382c9f48980937713446c98299130214ac2a3837b1325269e1a8836f134e1d4429b853f120a34b46a687f30a1a344c9a789c8934f0dbc00c801f1b1e13446c989c9027a04ac9f48efd0a1612e44dd8397134d364e28785630abe15642b285210a86115422b93a09b1f0dbc3dd4d7f8a1e13442a14c839a9624ec4a9850f1bc61e5c83993c3128a320c7054d7b8fea24126bbd27912ad352e2688d4a9ae71a54356873711ad357e146906685330a644ad47ef87fa1fba6a5c7530a26004c00f8d4b0a8613b434293192311352e34287530a26158c2ac872b254211543084d418d0a382a69cc347256134b61a8928c9a27141c28689d90ea62792685c8910ffa4f6a67dc75102fd33ce29292ea99e3055c3878365215d336689287f29227244447d866f1225333647d810f115526de4d789b712fa1e7c4df4ca99a920e3264fccdf224531fe222923c97131b042928f9119c244a245fc15902b6008445f9326957309e43db8272956f17d41fe8445191526ae9218176934709fc9ae48a38b52115c1dc45eb843217aa44ac34d1be1221e355862d0e89220683a914c90eb09fc4434873896a14b2436c6bd0d6e159a435c4b50cf521861a692c081870d9428f811d0185217e10890e104e642b49c382448f870d2c3e1927890bb1e6483b908c881b3824206484f8a4a1d0a3ddc3470a1a4a323c5c5130a42150c480868520f249040208d408eff0dbc3becfad02ed1cfe3cc90771bc6426438d470d8a46144c3a384170e911c1e8d1914c8de30d1c48246cf8052078c025908310ed1b1e11e823f0685197e287854309da185e679847a8c2b168437785ce8b93148c31a45c183ce47622cac69120ba46c22c3c36326421a0c86b86010acd105e2d3841721ad14ae357887c89f7019c1db44e98bc216a42b3449798e20002210c34d051a48921efc5211a710cee9c4852a811f178c047840686730ee42ad8406858f43fc006925e84bf097c77684312025097e21784331db9080e030886c806b00d410141f38a0a45ca0f5c0fd2409073e1a68cd91b090706025936e81bf016c0f781e91a59001606f86150009037e06f81c11b060ce40e080df000a50646c18d7b039e0f3416341cf9b06016c6988d4f03ca35ec38981cf287a35dc12f943308fa1df40f981ea84bf360c6bd81cf04be1c4c38882d1216a364c36b82c783e635fa12fc1cf1b06016c698856f1a9e07942c88711156e311c2e0820710aa42048b0825f0e4e35da12fc71300b20eb47ca847d0d421df46c941cf9b06) (ReplayFast.packedGroup 6 0x232c0c0833504ce1a54290855f0ab2006400f845d07be129c091813b06020ba42e8836f06021c441a5818d031e062c1c487f50fee1e643c88765020e0aec6f1814f14fa23d23b2c30106960634009818f0032062c83c866705861ca48f688f50eca2002465c181066a0d2c1b783890fea1e6446589e50e520b046f148cb83020cd41a583890fe614849a748c391660c0c45985210032143c22e868b1c16439c25348b787121ca43fa86670f32384a133c267066a06041b7852106961174452c4a7024626aa160c6671c21099e19a8181069622944598303060e1ab4373826711ea357c4f242678a1a063c0c5826712e623dc391828d06d6245c43093cb06b617b46ba426784ce0b0483c48a5866a06041a588b7114a1b0477e896e916f0cd40c085590026007c2b28693069606440c588b706de0e2439487f50cce1e6463782ce916f0b04455c2c320f122966fc89e48d271a4c09090788d8b14341a5818b07121ca41f593cb0fea08bc63a8912866b060436283350a1a0d2c1b78d4d251a2512437c34b1b5d0cd60c7818b10de109c04b909d066921be3d08891267217b40c7818b20d20cd61b783348e470a2c9bb8836866b0d2c1c487f520ee353419a471f8ea2341a362c181139212ce1a58d4c866b20dc484426786e20d2c0c8818b0a1a1ca468887c28303234c1a68267119e0cd446b83710302356c4634181866a235c1b8818111a60d3429084c508ba0e2454887f2866b0cd446381810a46234c1a684c508ba24143f9907306de26ac8a78123116e0cee36084a6866b35ac46942998fe641cc83586da85270d34482426791a606044598267069a0e343f9906b09a20dbc6a689ab118e048c2908d7323a9099e1468307114d0606469834d0316232c133818106de502c46180bf1d1a0922133c8d311961414130d175071906060c088aa841b43442594181850e229c098c18d03160834333829902fa04c418383050df21bec103808101d61a140c0826106de3bb41c487f520ee1bdc782896e84c3007c00c813b031623f44ad8979025212f47418f2504563cd20c0c967130904c614c817d041a15642b2833b0d260c2c678837f06fa38240c089d9066a04c4133418185320cec10685590aca1a4c1858cf106d20dfc1be8e091dda0e243f9906b20e61fd4168818d0302062c8318179009e1b1448888a5129e27844978d4d024a1c2c969873b04fe4ccc066859304c20a4c3518f6910de065c89b46c585320cec10685590aca1a4c1b2830b19e20da41bf837d1c123bb41c487f30ff6206483586670d8a1c7c6d0810707121fdc3b7818d031612fc6e592b70dc11c7e4df92ff12451b162818dfa86770a640be820d06020b241618da10d8a26244ad898512fa12fc09483750a06110c19d46c5841a0b0c14c82c91b420c040be86670026006400f801d0d8a4e04391890d13aa1c7c7c4472386de0e243f987f520e641dc6bd86f78a0a3612362c69104190a6614c86c50dee24444c4834902fe1c8c1b785370e9e14fc6a6838913c2271443cd34f0fe51c8e4c48349136605fa37bc6c50d0a0832362c20d0d8a15642b28301060a1a4a362c20d0cce0a6437b938b0e460c1c46789dd0d8a25aa394ce0307111c8e10685590aca37b434946f7931223f445d898f060e0c141aa850d1276256c653810f0522479a14cc20d0cce15642b286d105321a4c18086f71176263c7b5895b26fa221237bd38b06de0e243f987f520e641dc37b914f116d1bde3338f6b1af51b167018d9085a712ec34e86dc85331bdc14c83011dda0b4c00f8019027a05fc368820d0cce157c0c6856503220dbc66687230e9e0e246a686c50fe6273417f906b25fe0df4493472386de007c0098121003204f4391837f06fa1ca413f888107091ca649a8ebf124d1c8e0c6819105fe1a541458f0b1e7a052473c42e588aa33f214cc20d0da20a62169c17f05a6083434882e48db7463c89d92fc85cb1bdc10686d102fe0dbc29f87230a42144c3878667031a063c00c818b1dda0c2c1c4845d0fee1dbc36d820701d6027485782e509fd1b6e36885b5224e1b6c34a83de8def083447e88bb02fe1bdc25784bb098226044bc852108ba115c67e8993072e2a444be879719451bde0bf88bb0e1e1b442af8559031a004c0c78019003e15940c8818b0d2224ec1858121021e21e448e82d506fa22fc07280e11a1e081c3948e051e2e133c37b48798cce21e4370818d031616d410380810b7225e243ccc8f10f1258e7368f59028e3c6219ac90d04fe24aa14cc6910615089e29084c50a85083614c820d066a24441a4896302fa233c11389dd13a21d3c8cf89e093a30d244d9c36f13660a2c1c249b38fe641cc9e189c505a713146c942278a1a1c241a4836f031a006400f818b251a24141f593cb129e1fcc1178231044e0c047b482f9027625ac1698f2092c70dbc4e8817f12c627744d7c5f71961258e1a4836f031a33c41b2851f0e6617b448289ab0fe61fd4094907320d625ac0bc830106fe0df44a789e1125e1c2c97e827f041609841548fb0866b083419a8963061605f44d782991dda0dbc106818f120a1fcc3fa87fb20e641dc40c89b302f2032c16a914d126126ce0c58f09129624346a5915b108e36fc05e89b29e1312fc77ac5050a590b9617293d4935f31e4678837f0eb9258e19a832386ba))) (q (ReplayFast.packedGroup 6 0x41cc83586db1b52237a166c565114e0dbc0c688e707161fcc83982cd0e9a1dcc7d988e320c60b5c6678fff0d5a23b2166c565114e239c19a874f11e20b342259404866b218447882cd11e60cd4453c18f03160d241a588db125e229a430c8f30abe15642e8886111cf0a2c12148618aca3fc40be85b9114e239c1a58d4d08ae266467e477386fe245a2b2c56502fa23d4472836f11e21dcc43092bb11b515962b288e490c30d340c5821d048621841c585ed0fea4eac63a8361114d0c5e225862501ae0c5c9ba4cb7a29e41d48304c8f9002053a48bce890d5e1cb2465c347119522ee04289168303060445d4c878bea0faa640c50910c117f61ab88470bfa446a637c5630abe18ca567c71106fe42ba562d0a31311266626784c5133121be1c0886e9577117426284a6953714848f741a7834e32da543c67914fb14648718e0a93cb491c79149e18a361cca44cc69924b212ec44c42f78ea645420d5c1ab1ad90bce17b82f30685277614e930093b300dc1f9926693ab154c1d249d18a120ff427049cd8cde222c4a049c986ca4ed2170c2ed05c204120ffd13903fe2b3a4e2c36f19b24f9a4dfc159259a4f624d9c4b5089637924c2c36f135525f63f993da92f317d46b2485f86fa084413981d10e1e0d8c42f92cd02b2485242fc3630e1e0df410893d92242217a4b9c5250d5a1d341c0874692df048c6ec496b869a1e9483990770fe620f499d838b0c9614ba4b3c34b0fe61fd4839879920c605240b142cd8ee60b349e3836512ce45048d8831092cf0b342818773278e0d941b7896b14fe02ec6728a9b27b61fcc3fd906b1032112c967896692d717b416685030ee64f1c1b2836f27ce0a2c3fd881911d2112c4b3cac527ca20ec5604923a3823a42166c7732406248c0638d170c16108c16682488d8f016c36345958a2e16524abc32f2439254e1408dfc929f016c91742278a1e089a2e0c04b0b81252e28b8d4087bf13141ef41eb807207aa215c5770855249e28d93de8a570cc4493441f8ea214aa047c41f011d00d62be8034928b180c66d42a9869e0aa24a0c34f266124f61458c809273016c6e4493180b6339a495c3751b29249e19f8d3c9247248c3b9920306ca0dbc49387fb10320e5c9c1933e92471dcc901836506de1a1421189230fe6249e9ed90a514f2047c6d04923a4061dcc342842306ca20ec9888a87214a1fec40c83971576111e2238c96923b149489485eb10d92446292886d0e8d22be14f866490771d340d047738a0a4ebc28389fb0a4e02f46728aaf153e0dbc1a389ab1a9a048c0948acb15461dcc56b87d399e61e863af8e888ee714149d7850713f62abc1b780bd19ca2a7c9ed843da6221fca18bc36d09b610f43e98821062e41fa396c18d0e591c36647883c8d271d3c38644b186c6182c9104243924e090c9d5836306c215940c58249012e4eac1b088bb06c6263c21387a11122063c83480bf096214343ff89890f3a205c4be88b310762612121c693124e063c0c585ed048624441928369048a025c3b989bb125e0a14491890d115d24462f68031031e06443b9888f8e1e4c4a3b9c18b031e24bc12e835b09620a140c5818f125e053c0c0893112564ce444787731d6d090e2f68693124e24e404b8243131e359405d88ba8487090c2f68031031e062c49780e1031e0644387834306d2247400c801f02fe24f4488837f0e9e256c09d8ddc927b035c48e49398bda249c0c7818b048a0d8c1b0835b131e22ec6bb893a8d271a4c493818b031e24bc45d8941131e24e449e87a112fa224405f92c7267125060c781910e1e0d8c9d585ed00620d0c1be838112b6264c0bf81d51002262249ec359190e24e6286818f0316109c6538097213a24ea349c9270ac6157c0c6818f0322062c497869303021c3c1b193ab048a17b401883430702038470a46938316063c497818d06960dbc14c89050fe61fd43fd90730f3231d440c89390d26141c8319065029214b249cc18f0322062c387836313764eac12285ed012e00c44868343070226fa49ac381068524be1b0926c924f23f4098828d11b50a6614c890484bb158c2ac818f0316091412e93aa922f00b48ab915e9227348c2b1855f031a18bc4c9838304ee032c8384911932641bc97f490d8a164f2a484c6251ff523ee0c68d3f0c4224d246bc18d1b62234c7d981e51fe1234e0f081ef1f8d233e2af85591995232e1b78ced199d18de142863725fd231e148933c91870b24185486f8a461d22435c37d05fd1e7e45d88cf11ae1e7c4634801a5b622ca3b2c50510c11bde1a5850b02c51b1687b92fc8d27053c4ea44b1896224ea33dc5051bfd15960a7817e8963053c0c0894b12a61594258867b107a20fc839879920ee419437b81070cce1b149e189448cf71d9433d86670d261bda3b2c013003e048233dc4b10a0e0d2c33d876502c919ee258867b0ecb1e5c83986c510d62512362c45d0992382c35a84e31a3a129a33dc34b0d2619ec99c469390de224233dc50710d6251484685150d263a52258c939069636443fa87fb10321b144a08515072e217449e8945096219ea362c34b031632944ab88fa8d27102c2974565829e252c0c08953129e0dbc283834b0d8a0cd625f9144829f0cd4262814e84cf144422a8542829f053c133869511860cd20a7c3350ab2004c00f85650d26) (q (ReplayFast.packedGroup 6 0x23c2485c43f02fa23641a58f60887f10fc2798988887f4b3c44f87fd214a18846ec83930722226c3b8843f01ae344c094817d11ae23de45688b11152369c45c48ed8a8e26c240fc4e1239d13ce1c88393088a13c696784e18c42207a248c7710871122622b89990912133c248850f0a86148c270850911e1138654384910912133c4cc850f0a86148c4e7812b0e12263c2704491950e1244094812b12ca122426789990a1e150c476892911ee13cc2788709072a0e4c28687ed0f2e329c1cb89471362424c651890a892347343d38827150e2664384837b09c214244db84910f56227492c8397128625fa4dbc397136112461ca83910d4212424a1cd8b137226dc4a14a878912089a270c395072613844ddc7ad02ed266624489991396115c113499992b6279c2918489099e115c930495b825621e63108dd88913256c4cc89e70e1621e44e5848913be26446c58dab12aa0c0c4b8487992b626444ad899913ce148426789bb10f249e24ccc95b0ea226444ef8a7d1332272a53ed3c309761e9c41388f29333256c4cc89bb82fa23524ccc45d12b6264429184cf0696264e48287f320e60dbc4d5914f02460cec4b848b786de22da244c391097612244c9495b92b626644dd817d11b20d3426785371a9a232422e8a91137f1fcc14949bb933226024dbc303072e257a4d3c9c113622a6c96949998e120e541c9850d06b21fb43f487970fe622143d28de30e36041c33389990256241483c8982933347340bb898f86de26524adc709072a0e4c4ad850d06b2244c4c74993872a0e4c25d87e9104a23ca4c7c3590a1a1c241ca83930fda221465f8989872e25fa4adc95b130305f445e495b8a46133c0be836f069a35344d588c9024604a48ea86c1117124ee36091d492472364286891d869a1c2448bc3950726244e3f693469223143428488c491fb17d464548fb8a461d442a1482b8d3a0dd409a854e8913122441593dc91ef05f446448f586fe158a479c395072204ac24548ed88ae0e4c47683950e121fa4284850101ae0e442a18523229a1ea43b8843f0c5223c61cb89c091db1e948a6468786be1a1c0a148e78b5a080a367c2d70d9d23966758db491c708ec49848df897e4ee246dd1b10d22345246bc28d0719233e1c983950fd1122626c8699091122ce1a3810f1be6057a453c5ff00a9226628987328fcf3a9449143e980c208141f487e690db144c67e88610dda003c436872f06c623747c6486d8a461c4498a847490c3144c291871121ae1cac1928f8d0d1a19f423a83e30b4e179c9d0485f842e0252400c03f241d1d963fd88190fe641ac1b885051bd21d923cfc75126351dce2fa8c808e5b168437485ce8d6707bc0cf401380262a1a349c01314f91a26009885e8cf3004c4df466b8026244231cc0131239165e0098b888b0f004c64f44e9802613a22b3c01310d9105e00984168acb004c2c3456380261a4a055c013015502e600980b88abf004c828455980264e121fbc01327450e6e0098d508707004c33c4323802619aa12ec01319c1090e009868883af004c66f41b380260fda0c7c0130d650636009931e8317004c871414f80264b32098c0132521037e00991d2818f004c8a540558026159a010c0130041007e36381b2803b015490d40198b2e075a009c131018e077c46780c703be037c1918311003a063c00f82430032004c0c5818d1bd6020c09880eb013a47b43ab91b10646031c0ef831104ba158c2ac8382803f031c0ef83230622090c2b1855906ba0d6c1af814f0c1e23f44c785f7003d0c8e00e83031165037e0bf8019018e062c121818d1bd603ac04e80df003a04c40c7892f06461d7c3ae8365159d0c8e00c80c703be004c0c58243031a37ac04181310ac6156437a83230eb627241c1c3970c210c8e09886eb003a158c2af837f0e5a1494319874a84bb063c0c5909c81bf031c0c58243031a37ac00e818f06fa0e6a00ec131018e077c18786f50612007437f825d0c720e0c3a8832302fd007e063818d0316365c7bc81e51f5d007612180c70262077c18786ff01be0c24009818f003200749bd8565003d18e60c6827722160e04063818d0316039448988e71bd50976637825d25351596647817e84bb04c406381df061e0c2412e8cfa803f256c09880c703be0c3c37f818d0032007c0c5813b02523c8479581e51e6d0cd60f68e40859b079c71d41318262090e063828904850976009818f00320074388838126f506461fa85d2830305240a68e2a8263031c0ef818d002600640c588d71b1e37ba063c131018e05fa098c2cd0262063c0c5892e818f05f40c5818f059a04c40638363048a4eac400818d002600640758207030214fc29b8721032241e422e9127049e12920c8c0c703021d3c0c582cd031a063c0988363048a26ec07582070b6a20040c893ab0bda00c44478369012e1dcc2b2879f121a26da0c0c0c710020b34098818b031e0d8c12280e103224eac2f68031111e1dcc42285630abe0c2c567837d0c7223ec7fd40c7859a04c419a80c703020b34098835b04b9031e2b1855906c2031c4d34335859a04c40c7818b213e09141b08181829e0cd40c04773859a04c410e82428acb264c4c4889913010cd64c788b3158a24ea166c8e5031a229c16688f7066a090c13f829911bd0cd616688f7114e0dbc0c6838b0fe6) (ReplayFast.packedGroup 6 0x18403389c9083203c2478c8ad072213c440f886d09fa23bc4ca836506de02f46d08ce5020e25641a393db1b961fcc3fd807120e620640bc85310196110407848ef8a06279c4de8991026223bc3d0897091df0dac8bd93db071225541a48cc1122913f643684fd132a14b441e87dd0a4a4fac4ae88ed8ce2186445848b5898e11ea436c4f1115a260c1b784fd0a0626c405e8ce511da251a40fc86d0262207c4e1486d903e04c44ed8131130e0d3438b836f135604a43d08968872322b42788131116a23bc1c88991103e261a1c8c8f113960dbc09889d7089614c4436883d12661f746978619072123c609888f1138623cc0918cf291e70dbc1a689aa91e3141427e43838706100c349439187220e4c21c48ef89e222b445a89e70262207c4ed48b59f061d3445a89cf0262276c1b78ec512b223b6225936327b522e60838da0916b1d344ca48ad915a0dec45a88ac91630e441c988b0916b04c446683910726188439d889b0ee222c62258438915b22f446c836f026223341c88393089623ac298843b116220f442480cb07021f743fe8439214a186487088ac9037206c298482d908214c2414c1310a0a14244da481f87260e5438485050fd220fc77a44f1825613c227ec395072614b427e883d06321fb2406c44b103d0836282820d0ffd1bee23c842289fb0e541c98cd5063e3b2a278c4f107220e542458827108213f2278c1311172261a21fc6fb0e021cba098c80d0262260c2788995087e25ec25c88f3105220b440787ad229e257420f83d513152036262880c90170e441c983d5101641cc3ee914f0872257430c86210ce22652406c13107220e4c278899511da23ac48f880d0a823a24437895d0c3222d2475c37910d9203609884f1132a33f44c8880d12fe05f445e88ed11d520360988981026213c44ca8511087e25ec22a8cfd11f626444c582c1098220341ea48ed826210fc224897a918310cc8c744f1826210fc4bd83910726112427847eb880201523b9cdc10b9d04c60988773087e1fac4cb88ed02fa1154460836f14fa0d2c1c4899b0fe61fd4290845d05822a4447789a8858341dc3cc8de305823daa477ccfd135923b609887eb087e131453e899a8fd704c436883910b7211243f588ef0a8223b4260813091df04c436885b908921fac2608391208e449c80a47eb8a7a14fc3f543d5872216e422483d490bb148455d47eb87224034893903482631dcc21f8131134a26e422a88ef13c6217467e89df02fa2344286834d0e120e541c987eb258921763b981311372115421f89a50a7e089c42e48ef826210fc49b89a490bb271c47788b882631dcc0be88f109a204c428788fb10ba2702098c4550261217622a851102fa23c421f89ad10ba12e44e782270ea6248c4f3485d86de23641a588b9139e089c3a989e710ba4af247bc753044d23c64a18735125205f421f84d11312148422e82270ea62a443f990a512ea23c42108d57192623da4c4c8b9087e24dc4cd49438a1e05f421f894311e224dc4604943887e1cd449484af02fa250c29085430ea625d649b89a892871cd43b9843f128626241a588f1131e1d4c1fc897512c9263e4e584b91351262646484b9118123c628688f092eb12e449b89ce92cb26b48cf89029287265c25c89b0926f112440f49298ee6110422a881f138124663428616903f0e441c9881e922f0ed41db8553001a0e92489c50b1a5923c61a68393072a1c2c48948ef897213044e348118b5a46d23b9c43f0ee623c425784d1098a0e4445c899b138e11340ea85b912ca0f54405881120e641ac3fe918f239a4bf439b92ff11ae032c09186190d2a24a491588ee91e310240be8130919717b4454c66713911dce0be8409026222a43b984af117214fc285836f1a5a13144228946917323cc89e93c291531dcc454834b081204c42628d4d139522a628585f511e11dce46c843f118211341b7839107261dcc142828d051622c445488ad0702084421d80cb21c20b5430c88b9116b10e4879914e8ee710fc460844d081204c41b788b50ee6235245ac523087e230425783910a261d3c48b83d50b7223447038f73099a22d445c88cb1191245e1b7880b102241cc3fe854711923a2483088b889c30e441c9844509c2496a485c445087123ae1c988fc91bb0a2c6848ca2918b0d2c8ce8ca690db035c21d413186de242c462886d11aa237442288b5068e13cc46c8cfd026233bc45c48dd8e9e13cc46c486d887e245c43688dd0ea623ac38589ad13c611342dc85410722366c8938dbc91bb0dbc285884511d61c2c696895890db21843a7843f10d92186199832b0ac504c63a78523087e0dfc47a81310e920cac46e8860922f245c475870b13cd245e291834b1a9a272c22e899291db408c893900091d7142c1a58916918b242c4de88c506960dbc475838b0fe641cc835836f02ee048c47693c3229e14848ea89a70d82257a475c285124a0a3414588eb120e0d8c48889c11b4e4ac44af49118702158a485c911087e23c42fa8709069a265c3f5c36f072a0e441c984490fd61fa43fd881d071618fc21c48f1872a0e4c9624489888a40e221fc8f1087e1224267845719fa2652478c489099e23c422b8cfc88770e441c9843b02f123c61b7843f091205f446c834b121605e48a6914f019624dc4ba83890fea1e6434489191946)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24d24b2c0d726d9257e094877e92bb347c23649598bce4bba358c139026e0082353c51f0d621a9c2b24955852e0bfa304c6090c0601524a3c9470041254636186bb2305250e1648704857b016c15e44ef812a13bc20286b88dc72ebc6169303185d1a9e35386e31285253619c84fe928b4cac4a24947a30a462a4a1c8f1139124fe231866488cb006c2328eae926f4f6c5e94933874e12b2496c3a7095124a63ae8c7891130914124857711110cd619a8f6e90d7055c1cd8d470426223a1f7d30b07de27220e9c1d310d5249633392a092470d8c0d0491f86021572341c1c505fd06ce34181b2923b06cc3a24915838a081a487c29d0041240e1b2874d18f21cc419186771205241e3a686830aca4c84481c25d0d561d12352c6a504b923ce283850314b923c6303860100a923be3128c7e8cc30df497342f585ea198488b45578aae3e62476c769106523ae282852f21a2211a46cc5f50bee2c8a41ad2b1160120c61b8836b17fd1a8e38991208aa3196c3518835106104c609885508ed704c43b5400b8262002a419c131106520c60988830909704c4425476982621da246ad14d1709234626a88fa919f41dc38482a922c51d8e1a6836d070a1fd438485f704160aa43b148cd812e103a464c3532815230634d8bfc8edb12fc282876c917b16ec32b47758b761dd497b48b5906e421c9f342538f4a1e9c3b087e304a522c61b18562915b189406b914d21e631fa452d337229d220610892af05aa18643ffc0cb18fd18a6314910e8edb1db43ff4765850a1d94649486d8896500a18bc285062d033602780cd01eb1e6483b80f490530de422580d726e5207e1b7827f274e453207ac13106b214346f18165197e03d40159274903b1d94707481b8a4a0c941958749265619aa0e7c52508ba145c387872b21ae1a34192832b0cd64ca43a44131839e0574098817e9017145c063872a8f5b0a7c96146b98d621a9c02a4595853e0972279c5170e5e1cac19386050bfe075c2c38f9104b90e4e1bf86b90e950e462318d34870722048b242658c4a0de413241cf872604c41c189d30722073c27944e18ebe1d1a0e7c393026213844ed8525119a055c28c871108ba13fc1c884af039e1b042778123130e0dbc4d5834d068e275c21d894c839f0e4c098838313a625a41c884c1133e23344c387ad0b2a0e5c33381cf13ae10ec0988393130e25a40948375129a0d1c4d547ad82620e4c1c188cd023e0c2a0e7c829039d13ce25d89c289c30e4c098838313a60e4427084c1103d13861c9813109e626d21cac36121410e0e1c9813109c2275c1ca8709070626d44e887fd0f5a453c4b48303130e1bc44a6438390160e4c09888cd072212bc6d08987064a0ca41ae894d1036035c496881d13b60e0c4e184b9103f0e5c4cf481d86de4f6c94b87f2903704c41c988cd101636841ae894d130e0dbc0bc907312f9202e0988393130e0dbc1c98131101626d4466811f129a0e4425793db1b161fcc4e1907320d645344968383259e276a1c1c45d0a32055c38886ad19e6149469784a300d613fc315862d0705202e098839309c2275c2fa880a901b08541098eae90170e4c09884e113ae1424466811f129a1fa6685933a89c304c41c988cd06ca20ec4c389db06e21fa427089b48fd304c41c98987119a0d9441d89db06e21a14211890f27ce106620c87f287270e4c1c884af097e12d446888c908ba1fa446c8cf3117a203440588d4901b145c3428e070c2d1fa61c9880d117915e639e8416881b15e42bb89c887271fa41c8881b081a0e4c4f384af096a272c4c8845d1d8a14944aa834713250e4e1b2883b228217b425e89ad072e0e4c4e0440d90361fa41c8881f10390e4e1c98503089e1034546481f897a0d948a0868510da1d9c1cb881e90db339439a881f08460e5c481897b127e0d3c4b2481f89e620344bf481d901a264240dc3910fd2206c40e880d1315207625f8390903712bc25f84b513be278c4e3843b12a2262c1a3852506de26ac091812923aa1b044b6480b8a0a24723f4c7e910160e42407c66f039d202e2828709072a0e4c3f687f305261c2428288cf103a1e944ca84b5229e260c4ae852511d91fa62828709072a0e4c3f48ec90a5d1fa62828709072a0e4c1bd87e9112e1e94460873a8b2b146422e88b489e344bc9674419a0d6473a1c8c39108321884225880a88330e4445684f10262270c09889870832275c27ec43d052510660988987087625341eac34721550e4645684f102620e4440f841913ae270c4ed813113a604c44c3836f0a4a10ec4a6834707121fe43fb880f0f220f541b783890fee1dbc098845d09fa199c36e86e10d2a16e44cf84c7114913f66c3851f20ba27221eac5250262041c0a88123025225a436091d5098e0f544cf443b823e16546c3441989e20e4440f886d0832277c4f188ad0a4a262c1b2843b12da1b04338861909fa048c8ea84c7134a1144405c81b116113f683187a90ee222c221dc12927d61dfc28181071b4226e220cc8ad10da13f4281839109e2207c477841912fe0dbc225853111be23ac21d883d051624940659073120e1a248a7895e883321b422e88ad09fa14041c884f1103e23bc1b2870f02ae249c478852509fe10042b384190896202c1cb897a8833100c1b28da10316041c05e845d0efe048c25384ad08e6) (ReplayFast.packedGroup 6 0x16e45588c11126f07149a0490f86fa055c1088689111e1fb606080d901b6243a15ed203022a0af41308a8d107a1ad428184c91d8a112c4758739185e14943f68d2e91d70d8410880bb018224bc85684f7249618342f092ae8e7323ac4648aea857b480c08a85270ebe3a24546883f20ee098415e467186de4f6c49b867115f11b8e37185f112e20d2459e46e398da211c59d46a386fa055c1b082110176373c35184f715710af61be8157185e1b8c4238b1704221ce415e892e82370df428c907320d64a5c36d8329042e07440c5811b02e1260e1498a4092cf0d2c4b38904834f0e0429293050c5619ac3a386b70c5a1c3c108836312ba23c40d391da92bb0d8c1c082111ab22574275803127b217b405b90690e6611b40d6867f04b925761c08211130649bc83480b7035a25725aec37d04223a244e1875f0c5a0d8c34480db0cf224d4351829d035d2c265ab8b08917b0a2445e431982520dd418c4b5b80ea38da5aac4bd17d92d16403883295b74f94988883c8fdb186418fc7dd20e60ff421c83a7094612a422c81230fda0c7c0bb4a7da3ae4ea212dc5bf0945096653e825b1dae09647684ac581e201bc0a74a898bea17e458341af829e23c41258249042a46140d7805483bb07742514a7d9fba3ef412b8ee6936f31744b88c5a933f0d241a68b28931f01044db48db86be236a00fc583003d259e283896687df192c4cf42cb86a2263a15ec2cb057900ee01d83ee83671d340d946b38ade1aca4c8c349233d1e2e3a9878a8f5b0d1c4c846a98d521eb250ec21105a927660fc89d88e530d2c39448bf866622fa3c5c4d10f15264e05d8d8692e314146fb491b92e24532435c4bf06de4cba338c3490be117ee1a6834b14c517c625f8cd48b270d2c88745518a0e0d2c66a4319821e487a13dc0c7139104de1af818d0e5d0456225847d022a04dc13d8319132619c41b7852f107a20fc424907320ee1ff48a793db10d64ec49bc8593143a1b447628b4d12362d1499d8d850be217ec2a84a1d822a04dc13d8319132619c4435836f0a5e21243fe93db143a4c745a64a1d8a5e21243fe836f1ace4c745c88a7d15cd22a62fa933a90d7264c29788490ffa0a4c5ca4671932614bc42487fd10f60a4c511431984f604dc08a92030632140c5c0843b07aa2d1218cc36f0a5e21243fe93db087632cc5a7427b826e04545b08b6b04c3140c5ab4137862e045456285031b52306a08dc1370155045608d836f022a0c644c9852f107a212483987fd0d364f6c130829316ba0c0c5a642618526149c3d08b5c822b098418c811504f62df208ac2610632046c1b784bf13ce14c41a28349068e0d2c41e8ae1168a287483980bb0d36361c08a8b5486330c5c08d426182360dbc281852f107a41cc0bb812319e60984281852f107a41cc08d869b06de21243fe83190ce20dbc9ed90a515b20e34146830114ed19c69f38ada8633098408d836f0a0614bc42487fd27b620f4839869b10821dbc292886b0ce21b0430c836f0a0614bc42487fd27b620f4839817702461f741fe8439074e12a425684af08b21fb418c914513ce0a345a58301152921ae292871116b62cfc46f84bf13ce0a341a58a89142e068c0ab80bb115224bc6c3833706621d2c43593ff00f2502213dc74d04f60c9441d426182360a14281826095bb084c10a84068237046c9bf8add16c214bc41e9073229e2d447448b690a4e1d7c464830316812dfe8a78bd895bb046c9bf8ac495772aec63a4acf812e339208dcacf16c2140c297883f102a046c56e8b018bf24a7208dc5030a5e20f43ee852520e6453c5a886710c320ff421c83a712ea2d9c25f86c110821e44293817f0176361c083811b02a122a634a86bd0d6e1b7447888a8959f2c044ba8acf182e377c8a6411b82464c8a08ac15706fe1b0429286710e220a5c8f6811b022a4ffc8c285ab02722552580cacf17b204a48a680d70c4a32f43d484db25952b3e2818ac58e1a14ba55dc1a3061d2a6e58b8a51194a306a543cee91f82095c7f04a7d8692279a416c7911059279e25f93e293c70a2c46f4875869221d24efc5f5167927761cd8d86836f06dc01f803b1b0d0a8e15189ca898f131c8ea49db8b46128a4ebc1e50001238688388e1048d103620685ce8d9f166c36749d38c9240ea318d185048917662f0863083cb3eec0f242a18afe0b3a0f2cfa903ca3f62062c211018a08442ec81c704ba0a8405949d18a4a1cf425649cf897e3162392c7250c023aba4e5c7111985271e2bb92089387149433849c187f615ec8b349bd867e09124dcc213012926de37684790e6526d602e8061248107760ee84a49363092c27b860c826f04dc4ee48e591ca3dd47d581e51fc526b67d98ff103ca3e024d5d293094526a62a98eba934f13e415149a5a326267c8178643206d267e31f86492061266e0ac90ce9333380412449978bc618324cacf131cb2051c7a344f78496160c12242a389ee0a8c1a149938a0a140c5bf499186a60d44527498f8522043c159498b897e30b24c4c70d071d261e01b83fa9307149430086071a3e159c8944981827204dc05945ad8b5a16841fd484f8ace213a4bfc45d094601ac8ea497d8a360fda4bdc25d0c7125d6292874d1ee525c683989be92db00dc3764969a06a18ec81d494782b24122059c9470166008249ac7110422)) (q (ReplayFast.packedGroup 6 0x1aa609581528a53102c70e427d84120b52130c05b2406098461184b50a06113c29488410f2220fc3e2883d20e609f46ff93eb266a0c741898be30196502c3518c2f162e147c1b285f90d520c840838171012e08dc1448735860a2ac2354d20304c2016c61185031bfe0c4ca058c2f06ca1c3c13e84b527d62f8c2278529107a41cc99a80cb0d4621043b7884310ce055c293875d131604dc10c8c80864312d49244235a4ca2f6a119c34f0512065411a8233012e0c843f64235851208d2277c081117a27f2169c66705a50bce03d80f085470dec6ff427d96d6308c0d3c3791bfd04564b989c321b22c22049c37106d62fda02dc1a72406045402d8d2f0c56024c35685250e22055c28c84c91729024e3568d2f0a4a11742648cf30486128c4bf85bf073a0b8c2cb405b80b6045490181a7125a024c13e82a316560d2447542a38126480c49681a700b60a8c76287348547024c901892d022a016c0d3827d06de0e243f990731322337a13ec2a306ca1c3c1be815708ba1324342894b22821aa408b856b0b02184429585e1160a09f40e882f30d2602ac27742a386de0a8c62e89af16550a8e18182a313964a52475c36f19de2fda151cbc1023626fa02dc1152406069c02d89731a5e18ac637405b822a480c496809300b6243c15183470126069c90188eb12523b145e14929825221e2475cec517310a8e1b783890fe641cc83592cf0545016e10880bb06c2092c2f6805b06de32c45fa88eb068e32dc5e0828d213e2b0a475cbf52562317239ac349068e2bba0d3c92d2406024c08a85270e6a23ac49981a7139e0d241a3843b15dd0a8e34d8bf6834f0d9428f870f02ae084405d8c6d0496361c30089290a4a0e040d3895d0546159c4cd89a7080e44a400a813b13a2131c2df49298176361c461892892672fcc4998959068e084405d8cb7177e0a3484f8ac092b32c9c1a4893291d7024c4968735022a149c47589b7191e267c67d8b5d12673bf45f948eb86e223ac1a6897119de2fca475cc5903aa2fd239ac92d2406024c08a88eb121e1cd44ac834916ae14944e186c10c3224ca5aec44b13c524ce1a4844b06de0a2c85291470fe6261426d87dd024610e422e893296af316c4e7c36f19cd25665938b2b06de27742258aef068e279a39ac527022a480c475890f06ca1c3c496815701261cd43ae8c7925c215fc3088219190226445938aef097e112c8a148eb925a480c04988eb133e112c0498959125923ae08a805b82ae2f4c02d909311d5272e08d87f292b337c44e7492d822a024c4ac920313962f645bf87a720e61f8c41e8ec5174a24ac34a892d071e306c4b9937e93971ad44e58973183624b622592cf0c422d5c44d8dd909b61dc40918439099224b24e5cb8119e125660498b5d182e25646758fd092b3024c60b8b5d161a338460c84bf24060454293844b0a6220f4421811b10ce306c4e1862b0a3e305c0ab845d1612272c2f6840712b222f410b82d5154d2d7690180bb06c2024c60b84bf16ba2f64094837527d6140489f877c96bb024c08a8527121e2d74351937f2416306a685d37f27d62f6266ad1751aad259e1a5850706de259c66a4d09994e2e92683c3490696282267dcb2716522bfc1b5897099e330644368b0c99d720f442490730ffa2dfc8528cde99cf112c4f349b798360dbc4db4ce19e1243440d84cdfa29e2bfa4e7c52f0a6214144e741cf8b02073a66dca27156a2eb266ccbe111922e5a666d1eb15f52df64ac8b7d080d332e2f1861081171e640454cc3810203c2660c3710be132f63298c9f8c32270a4eec51f06ca055c1c085250e221b044e191ed0c56085c135846512aa04e405589dc991f1d7c9a4862b18de05fa231c463258532061be917c98df0d8405d90ad0c1a31b61b08211017613da5e9c211125d2e56679897f08ca04ea5c0c30311d51fb69598d868d8f0df40ab8361042202ec49790ad0d461fb43634b7d843209d2584d2e113921d7433e868d04ba270a582c11d022e19c606c80db0041024e54680932406140c08a883d107e212483990770ffa453c5828b81115242943388b0712e62c22338c44f107e20541b080bb215a17b43384b05a406024c41e9073229e113c42487fd10821dbc41f9077102a140c5c088a9214a2df45828b07097e237c5c8c671171317b4324923913912e06049883d20e6453c5c08afb089e17e441f88150ce12e069018b7d907e205408a80bb06c242b42f68b3b889e19c6281929c8127024c54642bd921e23aa049c09306de480c08a883d109241cc3fe817927b6032c35182bd060a0c0c9f388d714f10af608a920301260dbc41e907302f2032c351906302460df40ab8527057a1c3c1b28671052e437c1a181370eba1b044e1826b12a919c608a9203107a024c08d836f20e605e406586a320c6048c42487fd27b6140c33886c127ce0df446b8a790dc707148c382d4857b0dbc41e907302f2032c351883f20ee140c293875f1d12046c3714093951a480c15e809306ca140c225883f102a45042f6929c8127024c54641378a3e4b842b581368127112c08a883d023621043b7884310ce1f741b2851f0e1e0df40ab845d0876243c1fe898b0a4a1b044e189cb0c3218ac4ac84070872024c1d3834312ae4c8a4c5c5270eba30b44c58b1725c231e42fc86670afe1b8445e81b70b6a) (q (ReplayFast.packedGroup 6 0x9da2a8c00d01b90a864cc83370541140e33787288a03048c360885c889f1d4498442f58d5a1e7a15ec12310b90836095805b85ea329a01dc09305460af4901803b041a016c22784b520da04ac280850319ca02ec22189588a0712d42218c168a032f646a68dc70692041c4c98afe889f2fbc609836b19de0d2467280bb164510fe26c8776857b0a8c01d820d00b60af41ae843f096a342c1b7844f27d633bc6e38501133e041c850444f8cf62fd221fcc4f17de304c16dc36f069a33ba15ec2bd273e00ec1068873107a41cc25a93c31a150af69cf803b041a016c6278bef19aa304a151c2a30076024c106805b027e480c1b2851f05b61d3415e84b5025610fc7ac42db841a00ec02d82bd096a04ac16d8b99177e110e24984d927d50b6e6c58bd905b6305a15ecbef17763b5460942a38076016c10682a3096a0af46c58d0a857b2e647698bc08547313c5f78bbb06a604a44c28c128287141499d403b8076480c08f803b0606083402d8143096a0a8c67882ad27850a8e464803a8287313c609886b189900ee0499203057a0d9401d8685028500ee02d820d0126480c15e8443096a0a8c01d933e8547016c106809324060af422184b505460ab6839883d267d0a8e9e193930a8d00ee02d820d0126480c15e8443107a41cc9e18ba5025621043b78791096a0a8c1908153020e01c46c380bb01da00ec586844b00020ab40ca86e1154e16d448a444386ca304c5dd836f068e20ec6738c4c857b083402d86990aa2016c106869910e620f4839844f10e620fc83b883d20e6480c10693c308860af42814699989e304c5dd85f18a0a0dbc8ba93da8aa314149bf8d8b1781153e22588de8a0706c4586444fa7863062221d3c3034e2d82151d3c3182d024e151820d00b6314425a8c1b0886024c2a88a6511d6362c1a48bc31ace2caa221c2a3041a016c6288c1b0886362c4b38bc3023e2992221cc1b096a31748728ef485470a8c106805b12b6304c5f7837112ce33bc65b863714ba0d141a48347051a2de45918bbb157a02ec49942a392b60834151850300b6304c221820d00b6113c08f8bba889f0d94106805b252a0d1c3fa86290f8a1f5c5bc890f16460c148a08abd0bda08ca221c05b041a304c1b882a30a06149c626875d097e31e4333863716f2243c59189e306924f9c88787f70c823c7a151c54f0886083418182a30a0e291c6c58a2a8887140c106805b0a4e1d7442284430a0e291c5308d631455110e439844f21a6110a2a7c20d00b6304c4798cb28a07083402d85030a0a256c62745038546083402d8c4f06f6304c1a68765103a4aec6778b79051a2c8c5f78da71579124e1ba869d0a9d113e22784b510e6124c42486990ffa4a545df444f977631341a38cc088873424523439b868e0e1217ac10f0f3509861cd8170841b1fb402d8261041a480c17a84430a0637842818a8d107e41dc454898b214a2cc2221d20305ea0834130805b1246140c6f080bb06c2140c546883d107e41cc83b870d088631bc856862b0bda4cec460871106fe1abc35180db1061110e4548b8685eb480c17a820d0a06016c6f085f1089e140c597834908860a2ca0245f1951a20f483985f1089f2a3422788df097e21043b7883f102a2e422f8c69b11aa243c5fd42f5841a016c17a85031bc20d24281892d06de17c2496cd8318c50bd617a820d00b64f4428189a7166221ac59742f585ea08342818de0906344a4271821106c202ec5e980d902e200fc4cd802085eb480c106826100b6140c3f6836102ae1c44293875f106224b41088c6f126a18ac6b782f50e8920c6649883118c524b65c3836f12e22e12418c4bf12c91ce646b8a84841b20c439c9203125a08344d7826120da140c02d91df0a5a20f483989cb0bf220fc40a89be9397333c57d49af8e7220c4901811f852e047c672830111b520c639c820d2406016c41884b50a0614b441f8815139626bc1898dfe939717e44dfcacf195526bea058b1490632c3c6c18c208e73480c4968739089620c24c5c365107520c628184b50a5a0d944208791107e20541fe8321020e20c239cc92d041a140c25a852d107e2054225873916022c524aec3bf256924b602d820d161e17e4546883f102a2cea11ac1ed1f3d0836464820d00b624b411a8503096a14b4420879101764fac25a8cd91b0e04ac84542358a06110c11a492d8a0624b425a852d107e1e649f5895c92471d34491495d972e4c9451a420d841a23266b39202841b083415e820d00b624b428184b50a5a20fc41e907318f641dc3cc868913150836130805b12ba26bc1b0820d0a0626fc41d88c8937f069c5a048c98a06069c4648b68841b02ec28184b50a5a21043c8820d1b0e26de0838320841b069c5a0820d16cd26be5b1870d8e1a2a324aec05b12b9262e66d9325251e293a4aec503125a12d429688410f22069c1908b41021e2862496ca8d0a0620fc3cc8a49194e2e9a466c217190120c628c88cd02e10986901892d04c2140c02d895d131637845998349106233bc5ff495da40624b4130850300b6262c4ae8de10a062ccc1a4836f0be20c0c632495d80b6098449685031bc22f2c1b7895c9317140c6f0898a934f4394296498b81760dbc4ae8ce5179525763f693da929723e4599493383464432496c2610a0632ca3f6c7fb10322a32106c20d16d1) (ReplayFast.packedGroup 6 0x12ec09585f9069e09f418e84dd0f1e1e94412886502a24cd40838d87012e08dc3e487f10ca6104c21b84d9091513762fc834f0f8a1f5c11982371556025c0e28d87020e05443c988670ca62c148ae427d82560d3c2a3877d0f4a041c3e287d71b0e08cc04b80e1155609f411b43d591aa30520afc36b06920e140af87f4856f0adc27985ff0c0a19f412e85868723114c6614323843243120afc10f0522057a051c0a302fd0ade66884f310161a343168586855310b41d184030041088e11185ff0c0a25ec2b3867f0721088e28d93bb19a225f4347862d0c71057e3eb879902c6057c15782b309ba08c411182a88437146c2bc85eb03ad06360e286e30af209da0c4c3810e9a1cc40c48323064e063412e85eb00a906363a68677226506262ad862d123902d62ff860503ad028e05180b5167224a458192cf0c42227c88787fd068e0e34579830111d502d605180b5164a0dbc05e8189120e41cc3f993db19ca2bca0c4c0a306ca02d4592870f1b42041c0c48b2d06de055c1bf89c30d82086c572818d15e60d1c4c28123095a2564496421b850a035c654418986de151c83987f319062cd4481906d15ca2bcc142839a814702d410d865706de4f9c3f990730692248c1b2836f27ce1fd43eb87c50fe641cc6d08107069205e40bb8127024a028c3ae830303120c140cb899115a5065e119819507a9028e083828b02ba4b8463c85ed0cce028c16481898692467c5e740a38fae0d244c982b725ba06240cb808500161e0c0514657843602d44c88c5684370d944658da1020e086c1b7828b0692195c481874d20da31e448a866713260a444a98b588caf232c1a4828b043623241b783850fe641cc4b28999031b0e042928657031a1d2a4ccc21b061525961a4914f0c3523261b788c89197086c1b7828b069202d45f88687a2f60e1210dc36510760d943438da10e1e232c10d89750d82270c1bf896492eb270c14f892704b925960ab8343095a085c09c818a925b0a3c14f899304ba199c30289e0895b0d0c13582fe8437232c29283650d0e0dfc28f81570e1e086c2568342922b254c5a444ad85c612b210dc15704364222256c9c30d82149422e932b07c212b2465c687122a047c1b290a50fe641cc1b7851f119615e42f5892703ad24561b78349214a1fcc839854712591a1e1a4815d016a0dbc4a98b7b0d0e42943f98d4d20e6312c36089dd119705e40bb80cb02461b8c188418d8c5a18ac4be818d0c0a0e444bd465786ca147c35b86bd0af225ec2f5860512f918462dc84490cad0f5646582b6816b05fc3088915167202d44948b02816b184448a8b39016a0c0c1ea8af28c232594308828b0bf20d2496b925319de300a308c97512ca18424c9d09b073525d605a830312ca0dbc9f387f50fae1f1405a828b0bf20c144ba823325ae2f3a4bad2d715a525960bf8915931602d2464cced08db151c23646878e9a1a1c4ba91a725b228b46c58a668c23237446440b58c2202d41b78915166a2c0c4838af319de1e9c18a8d7d0fc63fd421d8b2c922b0d2446e891512ca0dbc6778a3c92cb0d246a6836f27ce1fcc839843b08d924561b78cef1735186e1c18b588c23259405a861116722bcc8e78301113e23ac66446118812259430d875d06de23749f387f320e605e430888c9919229c2308c0cb06fa4b8463c857f0b16184230dc36f0c360d2448a93e692cb02d41b7840912ca264c4e1861913322cd4579844513ba0c0450688eb150621ec2dd8d209333270c30c85f905164f9c3fc88670ca5264e4c98af3165a353408f8d7c93270dbc2fc93e70fe61fe483988670a8e2f1462f8445117a0c04563496586de186c1a485f905164f9c6a687f910ce24b44e186190ca524b61c18b829247453c8cf8c02816b02d48814907a29e2c0a236d14f17f102d61b78913120e0df41a3840906de1c3c491875d07121fd43eb817f02ae147c1b292e118f219f42b586670afe031c687852b0bc20a3c14e82b3020e05c405a846c8dc70df43714923920e248c4e186190d820dbc1a383890ff2219c4ac892d26ca194a4acc36f07121fcc839837d11d607144c281790246032c499d23305fd24b61b7834707121fe443389070ca617b45844653888a194a0dbc3650a3e4b940db492386de0d1c1c487f910ce1fd43eb87c50fe641cc6c58a67165a11142fc828b02f2194c11980cb0c324c5c5634907868e0dbc4838389122b1fcc8358383239e2e3a483c36f11e62b942fc844505164f9c6c587f91706219c65e48f3868e0e0a477c32f05370cdc14d8ab891d70a341458a8291ab22b45b248c9a6ca283414592d689d7188c1428ffa87ef23bc877928e83671d340d9424786c6084412390ad07021c446ac81ad08da18b43158d1f09d60fda460c0d711dd06ce1c0890709c64c143a3862b036518764568b8a8c3722b457241318c3a186c09848a9851a0a1454946518b7619420c3c18703120be2435c621214d12261fe86210911212622685b90c9d207631183fd088a20722b1c35f0ac520c609f8f3c903b035c81c47ed8a1e11ea331c66305251cfe1ac873e8eef075c43e467b8cf60ed23b2c50b0bf2027c6518fa70825118e19784628e1b075c3a546af852e0b3a34dc50b27591946328840b18ed0cce33c800d04220ccc33c936125011a661888c81061d19ee27d85a923ae)))) (q (q (ReplayFast.packedGroup 6 0x3fa42428ffe85371c441c08d5906b602fc14d93d912690a6e1ad8211017e02bc2db824b09ee0a6c0104633897a0e5c61d42f388a60bca316c397273502be10b80d9080602bc04a429b81b60a6a311c9ad2166234c4d6461d80f2071c037461ba05a3d3c241900c8bd70f1480745e989ca4aa211acfe9046a39b213cc21904f1172e7a38487200117162e285cb00a916de108835b26bd15467779015086240b209ac1352749147e6b3817e89e70d746d044df88a2303a0eecd3703b910ee31186c4855b0ab48a642a3817e03c20bcc4df04aa0a8c5a0836f02f22d1c9e18dff20e614143f98b4d214a10ea0bcc25509be2d041518179169e13cc5a685078a0a32ca279c255132210ee9138ad882f309541518967142a0dbc4c58b4d0a0a0d3495d896b19de2b640bc8b3f019610ea26fc2551682259c50a836f169625c45a68365097e0a8c2938da1020e371c3bf8b47024604a459f844b11be0a2c56c83f908461d7429286c108ba11cc25344dd8b72408a221c5b71065098e09584bf0885095601d8dad240506ee0dd82628117141c0454253820e345a0b9c12904a605cc12b825525d113661b7912c895b08747fb92ed26ad124e29284c91a5e1ab4316897f00250ac628688c482f70de40bd422585220d3c3fa82250fae0ac2058c5191c162c140588692891714ac13a422385221c2c8a782230f49089638487f30fea0be483b822488db0d441058837032a17dc88d44638cb2154c863443f86a61c2499640cd86de44743f987f520e605e40668176887703044c08cf2882f05dc0bc80cf009e03d220ad11f07421faa206c8cf0fe90f5619391dc86bf018c88c80528637396c9c883c71c990ad602083a4855f0d840bf40a3801e154203fc07f00f6008201fc0a3007e02fc211817f055311e46c341819e0e060477c814b1c410a9e8b78c0a84f70cc410a866a8393169c02a419391522d941418aaa807f05fc01f8d67014504de1418650823f0034090403f84f600fc5d4817f0146243c5ee811f036604da08fc0a3121e2f741488129042224bc0c980bb1b0e041c612811f070222843c687d502a20ad436a88a4807f05fc13d82a7014606cc05d8d87042224bc01f8c6d036a243c1b190ad03920aa44948bce8553028c05d8211125e064c6c38107068e0a4415787d723ed07260d9836f04222e6c601834705320e246c581c90fe62fe447892970d4e118a153c0a304f6243c185427b84f60f5213ec4ff0e4a17a213dc27b177a22b45a4427b82fe09f413d80a30176361c083834719f24f6c3fa87d70c36231c3338c790e9a0e0c5c792b116b109f60bf80a304f602ec6c38107068e33e49ed87f30fea1fdc3ef87d70f22186c1538129118e24ac30e86d502a109ee13d827d182a08dc5b2427d8c4218dc8878347169109ee13d80a306c620ec5c788ad18ad09ee1ea827b0c3a314a13dc27b06de0a9c4568a1f12262d2213dc0a30176361c0838c8304f6147c0ab836f04fa149474489c30d82117499586330b5227442518123095e1df2153cbbd11e62dea13ecbcf11e62e3a13dcb83115a312a11bc37b103908ce6d48c28815704b40554223869e1f5c9798760843f453c3ec88c6831b02e4154405b821e016c0a8411d8ad647ca055c10f0976350c34e805b80b610fc3c640a381462c4405580a3185204740c64137925230a208fcc2903aa309208ec11d015605fc14b835f02ae047c1be90df06061d7463c81370592368208fc0a3023d065e0958dd8823b028c0558c29023a06364948bdc823b02ac08e817e823f254c5b2411d81462ea4614811d06ca0d3c96788970f8a1f5c1828aab0466065c2fc81071b42305208ec3650a3e028c5d48c290eba4b842f68953259e18848388b65112e376406587c50fae048c1198aab038a1b8c20b82768157028c588811d0156028c5ee83750252254c5b2811f182a06241118c2508da30743d384bb0d3a209c24783a9043d047e05185f9023e1d94525411f81462f748368c25023e10ec60e411f825212ec66784930f4a137c26c8ce5102a025c20a411d8156047c0bf40ab81462c4405580a3023a2ea45ee817f05220d3c1b28da1020e254c5b2914f114a50040c487a5184a1f5c36a82b2823b028c5d48675014602ac525815706ca06dc6d0895316ca0624612811d046e06340838123027205443c6907302ea032c058818a846f130410fc3971815063636089c306fe1c3c4ba84ac823b062461283651b42041c05e834f0a36307409584bb02a21e343c790730f8a1f5c99a819701962aac0c681c51f4603c413b820708a618b420640ab81462c4405580a30eca3052055c0a31496028c0558717023a087c612887112e64b649708c790e8a15ac8db421f8da20c2a08ec0a307a902ae0518ba901460f5452580a30e2e06dc0558c2510e24b648d340ab982a17e410f8c1d1386186422280ab1092193c45e8c0b0b6a24dc55540ab82ae147c292870f138618ac2328619182a17e41b2886310ca1f743e287d70ffe08cc555818d05aa04e410b80ab004204746c3421f982a04ac25d823705122aac10f831b04f6054413e878e84f707140838d8701c203ac16a8277040e0864316924d04f509f640a87d7088a17e41a782af0456104210fc445025617e41a785470efa1e9408388151b0e362404b80010826087c1538ece846f) (q (ReplayFast.packedGroup 6 0xee098816902f200ec1cb821b068e1bc43fd910f1032022c22380e2843700ec1cb8b5f089606c625e84f0834f112c93d41698262022c0bc803b16d61bc43fd8819072e112c64b8b76826336a418b808b0c4a1fc422584da822b1ac4253408b84aa022c08a8131034e1c944b38a308263022c08a8169007603148d581a706de3bf4755844b13ce04c40d88e7110da1dfc1828ae88363022c01d8013179104c632a8bd0822b05a40d3811500760624413808b03620a2c22581308363259c50041319d1e06c208ac1690076209c0c481a70116149c1b7813115ea0a2c8528cb708961fcc3fc8b9d20e6219c2a38115178d04c60d3854f034e0dbc01d83651b42041c0b4882701160a2c3bf8825097e1df4578812302522ba40e286c1160a249c09841b191be28ba0d3c08b02d2149c0d38bad0a0a00ec436838f15d620f441f907320ee453c5cb80c5144e3dac85c8c750cce0c9c11f83a102ce0e5c2cb830509ad069e0b48527034e05fa0bac12701aa05d20d3c08b0076112c0c48bab27ca20f4839914f172e21043b787911086219c25f882715d602f46c381b7020e069c5d389c30c3206c41448a99038a05545c48071261e193a0d8c44b0a4e04520d3c03b017a361c083844b064105a60b4808b062e05e20b4c08b02f205a401d8255034e2eb4282878c834f38344384169811605e412a889f1755044684484c908020f8491b408b8116480a066c7230199022e08885f1011503161c0851d017a0d841ca80c117a608448568b05249609cc06292d0811700ec08883470116262c0098169120a112c3fd88190c6614c20b4cd8b0221045e0b483428223022c01d811100271ab429281570e22117484484c909461004201897f0026062c2d493991b4104460888117034e21b458741a78a0a21cc41e883f108241cc83b8791036200ec0458675060a29ec3548075072e2c2a08bc11106a600ec05e8361022e20a42258b63216e327208bc505007621cc42087910a3a26dc1ca41118116262c01d82a5184212d4156844b16d214c441e884120e61e449ca9335060a032c55786a3162a1aa40ca8075092e114c607408b822200ec0458347034e045c40e821b104e0b54145838d0fea1fec3cc8819264a29a477e89850a4a112c51f81230a621b0425791d484370dbc9ed87f30fea41cc3cc93250f89022e0d38117011629320d3c111007611cc1a38365124e055c38889850246069c257862d0a4a422410d91d4834f11cc1a389050ff62064088803b06de4dc41b28da1020e372c2988071034d11ce08b811100760d944938da1020e112c2398b1312a62d9c057818b09c20c8460f44e18a4a11744bd86b70cfa25fc45784af28022f7a190c4b5105a0c82239c6fb00750b564b38a0e843710042b341178a4e05fc16a8116834f00ec22080bd15c5045e088803b06ca368408b8107124e030c28d84bf054a5004270821b015e2c1401081a70c7225ec2bc867d1d8e0c2a0d3c03b17b6112c0d38531024632d210dc117020e0d9449380c302ae1c44297852508ba422420084030ace00844bf8473139231e4211821b13861ac476384e913a114be1568b6289c30c843c88841089641ea16ac3470076044405e83651b42041c25f836f0fce279c6e580cb08824d9a10dc8491075069e10d81d1026342c42ca8760822304c40889203034e0b541b7803b017a0d4c282851d07121fa43fd85ed10324cbc29784af088210b427a8525130a048c25386bd0d6e105216ac5050076149c3d08bdf27d608e625e83971819069e09881112406069c44a803b0c5a3bd20d3c505183e477c09581a727d608e45b38bdf01961a8c4368b1282631db4088c11118560d1c2938d8b1dfa2294631411182620442131c395160a1a8a098c347139d044625f81110a4a149c1568b6907021e84449869509c10446610898d097e480c01d82631152112c83d883d1086210483988670f221dbc99a83210196033c06a810702160444351876b1b422c54098832905aa2aba454c12b097e480c01d8b6906f21df40838d170f1e2c5240ec9b3103922963d08c048cab09544368af482630a2497c85bb0262195244fc4bf0559022e04593248d5312d43544893914a2f82438c95315d52196230932a90c72304879817a9093254c57d483ba8022d42413c0bf0c160d8c85648259a9a320c1a288b8903b362c52647ff8e023e0211fc515015e02fc85c8c750e7e08fc230922d261a444a335d3490c5619aa3f8c98916d51fae39e84a68fcf0dbc9b840cd850a033228bc517131e11ea383c5d72069136e26d87068e4b141444a838e848f1c441c085b71ab2091c33885ed0c0e23bc018908e831b14540c6461d81b618722dbc0b70b6d11960bc8b4884e30d8428c8170818b09c406240a98e1e1c92053c15908c9000e0548003014d1f7e3f380008fb31f64749822f1d151f667ce8cc71fc91f562fb8c5c8f930a447618cce8f8b45345104793824626123c7c95316d11e364c481788eff0a2c1468a788ec30dfc17f474d832a125a3a2d25b14651c2e7a6902b0906402a36dc5ed11251b163478a408d4f06c46104693999a2c5a347ca6b194229d2131cc211856098c5f0468d8bda00c416f467f91b22cc233bc9df165519d64e58b0e8cb31cdc8e686db0d2a29f232bc46705bd194e03191108ca3056c46644f79e7a) (ReplayFast.packedGroup 6 0x17b40189250813f00ec22e8c270a4204c46078227000a027c0208239074a095411f8263094e0f7c07e83b9031a47fc16f42638ace088a11fc03b184e148411f897e84ab00ec613852108024224126c4491b6d08fe2b386b912a230bc61581d517c108e62c085890465027e01d8c2720f205f45278239021e2eb42c28131000a148460784491b6e3a8423a823f1832441c1d2809f001e2c542038add06b6178c126423f807604c46078c27044e41e40be8a4f0472043c5d6868b185611246db8681000a117429082df082a1d5c2dc86bd2046168c1ef42398262303c2248f1284671f641248b14843700ec61386190c4221bc61741f78d7a35e2098c03b184e05f4098812303ee21e461741f7843600ec0fb8c2704662f8436083df075e0e9c4e1861906fe1c44265813102461484527850b088a0ff43b288ad063e0f9458a8b690f2e032c1998ca712ae4ffc5d642338076309c0fb8457044e293c8a787a90ee208cc1cb8c19088a0ff43b288ad18fe10e458a8b6901960e9c968873d07bd08ce01d8c2703ee14848a787a70fc61e943cc81310246293c30c862516d244a434a82dd037208e2098c03b184e07dc26584570a4211741138a4f098e1a5411186c102622f84094914f0f4a1e9c3cc87e305ba06e4119862516d208e66b78b151946086a119cf49088a086a111cc2f0eae188435a8dd902522f82107c09500fd07de01d8c27099e00ec6138c2103ee115c28788d11856083c08382230076308425d8c270a1e2f849ca882b0f4e11643b782d308f5088e01d8c2702fa293c107810f175a30840fb84570a1e234461584bb0256148c1bf822306022abc2dd8f511b820e742e842238076309c0be8a4f041e043c5d68107184207dc22b850f11a230ac25d812b044601c4040807b02a62abc09e87950b76040c43f923908f5088e1bf850f11a2148c1ce822307f6370418085d084470dfc0358ecd22561d2a107c03b184207dc613817d149e083c285821b872e3062107c03b184e115c28788d1185612ec095877d06261e6c0b141f792b630ba0f9c577095506ee28987530a8506de389871500a906c626a84570e3d04363a8810d0225030628980c082270e041f1410d8d4a4c1a069c57d03ed02961929216810f14341a6870910f64f2c39483eb0fe61fd433686730bde17d43e581870f32378c086811305560be404380a50f06002c107884b01a60a1430f81ba834f00ec58186a11659062e5bb88ad186905e63428781120105a61b7928282a335a43f9414380762c448c88ba8826314943f540e3807611945c58b7b16b22e34284880e818700ec1198b6481831d4c2b240b18bee17d45864093a5be1fca045c08b147634e4524408b86ee362c51a4089818e3b1a01dd2030116024c12a8089018212f401d80b1018604c40a8850506e2050c95d80e282a30e5c5db41438076022c0498255011202c406084bd018604c405e80af0a3a0e54582818b05e6141c5db4131904e2644071c39715d9030e1cb8bb8818302c406189910182030c09880b1011209542838af68183030c098808b012602f401d80af0112147412a839517a6098c06080e3160a062c92585ed038e050c13b85050c32367c5cf40c3826202c41b780c2826304c401d8255011202c44c8808b012602f46c38107104e05444af8ae882a3209c1b883650116149c0b4875d22820c142f6877f11d104c601d808b012602f46c38b05104e02c404482550a4e2be414590a5196e1fcc5d0907302d2418c9e1875d024604c45e541438162022412a852d107e41dc0a193eb173d030e058808904aa022c9978bd48163022412a808b012602c425e8397174502c612a80890116024c5d7839717461144278408981120d1c48287f320d6473c0448347120a1fec40c836f26e2032c4c281231dfa362c0458093007602c4061839702622d5499f413189920e5c1be86b5248a475c49940c38116024c2258531097a0e5c61e40b18116024c0448347120a1fec40c8397277a4cfa044c0c306a6022c0498089097a02c41cb886d161502c60458093017a00ec07185ed08963272044c0c30eda0d4c0a885050e2e022c049803b0a5a07cc41e883f0bda41ac83b871b0cce02f422581310112038ca0186928113149c045875b0a3a098c0bc84c901621ad438283050272022425441798d4e2c3a0a8c08b012600ec05e815103e617b42fb8b1301c70d8485640c38186038c0bc892917c105e60458093017a095401d8365104e361c0838397061645042f6844b01c60dec0bc84bd17ae2c2c11188e882f313c407140c38262038c0458093007605e40618397181e137c0d840c38a3a098c05e80af06ca030c4938d870d0a45040c585ed0bfe0c140c78ec700aa06dc1bd81a6836f132435883b32489069e5878aa9051223a20bcc08b0126149c3ae816918560e5c26f8ada82d302f41548c7882a3022c04984bf047104c60d380e381c6022c0988be30896141493241318116038c049851d0076098c58b8d4f0261038e225808b0126038c05e8c2f17c6361c0839401097a04c61cb8c1081c709540458093007602f46178d87104e041c58b81b701c630b439a8b17032a0a243a6845301de2d6c60840e3869e022c01d837d0a4e1b4425f93e50eba20fc4208c790fae1e443b7866702a21b74159877502461a5414786831561))) (q (ReplayFast.packedGroup 6 0x17aa38fc34d0e3d1db6159859505b6159218dc31b27220f4c1e4900287cf0f9c8c6476b951636a455846af86b61aba167c2cf052e0c3a386c37f0e191d7624084831eb91d368dd91c88e7304ac52447378bea376c55a47358b0a2262392c62117251c7e71c84208e37416482a864720791c56310862516d508de11b8aa68df7301c4318b5e8113022402a433d867a203211bcab1046e2a2a202c213015a025420289b086cb4b6c266851308ba0d9235ec50f0a460bd435688fb12fe228c1ef46b986e235c235bc7f308ba131454846b58d1641e2319c633051a0a2420846a58d4a104414285968d53137414285948d4f3fec3528597047e13ac20846a585020a2c15946a19fee39ec7f846938eb6064c7fd46838976273233bc5b90b762aca0d3c1a708324b6c5988dab24622c1c83983010fe61ce220cc03f0895069e20c8179034e108433b817d06020eca33bc17d0a0e36ac22841a78fe641ac969830302fa069a20cc303069a20d420c812b278637643d2863f27ed10661a6906686cb24643c54179940a05e4507836514261a0c50081d514060c044f4841911ad0d9650783650cee282a1b2c36f06ca4f0c6a687a7062a0d149c587e31fea23d4501467786ca0dbc33b874f14220a4c3f99073229e05dc2808a028cef0d9474482271406115450488ad1dfa27fc1a28911271505e61b28693141619dc509875102f119de33b868314011a4e6c58677140105e61b284d10a1e1484113845d08ae11545048179115a28449c589ff197e113c4428a9114251a0e1a3836f06ca362c9ed898514161fcc091906b0e6e1a0634a885c8cef0d9496d938b1dfa0c0c50146759bea4b3a339c55321a919b6023804d1dc1195633b85f90fa918e650485f714c518ce1d7828b0765070601f875e83570d6c1a18d2b035602dc0e043ef8bea220a0f1c3ef134a1914326904e836b06d494c41c1864e36ca0dec5f70821031614d80c4833f0f2401481e3038215d465681bd0ef61de48829081033e32647798f94854f11946c582b2807700ec153462d80764a2a0c9c03b032500fe01d803e89a700ec269461f807634ea308c03b1a6517c601d8cf88b2f00ec572459580762e322bec03b18a915e601d8a6e898700ec261456580762d622a7c03b147914c601d8b9a8a5f00ec5f8452d80762fa2293c03b17b9146e01d8c008a2f00ec601450780762cb2282c03b186d13c601d8c4a89d300ec60e44e18076317a26fc03b18c1137601d8c2689b700ec60a44d78076302a26ac03b1849131e01d8948897f00ec57944bd80762ef225ac03b1789125e01d8ba888e700ec5e6445380762f3a228c03b1605112e01d8b36888f00ec592441180762c42201c03b158d0fae01d8a9c87c300ec54943b380762a0a1d7c03b15550e3e01d8ad086cb00ec506434f8076292a199c03b14a90c8601d8a5e863f00ec516431780762b4a189c03b13ed0b5601d8abe85a700ec50f42bd80762e0a159c03b16c90ab601d8b8a855700ec62042a9807630a2151c03b18ad098e01d8c6a84ab00ec634424d80762e3a11fc03b167108e601d8c42846700ec4ce4223807630fa10dc03b16e106361bd82c1112e1e9439b81770d2a0af2045ca3501160634521408b8076022c520845d147a131401d8371069a28f42908a910c521fcc4428a17084242949ed8fc313de280c5128a3903460d6c05f910c8117022c51a818d8436088c50b408b8076290c51e818d011628ec5128ebf25b628fa0c6ca3506de290c0c68da9142d063601d8a3d0a4228d4262845d15221fcc9ed8905144a0d141a486911406108c28b818d11ae27ba111c223103e280a111c21b142e05fc1118a410e9e0fe44568a388447246c50b421b843605fc1c0836f14060a2c9f387f30fea1fe4839907710ce4f0c51d844f147e0c2c2b18a410bee211c51c83970c2228da10dc38102fe22c4520821b0fe61fd4839907727863f0c51d8a39089e0a6c185421b82fe0e044588982831b020422b821102fa0dbc9ed8da7259e225c44e88150f56463c8a780cb144a03c40d19069012e02fc2f68a39088a10420b0c36f02524ac48a7831521e904ce9e18a6c8263084497a90ac813f00ec613809f0262131461041318076309c04f853d025611f40988c0f075211240c68133076a16a40b08f48831b00ec0988c0f0892027c10d8c26813f00ec0988c0f184e027c61083a90892088c095823308aa03a40778239031a393c03a8aae847304cc1da89a90b52168c7a98f550c763d42119d00102663d1a111c131181e12bc25c809f1841063601d8c27031a2da43c788ad162a306422a82a2831b00ec613817d149e04c46078449031a308433d83a9097204ac11190011e82115409f8c19143a1d9458a42238076309c6108131181e0ea4224821b8a7a14fc806418d8076309c262809e82c300ec613862516d214fc10d41158d82045204fc03b184e05f452785210262143c22e809f08aa03b460c91070eca2c549ec92510491027e01d8c270a1e04c4607809f098230ac22e8521044e23ec61782230c4225bc253409f80761174613817d149e14840988c0f013e025c01e80ed000a0584126842882c300ec613845d0a1e14846078c19074a142c2bd858520f2041c0b08797152230bc47d8c2b089a137204fc03b08ba309c28785210262027c22a91070466) (q (ReplayFast.packedGroup 6 0x5b452c833303ee295c96d8a291a72291213cca4502da296419981f714ae4b6c514834709b20d9452941f784f2296c0fb8a45087a0e320fbca4504f2296c0ea80c9050a0a2c1468a1b03ee281a13cc16d14b20ccc522874f0da209e45148d8b14a63a24185427982da2964199826b8e9e21120b6c16d1489077634a853f0e8d05b60ee816c8203040406441f79b4e27c20eec3330a42077452d871721221adc48241dd86660b6c064852302da1b044e184c507be25fc2df416d9ad6294a0b5c2930e4623fc0b0c36f0fe61fd483984168203040414987f320e64f0c0be8a52820304043fa829282030dbc3dd88b5000a0d343cc8427012e353458d8bb327b2424c48d8b6e81932f5c0648beb069a14b40be8a37020222dc5f3410197ae03246b58bea81930324296817d146e040422a8be5115a1d945a98afd06c62442080c0c90a5a33f45eb852d02fa28dc1a58d4d098a2f9a064cbd70a5a05f451b834b17da1e4c6a686b90d022f9a053cbd703aa3032034c16103ee01a41ce81b680d30bb476081dd02c20fec0b69235093a127c03481f7247607d487480a7237a0404873813b003605f40b5830b019203c41368269115634aa064c429019209e465d416b803607d4183826b01e210a406482790a9605ac287894684f3023c23a907884d723dc13680e104d20d0c1b3824905be1604306850f0bc6251a0b7c64d20a5029e1768ec103ba05841fd816d246a127424f81f7014e0e6421482df05da128424f806924763b0408090e7027605fc28e894702e210041ae8055061624fc1c886f5219a1c6a0b6d1bd26c105ae20385e704f1029e91a8ec103ba05841fd849f03ee0bb403490e902d605fc080813b007e029c078816d128e1074047826a814f43341368269068605bc4a380a70bc609ae3ad871a82c30774760826b02c10b0ea0683a482c3475c176806902d648d40dc812302c21a5416191b317d90b0e681914e83ef07740b592351d820bb403481b922e216c42d7831b02c304ec08184a30a4208e4296816109ad077691a8ec105da01a40fc909724aa07744f284e30a4246f487391c903ee1f3c18741f7807e156c2a9830d072e11ec37a860d0e35077622e923482d748d417680690a4a07740fb8d5302d50776292806903ba040c09d42a7873a071a135d1d7063505ae0b582ed00d248d41c08711237a439c09d801b02b2040c13582691a564dec161907902fd09ae38883811ab2056400d852504d605fc279937b01e208640b680a684d7149438880f102fa10a4064416ba46a0bb418585250e2201a4080813b02b2040c0ee8381089e34bc0bf90cd04d605ac078428f87024b52129c58501be11d420083a4844b0dbc07182ad06a6362c15e89050fe641cc8358177024633cc126862d0e75038e38b82a50da20a3c15382bd0f420acc2f8856521460b4c33786d106a61c5c1528d9101c61fd43eb8225118e094c2cb428f849a0d4c159862d221d091e92b80a4838f1cf49ce825c8357019c766412f86b61c442db8381053608441238d590ce2438413984050c5604c40d58c6f038e1f9c034828f025e027c52089fb14c60a34222812901da3cca097c29b048e0e042db87111ab219c4870862b18de0844139835b080a06ac0e387e7051e04bc4f98a4714720a3465b412f8e120a6c12383810b6e1c446ac867121c20d6c09785230262025c95f85090bea111401887ef08b2143c27f428f8b6e1c441c08d590ce2091c14d835b21c204c404b828f0a1a1cdc14d82110e220e04123835b0b6e3564338840503561f9c8708131012e0a3c16c8bd9084e4df43cb42d986b6198a147c5b70e220e046ac8671042209cc123829b06b610140d587e7038e027c1b7834b051e2b0c5fa828d0d0d0a3e123809f070216dc3888d590ce20a6c1ad90e10262025c285869b0f3a205c1fe8247070216dc3888d590ce20a6c1ad90e10262025c222840e825f16dc38883811ab219c41088273048e0a6c1ad840503561f9c8708131012e06e4097828f0a5e25e428d428f86ea04a48a787a50f4e1e643f1842705b215f418a850b02c904be2db871107023564338821104e6091c14d835b080a06ac3f381c721c204c404b862b18de0c842bc83130a9e14242fa8375025e104c49a8813051e04a47c941ab8cf206aa3fec14913091dfe1a6835708210d461a8849706960c7a1a8c34706a20d3a3bad0cb05950be61ba82f9041222822f5c38104ba122a28ac51509b50c6e18d87750bd61dfc727432384e60c8c13b47fb9fde19047fc44bd897e211c25e47f18fe212fa31ecfeb0c7a3fb219ac513007d0b3619a8def03c20b323f8c5f708e51fae3f593ed15851fae2fb85f514fd1f9e1be92868fab0df449947d389ba0a341b7838d196e1fcc28d907320d64f0c0bb92cf09be048c3e982628f971f2c0a681491c311f2e73b814b1c2d1f161d2804120f11c6e38d89690c7a190482947a99e7a3fa40a48f0a8c0b048c93f4335866a3eca206c605114d0db62fb87a905a60c7c1b6820b081a21d2353c75b0c5a18d435342a186b6092415082448d2718d434947a98a1a0d3438e88831122043c3fe8c9308c91e6e26a817d14991e569e18a5c8f1f142c2fa835910d51e367af8e6f028e3c723c5c5e708591dfe3ba83c31ccd1df629f90348eeb0c6c2f583cd078239422f5c3d1079e) (ReplayFast.packedGroup 6 0x41c83b93390bda3dac33384bb23f62e8c26b85110112304441b8b0b19722a942dd86df0d2a1a74064887d0a8217a429f873e815704ac0438c07016a021c60380ab012612ec0538c0f09ae0224608852312ee04940a890a326b2151c99a817517462d7c18e8369019e0a6c58588370bee22144468d651106219c01581090ed20774411848f091a10dc1d58431086a116c32785df088502d604380ab0126135c28880a7181e02246088523024a05448518ba308aa150c9ac8547266a333c5af83690196032414d8b0b0bee359404b83a1038e1d2c1c985590d7e162c20a40ab810e11f409384d6814f04940a88087014e301c28584d7011230443a78845174602ac25784c5041a3022055c08709ae0224608874f108a2e8c0928151014e301c2858ca70f2e41cc2918161229e0322053c08709ae022460882e5010e135c0448c1110c2144c3a78523024a054442284c509a22e8c60480930156032443e92ad016a1afc233932b1015022604380a70112024a053c087019a1b4405340cd810e135c0928151019a303c06a818d1811035606a8ebf0125033606a8093010e0334043816901ea301a0b4c08709ae14843108da920e237645af80cb02460df4262885d24820e8436186bb23ae14ac13940f5810e0dec0928151115a12243b28b5f019603d20b0c08709ae144c09281510a8611540748c07115a1d945af80f58d122c2a06ac0870113035460780870112135a06ac12502a214341ac808712ee4b3c8388621112e03540678dd9214e17dc07a415f821e4d52093cccf2462032420f8126824b05f404384d6823711749284101810e301c2fa8c0e810f04040be815f02a2021c0b0811b02d22db208dc11b0202049422a8cfd098a12bc3a783f9010e371c58d895316dd05860af81510202049408d874f010e043c0b083f902da2bb44a98b4282db049408d826b02010586080812502361d3c4228bb082bf05441a58101024a046c3a7808702be237456f836f050a0e2c3fa87990dee043c4228aec82bf046c1b1840902020494458833111c1046e08d815102d2021c08d815116ea2484149813986de22d40b04125824a021c5bb82850c4a062c48d8dc31a36312459082090961021e080815f010e05f40a8872302da04e404383491a9a063c77e80c8831f3a2461d82b7186105b608081390a46021c1a4874f0a7e353461d845d1dfa2614064816b82460cea0afc101010e05f446e815082730dbc0928101024e021c145901d0fe641cc2908349098a11740bb8efd1952048c06480cb094a129c1be91d70645021e0928101010e2c840be821106de0544002813918920d8c4138c3502be05ac5dc890d012e4f6484f869882d704040be836f024a04e46248827186a244c0a8415f82a2049408092db12262ee209cc10102fa05441b7812502721eec5dc4139820205f416c8150810f04040be83810202148c0a8834b010e1d3c45885630e921d1c57685a70c560dbc4058efd1226032405a8b18810f021c3fa887b02a1021e0a8834b0202021c58f812f176e3bf46c580c9130a140461d408782720dbc043413982d604bc1a5810105820b2a092cd1302da040208dc17d020300fc155834d023611740808239024a1b0429289c31d1200fc3af8cf3099204e412d4125819200fc16d82aa820300fc155834d0202046e6a685048203040401f82ab1b52086c1a6837107121fcc839906b09921962080c03f05560d3495880c906e208cc0498125071205443f9811b1b52086a066cebf1811024e606822302fa05440498d13188d024e111810102a2024c3a780cc812704040a88c0d012603360668c4481270dbc0498c330446057c58e817d116205441c0850b16e60a1446288451769057e111816d01261d9461940cd812630341b78c871865024e606822308aa26841b7810102a2024c623815f044e1d3c62280cd02d61eec5b9812f1769057e080815106960b4a080c17d0445024e0498c451b522dcc41389911639024e111818d187236ac0804089a5b61d4c26893192592057c1b2812701122bb44c88ba281134c641b2875325b6240434284d102a2057c0938093181206841bd93e906ee142c0648c0708aa1cc42ff865f031e02241ea85a50e09024e26887532632057c1b2812706e206841a2809307110b4e6a68c38859735345d94127987a049c0a884b31821049e0be8238824b0d341b883890fe641ac97e907319a626143fa90770f32378c99c8f6b084e15c4334802b1bf2049c09280850d2e1774476427989ca4fca0fbc7cb1cf906ce09581291541062609f91bb00ba0c14041416d82fa05420afc15119fa05b496484550312107c064837325b606cc142815f118a142c58c41b395da268c5d8418983122c2c70688ad180d062620f80c925b62e8c14883730a26082c3ed82cb0cce0bdc3978327064a44cc1f186ab081a1f1c603416d82a205b45af81b303122c2c3b28c0682db054496d8cfd083e03241a5836b08aa03a40b681b3070224442278113065247a434a827303720b743f087e50fc61e643d587f7070a07dc2a38bb283ef043c37b828b163105b61b592db16862db428588f90eea249456f415182a2296c13c816d14b229140fb8a5705160a1450381b3143505460b68a59066607dc52b92db14520dec13c8a4505a6032431b828b27b6286c0a88a0685a7))))) (q (q (q (ReplayFast.packedGroup 6 0x4562928114839b004c3d041cb803231ba0e3c28104c9034e2d280d2835f0cd49dd41a5a5b600fa0b9c37302e5068e15284ac82db02445be4169836e33d20abc325253d047e60f8b2f1322319208bc50d0ffa1f0a088c57b0569005e00b811e81b30a041458b62802705a40b685250d5a004c697811101b2045c24b834f021e132412191d508ba220c30b85f50a29045e1b7816d0222036408b830502ae1ab429293db0fe641cc1b7860502ed055e263831f01ea0faa08bc16d01b20d4408880130702045c1b783890fe641cc0ab914f0a61055e1b7838902ae1eec2a7415785221fcc38482f8822f125c2938319069d036600980d91a5e18ac29286ad099247544bf907d0925036600980d90992055c697862b0702149435687110486475422e84930a32255c10b811708f503660098d2f0c5603642494111807e044401f84dd02da11cc1a38efd0a350446182818a802700fc00984dd02da11cc1b78595007e13741a3926a8027004c0b6818f1236004e0d1816d0a4a1ab438882b3092e004c4e182b3099225fc33c811101ae0fdc26d401382da149c24b80d706320fdc00941a383460acc208820b06f205b424b803f09ba1a942fb843f0f9a09920d1c1a308321a940d741a3838e068c13f81a504fe00fc65b83050a35071e01f859502da063a0d1c03f02da062c0c981a3035e0acc2088497028611b410585fd00270d3c00984da835f05b40c781a586de1dfc1c387f520ee05b40d284bf097a004c1b641a58efe0e1c3fa90771f861d8c15881790026111a0d1c3eb075e0f843b183b2831f0894232417b8fa205ea0b6cec502da05fa0c5c7d3071d05d68ea845d135505b63568751099a1ad44a181b105ea167c22783070c4d05a626686bc82cb1d4c01f41638de6120c2408f3a82a31d747a884872089053e79886f3090a3f4a080cf43201e121480c407d83c6269403e863c816f127424f82de80fb269432086471fe501b603e80790041006601f8019066a0d8c03687b28153018c8c2406d807e006429a8469007e006422b8455066a0d8c387833d11c100ce0a78630803301b400c80330c16108c89c93ee806700fc00c80a90066040429b80eb27b20d8c38780b6815300fc08085370032039407580a8806700640758101007e14dc0a880e502fa00cc054c037015105469ec833506c61c3c00d846104f9040601f801906c60fe40a8807d010204020a8c15102c3211418840a9807e0d8c08080a909ea02b623089b900fd02a619a83630e1e11ec19e87210495028e4ca816302920534717408f8036005c06e406d88de01b200cc151066a00fc1b180190e5e01b404780f10a6e032c05683110152069488680a2815300640368423066a0d8c399872f007e023c29b815101e2032c05680a908f6118483c905f0302117c188874f0c0e05f41d2867102c218d40b4836f02ca066499a8d4d1b161eac1a5889d0e8905960b2818082d318d438a8165818e21a43268f5b1e36052482040c79cd6389c0a48e32815317b4018803f02fa0104090846b003602a2056c33506c61ccc2f6803108461c3c05680b7858a091456e8476815b0cd41b187330bda00c4657830f0d5e24e41748181066a0d8c39985ed006200fc397874f08461c3c84983010d5e24e41b480ad051a0a145478489152d02b638a823721da0a0c5b5408f803201b419a83630e6617b401886070c021cbc01f842302a21c3c056808f0ece038429b80a908ee118422f814f00aa0ec405a85a50b8a2b14188830f05c6236a036c33506c61cbc29f803e803311bc2c28019017e02dc23c83a508d21a4433e815106220c2c0b080b500da07d40b2814f00d6031a0b2d1b9053a0ba40b2406d86c6081c0e6806d05c206ba0b2c161016a081c035823b23fa223a0b0c363040217143008d8c818f02fc05b803f19fa05440c080e106220c2c34491b90c6a053c0e58ac524be4d0c12081e2803300fc0a8836301e2058412284b10496238407d81a303ea11e43008721077e080418580c7044e02d42d48067255e037400d813d0032258c0a681491c6900660c081f702c600640b286452099006670f8ef700323bfa0b2c14b1c51058e7898efb029638920b0c0f1066a05441088213042a028c06e8067016a05843908249040203ea0b0c36321ae0fe437686910cfa17141884151a59200fa093cf351e8e19147aa4125889a021a080c6ed0e6a0e9207ac1390841035609f861f1e6d033e7c787bd04e503361d480868193338c0648e87045a3a7a064c22b045e3e1a03ac075010d02d61fd831b010d02ae16f86ec814f01ac76640938f4605da044c35d04c1021e043812502a2135c0448c11014e303c0558c0901263a2406482c11a61024e04384d7011230440558c09098a1af404980a7181e148c092815121460b045d187a5016a0e848a6914f16be03240e386c1225102d604380a7181e135c0448c110156302426286bd012604940a890a31746301c0809107194a35944418b0b012e041c15040ab810e02ac204812b0df6021c0448c1109ae02d420f80930156029c607812502a21d948518b0b025e2e8a05ac0c9010e333c3d280ab014e303c09281510bea20542868445253902ae0438c0709ae0224608852301561e943d3876f016a024c3a884551afd02d6043812502a2029c60783590f3214340b2809702c6) (ReplayFast.packedGroup 6 0x407a131c03f04c60f2418d8878879300fc1e4830103150f2601f847306a6098c855809e878f03ac20a43c598e200721ccc1930c6a0e621e1ce491fb208e47f1431d8eb618cc18e43c1850a030a1dfc57b21810dce1b983bf1b76082c64243bf847207dc646437386e632221ddc2131d39058e148857b070243040b18742852315ec3b94173852205ca1d8cdcf02fd0eb6083839481c71654071846482c7167c6a285ce829f058c0a74353868e0d4c26e43ab847e0c5c0ca845287531444938439d83ce012c90685c0873700a40f68076873318b47fd41c7838e2c321c9c12917b5055e3a7852303c60e343fb876f0dbe1b8434a866702ae1d1a0d3c1a716650e2e15a838588ee0d162a98345002a0ee21bbc33d20cd0b3e167831086eb1d9462e43739b6e08246ea409ba3621a443c0400b830608c40bc809b0212002a15bc12503c61df415b436d8a121434523436b9cd6409c10482172082449c809436586ca39a21b3cf411e8e085c7184365842e40421b1c75312010d76120903d033218940668725201a078c9f0903486b340f473a9055042e4f8481041138e9e044a1abcb3314da4d74628435186ce266a1a7d025205e086c80243458aaa0e84203434382f217e431c40b18162027a19fc3d908e20b0c1dd433d86960d240bc433b9d5240fc2059022866b39642948e68822f0d2c08b43339e6e3ccc0fb8f34863f18b405d8301063d0cc630886130d4a3fda194cd4910f50c9e6b58506864307342ca935909bd0c7e01f801f0d250c7630986111fed0c6e094851a862b158482d8d5c846708cc0f18fe2828302d42a08141062a088c112904682df192c0b74319819a3d1218ace57201a406c29e820b20290c4e192922885f3021c7f842f78512065400e42e387360e141a6847285c3052c7f442bb82063712156c521099a4f4a0dfc1bf1dc50aae38585cb090a120479f425b84b612142438edc84b7109475941bf9db6120c75a4145828a06fc77282131dbd06fe0fb821b1db505167718edd042a3baa0a0ce6d1cde086c72b413ba0f205143f640fd84aa114c337826281c7038c156406b803226a2024c0491c8a088c7e54049842608e4721401d803a3dd41718e3700d61b44024820b0472088c7bb80011ee2168c8d7404980d61b441718e37003a3dd40a6814b1e063c8407e8f7100923dfc36b86d50a923ddc7be88091d820b243e08f6911860c4416881df1f2901261718e37003a3dd40a68f0300d6012417c8f768093012407e8f7100d60bdc00e8f7505c638dc0a58f211d823da42ce824310121f0417886d11f020fb4187800103be06fc128849505c103f600e8f7505c638dc0a58f21029a3c0c07e813b1efe12841788140827700747ba806b0dae0f6c7bb404980d60b8c71b801d1eea0124025804d1e423da47b88ec11eee1b5c15d406b85c638dc0358f21003a052c7ba408da202090a01cc0fd007207ac010808d055604ea035c06b1eee0b8c71b801d1eea0c4c0358f7707b63dc41f682e31c6e000400e8f75029a3c0c07e80691ed2167412d82e31c6e013418a824284b70b8c71b801d1eea053478180fd100a20bc12d831588fa417c2188ebc8627088c9498f70857744ac7bf406b85c638dc00e8f7500d611e40a68f0280d73df42b682bb1ee201ac1718e37003a3dd410583d70b6a01a47b48deb009616446d1885510b242044178877029a0b44781911508fa096a15dc2e31c6e00747ba820b0b6a01342c7814d1e060c4c6d1885522c2090c23e82bb027d0c4e9788dea85f31b6423c8f7c85c703bc00082e301ca3af421883dd1ee10aee00e8f750902120c15d8f7e85c700747ba82f91ee2084c171430d8a42422217cc2e3003a3dd40fb92131eed0bde00e84bb1ee90bd613c8ce885cb0b7442642bb85e23c8200ec01d0576115c01f8f810e021d7a170c42f1ef50aee3ff801d07e638dc1ec8f7100020b84238846f1e063df40a38f2105763ddc10384310c820bb475e90cd1ef50aee00e82e11eee48041878f7f05da1b4c6f584d2803b0b847bb801d1c6e08947b882e5003a0aec71b401d81de0b847bb8001042a3dc4237803713b2126c0308f7d01063da47bf86d30cb6077c1f382e11eee164423e84991e42007416b923e85cb508c79042e381de0002170d0fb1f021bf40e742bb828e11c478142ab85d20aea0e7c03f0ebe3e020e3c44702fa341c0bc81c70fe61fd483582ab039e4b3c59542ab9a0e0e0a0e7c44715c2353459182c116521d3c0e782aa838f21ec0bc417b82f6071a00fc29706b64f6410885b724de0df400f824485bb07e40fd80b485b31dfc2fb841105a7353428342cb86b20d5c0bc42b7824a078c81142b18af645620e4c65d03910aae3a7851310de044c12e91f50cba1caa141c67705050a6e7ec82131f9d0a0e0438ac8850300dc161427f8a1e4692064c7df0fb2084c064427d86b6092a135c67110bd091e1988325048d09967e78fb703c23e12130c0130a0d01de1df807684b70efc2614243877e0eb2043c5bd010d0906224808684771304043407380e6021a11cc3cf010d08de25c8086846712dc04342258796021a111c3c9010d086e1e38086842f0f1404342158786021a109c3c1010d082e1e9808684130f4404341f7879a021a0f1c5b9010d05461ba87c88203054408040cfa1f2033a0eec33f0679)) (q (ReplayFast.packedGroup 6 0xed418c4045817a147401a80af003a1044001803f0382135497d83af008a078c1c880cb01b641c404482a9092e25044429073229e4cd429381cd09d1011600e81c10822000c26a92fb075e00ec01a90531fe23ab41158fa503ea160c1c7403b803a00fc0de809e806b00ec01a801d007e027c35282b3038217dc7fb8463121100ee01a801d0566012c00984e9025605ea01ac411003b007401f8035039a024c1a4801d007e00d40e6817f06de4f9c4e287f5025641dc26f8cbf09e202f467284b5127a13841828c71032900d601d80350c3e271201ac03b003a004c0bf830b006a0d241b783870fe641cc01f8045229e146a022c03506920dbc1c387f520ee1fcc8398dad049900ee01a8cb708a100d601f828b08961dfc1e8828b003a00fc0e68092803b0b6c00e86330d4a0a2c0e28162803b098c3bf906701f9000e00e81fb0005007600185a507ce495401d801d006a0c0c3778703248e0b6c254812f0c660f3201ac0030b4a15ec2e8401d8076000c2d2925508fe0f9c01f818b1f92076464d819323c20c0c02280351faa3ff479e8fff01a617448f985990cb6121c00e85691fee090c0c185ef168900ee00185a524aa0f9c188870301f200ec9f881931c960b8479e40f986221c0c001830905de169492a83e70c6608a479e8fe909ee052c0ca87a91c960fa4922403b8076000c2d29155076100ee184800303a219e410883110b4a171c0db82af05cd00d600185a52571000e0a1800301f20c22001c1d7032200ec00180eb01ca050c0bf86a3039e0924181803483af064400180eb00760c0c0bf83eb006a0f9c13d82488323064400140f9828600ec16d812f032603e418741958806141c17b84b48077000c01d819182860fd42eb403b8076050e1028002807718cc01d82db01f3004c130403b8006064407c863304ba0b5401d801304c61dfc2fb823f1abe104201dc3030006064407c8633003a00ec0a14191807e15dc33981908077000c07c801d007e46a412e87f105aa065416940038076000c0eb822f04620c0c11442318462075c117863300060f1416a825d8dfe3fda118c1d7045e00fc2bb86130ce60e5c2e9422f800600ec117823104ba1bfc13dd0c9234d0976001823100760c0c01f81cd03ae08bc0c9817f0176092490788010dfe46ec6e8423183ae08bc1cc41cf832616d42f685d90462359c0e74231856610ec154422f82fe00ec1be83eb0762436c86141d780060c1401d41cf84c600fc3ad818f09d603f2025c03f0d4d000e0e0803b007e05fc001804b0d4a0cc405e81cf039a1a9a0e7c1c11d2e00fc0eb857b0402073c04982311fee19cc6c04093807e08ba025c003007600fc02581cd03ae024c117c44b064e10420ebc1c1007e062c1d5863305b23fda049c03f0076012c0e681c10b6a15ec049862b04ba0c040eb829f0ec2048c4e2809f092e135434184e881270df413a82190b0d012e01d837d000616d401f804b0af6058c0498673269a155c245409384c617dc0e083011ce6355413185f7092e1354154831712820dec0a5809282c7098c3bf823f05321042025c263000605fc0e0803f075618cc18e8ff7062213cc2fb9289059a0eca001c17f007602ec4e3800306fa0fac1d890c30796459a001c17f007600fc02581cd063e00fc01d804b039a038c1e08002809705fc01f8d6701c6000c14284e909aa0de428c83ad26a9000e0bf80bb06c208740ae81c100760b4401f8fb31c963a5c0258311004a077c10081cf1112102400187830f1242043da918110ed00ee117803b038205fc0b183cd0616359c3524163807605fc0e0822f05b600fc292827b0d4a0cc47d98e4b017a012c185830f1d2e0a9427981df0402009446181cf02c601dc7fe8575254d09ee1b080bb138e09ec497824b057a180c864884e857b08041ca403b85b6004c117861f027e09840c985cd00761bfc3818f58807700ec11b82850579098637f83cc845f0b6c0bf83eb07c608bc2bb83e0845f0b6c009813f0c3e00fc1f68611017a1bfc1e68e850c6608bc13043ed8dfe3d8a1f5c03f076203146b78c6d09550f8e0e082db07d615ec1f143eb83820b6c30f813f079a18cc2bd820107c23ca47b182d9045a10621f3c6ff03810f8e1c0866a84c30c1418384bf05b610446c5826087c300fc33985570bd50f2e86d92ae871f00fc339803f1c7a43ac2ab85e50bd6198416d42d5807e0e3c2fa85f705aa4fbc1d943c58dfe0b321d5c03f21b90e5601f89a923e5030e06183e101f90c5e337888b22b50a8e28c90e1160a0e52143c2151fc509561b783890fe641cc6a68cd301ae0af2126d14f079503f61f1824d04c60d341b782db07121fcc8398cd3019603f4351817e81fb0dbc131834d01fa0c5c1c487f520ee08fc151828702fe36b41d583c481fb0b6c1f1824d04c60c041a683e706de00fc1c489850fe61fd43fb812320e641dc3b78cd30546032c1cb83050dc6095407e869504761b721f3c36f143a032c9b843e39236098a1f0c4fd04c50f660248e47042e3f321ebce451fae082c02493e11fb10f4e7f08e4b0412085c7f893e11fa90e6601f875b07310b6e16d82a90c420b6c1e78dd905510f4677e845085b7098c1a690ab04c60aa416d8516879f04a429343cd8c3e20c2151c23f108e0a8a1e5c451108e14ba1e4c00d238d0c6e739903b042e) (q (ReplayFast.packedGroup 6 0x484481340dd802a03b410b91071b6e36e420d824d01ba0b7c23b84610339037600a81412059028600a910701fa3f5c2bd9025085a000c31f840101ba409c0508f8a80cb36dc0f681e700023ee4032894e81db005480080ed06ca3f3405a857b01f203bc098c0150b3e178486d805502e6058c0ca826707fd03e615880ef8c8a404a076cfcd002a192c80040e9802a012407480ed0446397c31f8e5c81db0054802863f200d03a611c82131caa18fc729409b9e1a052479f401780be07f200ac16f002a0b1c00a80ef007605bc0b880170222471c0c091bb237a117411f828e802f0054077813102a200ec076816f02e2005c04d8111238e003c006809d01d201ac07c842b262a46b423a830502760112074d04d0c7e412a04dc01501de04c40a8803b02f603b40b781710135005e00a80ef0262054401d817b01da05bc0b8801701371d5408891c7001e003489a809d09fe11748dd8044802f03bc0a88171002e026c31f8e750446408204dce730446407a00bc0ed02e200540b780ef0076471c006809d001e044411b80e9026205ec03580f908564c548d681fb09fe11d418286ef03ea09dc22e813b0332031c111814d1e1d0056159804b01de04c401d817b01da05bc0b891d7056e3e5c3c385bf08ba00540068255226a005c27f9107013600c49ec8c91040e1faa15bc13102a205ec0b78171056e0af4018806b07720ed400a811b08ba4c5438784fe857b0b0415b82bc85830adc82942bda0b2190c7fb42b7856e18ec3248ffa856f415431f8ff0856705c401d80ef00110abe329861c83b346b42d2859f04ee07641ae42ad80e24a94104878c8553072c1db427b93aa09ea039c31322190076039801d055a01cc37f801c80e7054401f80730219067682f80a280e701ac90c401d92da0072011ce9b042a3aa2005c151007e012c15480b5220e471c08882ad004600f43ec8249038e0cd40398075055e3a840008f13204a067400587ae855f0d9410b840b1d350aa60a8803f01d60aa41579107006e1bb43ec8249038e0cec10a8e9b08164042157c2a901ca00fc158825e8553054401f8c7305510ab603591ac85533f5c81180370dda19241a7429f846e097c066410d821a0f2487e410d922e001422e819102f60dcc27f8345074a0ad4006829e819b08dc0669000814305cc08680a085471934325903e853f05ec12a8373001e2532148c0fd02b642a208dc19102350a3e0c891ad077e276a140c26311ce073a08dc17b023509fe13f8281204e086c803428183ee0854809427fa082405c109903080070ea4001415782ae000a089c113000509ee19f800284cf099c0014279856e000a139c363000509c6140800284c74fd4001426185ea000a12ecce90005095613f8002849b0c34001423f855a000a09dc13b000508c635a8002845f1fb400142298eee000a113c279000508861618002843b1f14001420b9afe000a101c8f7000506c60d88002837706ec001410d821a000a0c6c18d00050306060800283eb1e7c00141d9a636000a0ebc2c10005074647d8002839f217400141cd90de000a0e5c2270005070620f8002837b0f7c00141ab8b92000a0d1c65f0005065667e8002832741e400141918a42000a0c7c4c50005062e268800282ff133c001417d8996000a0bdc50f000505ce291800282e3115c001416f88aa000a0b1c751000505762a1800282a3150400141438a72000a0a0c537000504c629a800281fb144400140f9a2aa01ae035856a81c71a840b789d320690356299800281a70a3c00140cf800616ac28887b70f160152062c5a90405030e0018521044e1ba40ba40bda09a40f41099020817739d43228e6481430e04148409399ee000a044c3070ead012e0be8002808b258c0228dcd1c6901160a6814b1e0100fe29f8002807714f4001403584ea06ac139401d800614fc004c003016a11040a0400380060b6c00e817f0d8e030c001c0030012004c01a803f013e11cc6c584de80070074004817f01760d84009803f00760d4c0018379008a13a49ac85190f4a05c483b8107197e136c9a98397046d011601f803b06a60e0a001c01d000605fc05d836106fe00d401f804b008a063a025c01d000605fc05d836106fe00fc159804585460314098403b8012004c01a84971ad612d2004c17f000600fc0e6801d01760d840ae80350a321b1c0b880e3020e00241b7828505c61fcc8398321069a0952004c79b26a213a2001c035061600d4184801d000608440098381019e04fc30e867902fe0e0400e803506c202ec06281cb062a09c2001c013007e00ec0018009050a1db2004c03f0d521c2401a82b30a4e125c1a98172800704fc30f86d100060f3406a87010dea1bac79c8f3b0ada16340bf8f3500060024105833301de38aa004c01d017639fc0ae81df043a02046d18e2b10ae216c012878523960284004807680770c2401ac51f003b05fc00e803f013e00ec00e877f006a136c65f8509088a223440b929c806b02f43bf801d08221c2401a803f008a012c3ad801309d204ac1cb867b019a02241d78307060a125c293813f02a23cc41108e80811300742748411051200d400180870cf603347e7404b817a147401a80af003a104401d800300960ebc31981a3092e022406d82f305f1012e022801d006a0c1416d83cf110e004c1cb813f09d2) (ReplayFast.packedGroup 6 0x8ec59740b7827e046418540af802a002407585e9016d024e00a800901d601b42f48093015e02de2c481fe80db00240298099006e020c00280eb01ca005420d82df08c201b4059826b232a065431a40af8022002405080eb231a005c00a824901922c3c589823305460332050c2370476307a049c00900a6026401b8083002a004407e81d10c6a02bc0108461265618bc2d38305027e02241c9887918450246064806f961e443c59940538012017c30c826701ca03f4008801500a607440dd863500de454c1be832280df002402f805d01ca1f540378089801200448c68017009101be004805d00f2012c008806f01120e4c0948a3b12c203d45fe4089802e004400a83331bb20a34611406f955206cc4fa806586962612029c00900be017403c80e50022425402986350faa0c3a029c011212a002402f805d00f21d041888955061d012600a8101055619340a7403d847608dc08f40178012005c2cf8c73002a03f415881d121e242fc1e34017801206a40048c73002203f40738037002e00540e8803d04ee02840048011007a039c00a829e807b0394004401d846e08ec5c240118012064401e8c73136a117404c8005049a00440ba84e70802007201ec191001200f41388267000a00dc07e8015136a11740c983a10106026427f82910dea0a0416f84010d620c2c8d880490126031403e40498ace022201ec1910096002401b845d136a020c127825d001200dc0c8845d136a001400883a501320e12008c191136a00dc14882810d62439a004c015002203c43b3800900a600f400a800927c20904066403d802a00440788767009209cc0bd81d10012025c025803d1846027c5248675084d00f60048015002203c40bd804903a20dbc025803d00ca471c05f93e100de025c1458179034e22cc578406f802a0f641eb4065802a004407880090ece014a024c009002a004407887670092014e05a8f9700f90126004801527c20124048902d1cda085c80a404980124f8400a801101e200f48e3857b02820ac400280530172012415785d504ed0126004806500920ac400a8011028203c401e91c7017e15ec02591ad06d6156c386806783321c5419e8d4c8093005400880f1007a471c05f93e1009208dc11d80d9165d019600a801101e200f48e38141000a014c05c800927c204fc03785a52359014e0ac84610851002600a801101e2064422e800901860a3a004c00500120dcc214810c802300540708011077a019c04e810d21fa13ec0c880052112106c03e401d8b42037a008c0e1002a02d400e8053002202dc0bd80bb00ca006411b823b01a6318c5c2891b183d019606385ed006202ec047804b01c2007400a80b500a6004405b8065017a0e8c06d871308be4e7416f81210282011206dc015003a014c00880650096038405a80b7017a031c06d857b002a015411b823b0b4a183c0ca811f02ca06940d085c307aa0c2206dc0bb01c2007400a80b500a6004405b817b0ab646b411b80d383a2028637f80a0818f038400e8015016a014c00880b701d102ee032804b01c2007400a80b500a6004405b80bd074619c406d80c701fe02ec0e9811901a6037411b823b023e170c18440dd802a012c07080b50af600740298011074619c405b8065017a046406d80c701fe11e47c880dd0422430c19282470402091205dc0150096038405a857b003a014c00883a30ce2012405b8065017a046406d80c701fe11e47c880dd08c222fc0db84150c120b7c9a5814101da052c05d40ed9e523d147978e351a4e067c7b340dd8b4a09a413681b7082a18242068350818f118400a80b5020a46e4197833704ea169416e923a817b05ec2bd8063027e466409e835f08c211ec05e85a5038a174a05ec0d325561be411b823b18ca2cbc5348c1f06aa0a62032c17b01c2005405a801d00a6004405b85a100ca018c09f9199027a0d7c1be82fd08c209d423d821901bd0196032808f0d2a038400a80b5003a014c00880b70af6032c11b823b0e5a0734377905718c901960328015003a014c00883a3016a15ec02581210e5a099c0b991c30dde247a050c19901790246048823904464032048ce5704263992032c0e1002a02d400e8053002202dc02480a3047219140634011816a15ec1d28111002246ec0ce82390426388c0a48e2c80a7005405a857b01c206440bd81bd04c611742d08063036e027427f809100a6019400883a3237a0bec17e816c80cb06440bd845d09fe024403186b104a6157c09d401d802a028405a806501ba007473640dd8dfe002a032c015014202d400e8e471cb2038403280b78b3e03f42bd8015235a04c40e8842d080218ba050c01d1c8e005472c83bd00cb1914735401d80ca007410480a109f6038403383bd013a005408690fd078641046eb863f016e40fa050c06509f620440e7401d81c20194033809d077a00546dc8fd7204e18fc8128581003a028c15a841b049a13ea00ec015204a36e40708067013a13ec0e580b70039019600a80b50af603b410b80651f7216940fd85d280cb038400a80ed042e02843648001016a3f5c0328ea1004a01342bd859d0c2a40ac06e806301de3c4c0de91bb027e471c168840910ee17cc3dc40ef837a466206ec36701461b3c23c85752051028600a80b501da085c7eb80e1220e03f406e9025085a028431f840101b6)))) (q (q (ReplayFast.packedGroup 6 0xc006c4710559002e00580151e9d002e22080ab001605fc7ac809918e615ec1ed8f3d008a191423c92891eca03b400882e4801702ac0068f5f041208540fb8e351e8a002c7ac400d815634946948c73001a38d410b8f4481570e5c05580b91e8a085c71a8087840a021a05cc0ab072e11040e593e081570e5c7af8209042a38d47a287270c823d9204ccf5f0c9a3cf203cce631c5e0b5c71f40378f1e2eba00ec00508ce007401d80d5007e002401b8079013202ac07140758bc201d205bc03f000502ce0eb87f4815f077413e40a19cc639642408e4c812b05cc9c7409382560e4a044c2cb2716027a043c3f5003a000a041c05b031e0d1c48287f300b606449a7800306de020c00a82a514ca22cc04b8329019603c404083108107016c00a82030026012c3d6808306de42ac53287bb18b9020e5238c1b031a306202dc05b010e020c609895b1835021e00a817302c6082a041cd8b068e42ac628405b802a020c044823b0096016c1b78093010e4a546b187f714ba1e4408783291166055406593688127020c044823b0096016c1b78d8b14ba140c6278019038e0a2c0ab405b948e304c106815f0256143475f837900b6306460d8b610d2a044a044c04b010600540448a4718263afc8518c1b183202460bf81948113020c00a834706de353452e8503189e00640bf81c7032a0a2c1bb808794ca057c6284083982e362c626407d82923c5203ac57f039101ce2d191ac80df1584971406d802a072a010cb1714a21d9460d4017a37604f41f888648023005c008924d04e5005e0c580170362004430c806d0096008432a859306850086010806f14ea0dd459e406f867a01246d2871c80db1864058809f00960b2c54d836d214d019e535819714e900f61fe843913762082008c18b002e0fd437f818b00ce05ec00886f908f500460c580170b3e06c431a80c103e601b42e385cd08f2004429d8cba8023062c00a8017073e173401e80e10096068c0b3806f00220b847254011802a01cc0088e7280e7052c336904b046a003c7cf406f802a3d1475c84311e9d01b60c583db002d019e0c580150dfe089a030c0eb01ca083a02fc17f0ecd0126286850914c900f6124926f241d00b634881070325008e0bd817f02b9007e22f865d045d00260118009003e085c7374023a06a40341128e64803f0854004401d831605fc2eb803f03160074188830f0742119c01180d5002a05fc0bd8005005a4f644a2801f0cae08a431a807c805b05fc0c5801d007e0014238846f01aa005463e82cf0656195c0714023803a03540c5817f017e11bc2388c7d059e001419581da803b00fc0c5818f02fe12bc00e8023005a021c0f18aac805b05fc0c58015003a00fc38340298032027a011c04b0046175c02580151fc240d413c828d050612cc4fc4023802a0c444228fe1051a00a200ec18b02fe175c01f818f003a008c0168087051a3fc2016c04b024a00a62fd8d4d1579008e0c5817f0bae00542578023155a09e45534023831605fc2eb803f031e01d40928087182604ac737874d1ebd00760c5803f02c100463258e64801f00a466e87b10735003648b819107160884007800d07720ce42a984750439002e030803704f5002680d82091cad000e00a8009006e005c00183a512da05ec005815d02e642f415e400b801200540018011231a00740bd896d006e0e9400581d1217a01b200ec0110012000c11b804b002a05ec4b69107231a03ac064824902f22c3c05c81d104e62ccc08b8b30800710240048011006e0054075800309da05cc6b0858103fe07c401e802d009200740114049805a00f434a800302e6012c0088237047602845348df918c900b601e8009002a00dc072801101d6000c6b0858109da07fc75881f10282005c8c68145081206243738023009200b41dd8ea2805b005c0048011231a005414d8085005a08ac41c87830f121ed402f82131f6e09947a182570a99017e00a89d7254640ca024c015043607dc80640238012005407280111d62005c8c6814501d623940118049117608ac36682871f9901262b78575208500f60048011002e463401e81890092002401b801501d6000c6b0803d002e0504382868b0d0a199c008858109da07fc0f885ed02e6012c3118067060a017c04f8ba723ca292202fc36f00be0e243fa90770e322f245fe8a6b021e087a033cacd15522b2c4fa83710e5100f6004803703e2005407580031ac2160427681ff028205cc072801100ce06ac039803d001200448c680150aa1019e004803700cd007692785a70039008619e910e8007002400180370042019e0f8801d8012039413b8015001200448c6801704fe051406b8433086e0074800405f869a0d2c5354021802a06ec07e81d1001200448c68017000609fc1338005006e0394075804b00da17b42c0841b006213fc230845f004202cc304805f0dd616ca010c60f0bca0254010805f04ee019a036c01700a7005403e400384ce00540048011231a00dc07280eb009603f430c80530106026403685e900064cac010809300de074485e90bf0c6a18bc06785a706260c14856813f01120cf408c8c71012101be00a800901d600448c680af04920324037402380463a82037c011001202e4025833d212a186403881f9016e0a7405d8d4d00dd02ee3a082ff02461b2c0a940b9846e) (q (ReplayFast.packedGroup 6 0xc3c14b8009012a0dfc07581730e2201ec003835b04924ffc019826f003a040c3b04007802a000401c800f016a000c040801102c60c3c004809501d6012c0ca8089232a1f7c0bc803b038e009c1fe8fdb205e40940038c8b03de1b5c56a403b872e000a013c0b1037a353433f40098006005401c800f016a020400880090dd649dc013830f05a20bc401d873d01ca00e40048003002a33fc12c859d00b2070c3df88070486120c0df84371e9100ee001808100221bac18782eb05a249dc00a8757003231f44eb80e50646488c67f825900b22a5c54a8ebf0085009e00a8039001e02d493b8fd720463ee40f4800924ee00e400a8fb900b2000c00886eb01020c3c16882f1008604ac7a3400f80060fd401c800d0012000c00a8e590af6009c0518e2f00824a2402b848302f600040c1804b10a200ec113826102ba05cc0228e3f05ba11fc2d290851cc2398c33285750b32003c32d8055100e176c4194045802a38bc02b8e45000606e40f0804305a2011c03c403b802a00e40068e590012009c717848300ae028c944857b00061bfc1728e3f22da010c168803a80871674046403b8dfe003400a80391cb2009c71780a325120004004848300ae000c18782dd1c7e16740218242804f005401c800d0012000c0348e3f0b3a016401d80450dfe009c000916d008647e412140438dfe016400a8e451006202488287c1193247641288e5f21923974185822d0ae60a940cd403b80120054006803900d238fc02c859d00060b4417880430142023201cc00d002a00fc0088e64804b000c00a815b02b201fc642400d809e00fc027800d00e2002400a80b50dfe009468c8f47014601449448001061e230c16e8f4b033e3cb2012c04f002a01c405a86ff001201340018069004a009c00093d722da01dc3bd8779220a4584001813f08fa090c2a280f6804f08041874025802a01a403882d105d20bc4021803927ae009401382012512386c680803b02cd010e174801500d2077c8b6816700864a2407d8c7d045e13e4081803b126202a4078404f801a01c40048015005602d4113804f05a2014403482f100a64f5c8b6803880a7005405d4039802a00e47dc8cad1f7d01461688071002a3ccc7a380a3251200049eb81ed195a00e47a682ef1e59013e00a8071005602d40068009008a3ccc7a3826101464a2400093d702f607b4656815d1e9a05cc023c6ef0ab9011600a81cb027d00e60268039000500ee4718d0c805f006466581ae801b00340918071002a00bc4294039a41a3e52017c03f1fc10036001817f002a00340f68001024601c4017400d824601c400a800d27ae00ac017c0b52512028a006c0030012013403b877922c2003c038801502960034015902b016a3ee437782ef03f60c3a015c17f0005003e2438599048500368b090810b3a00ea004c003002a0024726800d1e7e052c0bf9000801b00540158f0d0012393400680e11db6011c0258d9d1f96366400181eb02fe0e5c05a806900720b147da93cd00024f5c8b6839d0032003c80381f3200900ae00a800d01c23b6c0048e4d1f96000c0a68147004e400479f817d240e04fc176900b1f6a166c0f3805122ee2572006c015001203c4006801500123934800814b029a3cfc786806321ce0bc4077400d807e4032004c011007e00540439003000640040408fcb001207a40f7802a801300540439003001240242b69001001a402c36b858d000602047e58da310ae2154882908101ca03ac76d8e99192a4974015cfb5000201a414a809a8013005404390032002003480586d70b1a000c0408fcb0056059c00081ef0ade368c42b9105198a0022015c2a5002a021c8019001001a402c36b858d1f96000c89c82c900023c340f7856f005e368c88486b2801b005404390031f96003480486430c92401c03a9004801b0054043900320021b642b6800300f602047e5869f1f6a1d640f48da310aa420464a80e51db500260758e98800b000c1cb8c9b002a014c00280f100d64fc2002c01501d6017c05a4003800600140064003800650c400440058006062c06a91270562001423391ad003a063c2da8015016e00441ac831b0c7e0f4a00ec68d00d5002601f80088023007400183f500ba005400e80eb00060204008902d1fc240d4753802b00160114027900d0c36163c1218803220a3314000829500f900ae00e800307ba00540089035201a007400180eb1d4e012c05e8f150056048c02e80851fc2374c0728081044e01a47e08a8703d219240c2903b086e03cc084810b1bb2160403f91691b8a27ac4f689fd02f6206c328401180ba0264008807281330074001805d07ba026202ec0e50156017477840ab803a0fd4001405d802a03940558ee8807702e443b401d87e6002401d801d001900ee0c5801501ca01b401d401d80ba007205ec1cb1f4502ee05a817b04024a246f38166817304b412140ab8c9a3b6204cc4310c9a3f52039c431203501161ee8008803b00541544009802a072c00480110006062c00a80e5003a00ee1df81d8802301b41a0400d803a000a004c0030076004400685b50012072c1da400d802216d4001800d0b6a00242d48e650c8239d2008c0111cca39bc022859f0b4639d42178e56808b0044737935b00050046001801108e24a92008c011042e002c00184710316051c0398f108023) (ReplayFast.packedGroup 6 0x8400e801114e50086001817d0322001402580150eae29d41138a90803b0024835801f0032007200fc0050076012c9678a64803b012c0028179000605f483590730bf20a2c002804b00120dbc0018015239e05dc222812309de214a007c03b0fe641cc002804b00121e540088132801300140258009004600745358d4d27860cf483987f3001d0076004801b800a00ec02582930fe61fd483990771f861e5200bcc9f00590026002804b002a000c0be8195001242940bc8293001d00263f99073000605f40b9836f000a012c8a781770116048c49d4005800a00ec012812b003a002443c8c1a801300740128005007604ac23e804b115a0ff42228001074e3e3c1f280cb001200845b5821104ee00d430c8369007900262228001074e0dec310803c800b0074011809f0076000c00a817b02fe074455b8c17004a05cc00e847d0046027c55b801f000605fc01d812b002a12ec002813f17b2049c39e8134800b009423e803b0256000c0bf84bb004e0074011809f02e6007c8518ab7174a0dfc14b80050e7a005c17f8f57060216ac7c780d104b610c4004401782e60054001817f02f60744012847d0e2200ec014807b01d645a400b809d003611847574029804a11f40538003002a0c044e04005804e05cc00a874b024e44ac12f80e50009009e00a80011e8e04fc89580a701290096013802502e6007401d8003002a304c0be8013032a305c04f90a3174a007c0eb87a5229a453c5b0802f17b1009e012801d000600543b283fd088a00a4587817d032a009a014c44507fa0064013c8fd013d009600e8027028200fc01280310051004631092cf20e20ff4222889b00221242018c03b003a012c00c8021002a080c22e8a910f2e4e5c3108879259e41c46d481d50246226c065801123aa1dc40168b6117b20df41778322805b0ff44854029803a00ec04f8757031a306c1f78107021e08c401b4027803a00540e580258076304c61187650f1e00a4587400b802607040b18093027e002a00ec025004e009400e834b120a1fcc839802d08ba000c0be8015032a06441b7803b229e05dc0b58bf4805b0d2c48287f50f321fcc3ee907306de00ec001802502fa005400e8195006623e448689130dee025c083845d032616141cf8031005a2bdc03788ad229e06d45a68881173d00c6001817d002a06540ad803127b204548a78a88805b000c0be80150396065401d811b005a22b48a78ae7160e00be15389c2805b11740bd8191007602ba00ec033004a005400e834b004a24143f9803b000605f40c8804b005a020c9a7870f000605f40c8803b178611748d88691045e17b42c08031005e11da016c019069624143fa879906de344c47c89130dee00b457c4033804a0dbc1a580150406004c020828d00660c1c02280431a26244c5ea4045804a0054101801300820a34019830706de0d2c01d87bb190e42ac5e14041804a0d2c91287f503ae0094009801504060d2c0208043807642ac62e4041869648943fa879906de004c00a82031a26244c37b8bd5020e08c2019c0271a262b5a013c34b01662412012c025004e00ca01cca9f06062a8a019c033007e00941a5803b002a1d5c00c8d4d120a047c3fa87990072328c145805b18a22eec65b91b10d2237e42c98bef060204747ef86190ff6190436a8fe28073344c5994033804a0dbc1a58d4d0066006401c8d13129500e601d805b108a2eea019c34b120a1fcc8358d4d239e00ca013c34b1a9a344c013803386de00ec6288c8718cd009e1b7803b00320694013894b18a1009e1b7803b000e2cac6828af8804b0dbc1a589050fe600943848187027100961a589050ff2219c3fa879900763534012837f0382008c0b9836f18c6313c47c890d12261bdc59880971792041c1ad8301025e4f6414b82a11aba2b2c5c381ad0e1a186409b402580460d2c001801502f605fc0e88d4d120a1fcc8398025229e2ff2012c34b120a1fd401d8d4d06de22d43dd8c8716462aec5dd402380060054048401f80060054011401d8eae072a008c3a708620002007c04b071a1bc41428a31025e288a006c179233e29b2004d2551e81001e09589c4800b018c00a80b50af6000c2d6813f027a466417e817b0206007c23d86e50bd60d7a000c0390006005400780b50012001c00e8001001a012c075800503ca01a415584a90022308c599828906de0e5c1ab401180220cf46af4011802a2c3c1bd87df0512188436d4005802a00e400780b501ca012c00680070012000c04080050022048c03482770c3237644fe80651561004615584a915022b344c88aa8800b005431a80050ed6096454b899114ed003600a801d0072003c05a8cd7002a00e400780b501d6007401980150072003c2c0817b003202d4008800d004a009c0a084ff0d1a265a019c32d1379009e00a8003016a13d407280ac803b001c0048003002a00e400780b5002201ec0408987001a00940b38295227231f400c80eb003a08f43ab8303004e13d415d811900c1009e01c822e803b059c15c8c7d0b120afc91680a51f22092c31a8169230a16cc0478004800f002400180150072003c05a807b010200444c3800d004a1c440b18311061e0a5c04a837f0286001c14a9139057e31f4498826f230a1d84081847a800f005401c800f016a00340128003130e020400881630622))) (q (ReplayFast.packedGroup 3 0x1e002803b00960dbc0048007002600340078a6500921c7c2fa87e913fa0c1c519400f89fa003602580150012001c1018005002600ec00e400780120014025801b001a001c9e1817920e600643f9800f068e28c418388d713f5003e0258005001a001c0bc80190036002400781c11dfa2902007c00d27861eac44e90730fe6012c002800702f2006400d800914ea019c34786c51b16235c314861900724abc511400d803600140258a6b0032008c19e800c8013002400d800e8013002400787170eae01b2007c0050096002401d800f214a05e400c801d94c6004453a400f800a012c00487f30ff241ac433800f003e) (q (ReplayFast.packedGroup 2 0x27c947888520e61f740048445229e000451a83a7002d0026002804b000e00ac0054003800605fc004804b000e0014005c00b149a292425d80050076001c0258739148e111401340098096001c002803b148e000c00a817d032a027c45684451432000409783a702f2211c44290730fba453c0168c9f0115) (ReplayFast.packedGroup 1 0x2803b0096001c523800100222942000c0050076012c0038a47002a000c513802b032a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37376 : (runProg 6 (evenMask 217) (s37376,get4 s37376 0) p37376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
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
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h39 h56 h64 h72 h76 h79 h80 h88 h92 h96 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7769,(R u1 Z3 1)⟩,⟨(R u92 Z1030 92),Z5089,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 Z1905 109),Z5700,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,Z6683,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z186 72),Z3866,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u56 Z1205 56),Z5321,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2197,Z5994,Z2197,Z2197⟩,⟨(R u106 Z2982 106),Z6923,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4330,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1441 92),Z5448,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2329,Z6202,Z2329,Z2329⟩,⟨(R u92 Z3097 92),(R Z7187 u64 64),(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨Z830,(R Z4530 u96 96),Z830,Z830⟩,⟨(R u93 Z1594 93),Z5558,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6470 u88 88),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3366,(R (R Z7511 u64 64) u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3688,(R Z7793 u64 64),(R (R u65 Z34 65) u97 97)⟩,⟨Z1098,Z5112,Z1098,Z1098⟩,⟨(R u98 Z1962 98),(R Z5741 u96 96),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6752 u88 88),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R Z268 u8 8),Z3923,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1299 93),Z5357,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨Z3018,Z7009,Z3018,Z3018⟩⟩,⟨⟨(R Z506 u76 76),Z4381,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1477 29),Z5472,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),Z6278,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3195,(R Z7308 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z908,Z4577,Z908,Z908⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5597,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u113 Z2603 113),Z6576,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3458,Z7552,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3760,Z7819,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1140,Z5136,Z1140,Z1140⟩,⟨Z2030,Z5781,Z2030,Z2030⟩,⟨(R u56 Z2846 56),(R Z6817 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z290,Z4151,Z290,Z290⟩,⟨(R u92 Z1345 92),Z5387,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u12 Z2262 12),Z6086,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3044,Z7087,Z3044,Z3044⟩⟩,⟨⟨(R Z562 u76 76),Z4434,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),(R Z5510 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2481 80),Z6382,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3246,Z7363,Z3246,Z3246⟩⟩,⟨⟨Z960,Z4619,Z960,Z960⟩,⟨Z1823,Z5623,Z1823,Z1823⟩,⟨Z2652,Z6610,Z2652,Z2652⟩,⟨Z3506,(R Z7611 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z5162,Z1167,Z1167⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5855,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2934 113),Z6860,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4265,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u92 Z1388 92),Z5422,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6146,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7144 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4489,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1534 93),(R Z5533 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z6430,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,Z7390,Z3317,Z3317⟩⟩,⟨⟨Z990,Z4726,Z990,Z990⟩,⟨Z1850,(R Z5661 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z6644,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3574,(R (R Z7666 u64 64) u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,Z7773,(R u1 Z8 1)⟩,⟨Z1042,Z5093,Z1042,Z1042⟩,⟨Z1924,(R Z5711 u96 96),Z1924,Z1924⟩,⟨Z2779,Z6692,Z2779,Z2779⟩⟩,⟨⟨(R Z218 u13 13),Z3875,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u56 Z1214 56),Z5328,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2210 u47 47),Z6002,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u106 Z2986 106),Z6951,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u12 Z460 12),Z4346,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R u92 (R Z1460 u76 76) 92) u96 96),Z5453,(R (R u92 (R Z1460 u76 76) 92) u96 96),(R (R u92 (R Z1460 u76 76) 92) u96 96)⟩,⟨(R u45 Z2337 45),Z6218,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7233 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4542 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5576,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6478 u88 88),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3378,Z7535,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,Z7800,(R u1 Z38 1)⟩,⟨Z1106,Z5117,Z1106,Z1106⟩,⟨(R u98 Z1968 98),(R Z5746 u96 96),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u39 Z2807 39),(R Z6763 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z273 u8 8),Z4127,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1316,(R Z5367 u96 96),Z1316,Z1316⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨Z3029,Z7016,Z3029,Z3029⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4399,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1486 93),Z5479,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6292 u64 64),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3202,(R Z7319 u64 64),Z3202,Z3202⟩⟩,⟨⟨Z923,Z4583,Z923,Z923⟩,⟨(R u39 Z1770 39),(R Z5603 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2613 113),Z6584,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3464,(R Z7570 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,Z7825,(R u1 Z90 1)⟩,⟨(R Z1144 u88 88),(R Z5142 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5788,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 Z2853 56),(R Z6823 u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z298,Z4167,Z298,Z298⟩,⟨(R u92 Z1349 92),Z5405,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u106 Z2271 106),Z6094,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3048,Z7091,Z3048,Z3048⟩⟩,⟨⟨(R u12 Z569 12),Z4449,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1502 29),Z5516,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),(R Z6398 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3261,Z7373,Z3261,Z3261⟩⟩,⟨⟨Z969,Z4686,Z969,Z969⟩,⟨Z1827,Z5641,Z1827,Z1827⟩,⟨Z2669,Z6618,Z2669,Z2669⟩,⟨Z3533,Z7625,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,Z5180,Z1186,Z1186⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5867,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z2947,Z6864,Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4278,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u92 Z1392 92),Z5431,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2316 109),Z6156,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3083,(R Z7151 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u80 Z709 80),Z4495,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1553,(R Z5540 u96 96),Z1553,Z1553⟩,⟨Z2522,Z6438,Z2522,Z2522⟩,⟨Z3325,(R Z7489 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z996,Z5073,Z996,Z996⟩,⟨Z1854,Z5667,Z1854,Z1854⟩,⟨(R u113 Z2726 113),(R Z6652 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3591,(R (R Z7672 u64 64) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3660,Z7777,(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z5100,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1947 u34 34),(R Z5716 u96 96),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R Z2783 u120 120),(R Z6700 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z5334,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2215 u47 47),Z6010,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u106 Z2991 106),(R Z6974 u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u12 Z473 12),Z4358,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u96 96),(R Z5459 u96 96),(R (R u92 (R Z1465 u76 76) 92) u96 96),(R (R u92 (R Z1465 u76 76) 92) u96 96)⟩,⟨(R u109 Z2357 109),(R Z6246 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7264 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4547 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5584,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6486 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3434,Z7541,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,Z7804,(R u65 Z62 65)⟩,⟨Z1114,Z5125,Z1114,Z1114⟩,⟨(R u39 Z1984 39),Z5755,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2835 u120 120),Z6772,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z282,Z4135,Z282,Z282⟩,⟨(R Z1329 u28 28),(R Z5372 u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2247,Z6066,Z2247,Z2247⟩,⟨Z3033,Z7054,Z3033,Z3033⟩⟩,⟨⟨(R u15 Z525 15),Z4414,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1490 93),Z5497,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6356 u88 88),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3208,(R Z7334 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z931,Z4599,Z931,Z931⟩,⟨Z1801,Z5608,Z1801,Z1801⟩,⟨(R u113 Z2617 113),Z6594,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3489,(R Z7575 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,Z7835,(R u1 Z100 1)⟩,⟨Z1148,(R Z5147 u96 96),Z1148,Z1148⟩,⟨(R u56 Z2047 56),Z5806,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2862 56) u64 64),Z6850,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u39 Z316 39),Z4179,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1360,Z5410,Z1360,Z1360⟩,⟨(R u106 Z2280 106),Z6114,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3052,Z7099,Z3052,Z3052⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4459,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1506 29),(R Z5521 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z6414,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3296,Z7377,Z3296,Z3296⟩⟩,⟨⟨Z979,Z4698,Z979,Z979⟩,⟨Z1837,Z5650,Z1837,Z1837⟩,⟨(R Z2676 u120 120),(R Z6626 u64 64),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3542,(R Z7655 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1193,Z5186,Z1193,Z1193⟩,⟨(R u106 (R u98 Z2177 98) 106),Z5958,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z2961,Z6876,Z2961,Z2961⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4294,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u92 Z1396 92),Z5437,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u109 Z2320 109),(R Z6168 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u92 Z3088 92),(R Z7162 u64 64),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨Z722,Z4507,Z722,Z722⟩,⟨(R u29 Z1557 29),Z5546,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),(R Z6446 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3335,(R Z7503 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z1005,Z5078,Z1005,Z1005⟩,⟨(R u98 Z1858 98),Z5675,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2742,Z6660,Z2742,Z2742⟩,⟨Z3613,(R (R Z7677 u64 64) u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,Z7785,(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R Z5104 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1953,(R Z5723 u96 96),Z1953,Z1953⟩,⟨Z2787,Z6715,Z2787,Z2787⟩⟩,⟨⟨Z255,Z3883,Z255,Z255⟩,⟨(R u93 Z1286 93),(R Z5341 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,Z6018,Z2224,Z2224⟩,⟨Z3005,Z7001,Z3005,Z3005⟩⟩,⟨⟨(R u106 Z495 106),Z4367,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1472 29),Z5464,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6263,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R Z3180 u64 64),(R Z7277 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z904,Z4566,Z904,Z904⟩,⟨(R u98 Z1750 98),Z5589,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2589 49),Z6570,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3452,(R Z7545 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,Z7810,(R u65 Z66 65)⟩,⟨Z1121,Z5129,Z1121,Z1121⟩,⟨(R (R u39 Z1998 39) u47 47),Z5776,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R Z2839 u103 103),Z6798,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z286 72),Z4143,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u92 Z1335 92),Z5380,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u12 Z2251 12),Z6076,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3038,(R Z7067 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z558,Z4422,Z558,Z558⟩,⟨(R u93 Z1494 93),Z5502,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2477 80),Z6372,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7340 u88 88),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z936,Z4611,Z936,Z936⟩,⟨(R (R Z1814 u97 97) u103 103),Z5616,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u56 Z2645 56),Z6604,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3500,Z7605,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R Z7845 u64 64),(R u1 Z104 1)⟩,⟨Z1155,Z5155,Z1155,Z1155⟩,⟨Z2083,Z5814,Z2083,Z2083⟩,⟨Z2893,Z6856,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z329 72),Z4187,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1381 u28 28),Z5418,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2298 45),Z6134,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3066,(R (R Z7117 u64 64) u88 88),Z3066,Z3066⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4467,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z5527,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),Z6422,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3313 u96 96),(R Z7382 u64 64),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z985,Z4706,Z985,Z985⟩,⟨(R u98 Z1846 98),(R Z5654 u96 96),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2680 u120 120),Z6634,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3566,(R Z7661 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3858,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1198 u88 88),Z5314,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5978,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u106 Z2975 106),(R Z6905 u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4314,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,Z5442,Z1404,Z1404⟩,⟨(R u109 Z2324 109),(R Z6186 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u92 Z3093 92),(R Z7176 u88 88),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R Z4514 u96 96),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5553,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2550 113),(R Z6462 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3351,(R Z7507 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u92 Z1023 92),Z5085,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1864,Z5693,Z1864,Z1864⟩,⟨(R u56 Z2750 56),(R Z6672 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3617,(R Z7682 u88 88),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7770,(R u1 Z4 1)⟩,⟨Z1031,Z5090,Z1031,Z1031⟩,⟨(R u109 Z1906 109),Z5701,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R Z6686 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z191 u76 76),Z3868,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u56 Z1208 56),Z5322,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2198,Z5996,Z2198,Z2198⟩,⟨Z2983,Z6925,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z447 65),Z4331,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 Z1443 92),Z5449,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 Z2331 45),Z6210,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u92 Z3098 92),(R Z7203 u88 88),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4531 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5572,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2555 113),(R Z6472 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3372,Z7531,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z7797,Z35⟩,⟨Z1101,Z5113,Z1101,Z1101⟩,⟨(R u98 Z1963 98),(R Z5742 u96 96),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u56 Z2796 56),Z6755,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z269 u8 8),Z3935,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1304,Z5361,Z1304,Z1304⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨Z3023,Z7010,Z3023,Z3023⟩⟩,⟨⟨Z512,Z4386,Z512,Z512⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5475,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2411 109),Z6280,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3197,Z7312,Z3197,Z3197⟩⟩,⟨⟨Z920,Z4578,Z920,Z920⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z5598 u96 96),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u113 Z2604 113),Z6578,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,Z7553,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3761,Z7820,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1141,Z5137,Z1141,Z1141⟩,⟨(R u39 Z2032 39),Z5782,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2847 56),(R Z6820 u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z291,Z4154,Z291,Z291⟩,⟨(R u92 Z1346 92),Z5388,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R Z2263 u42 42),Z6088,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3045,Z7088,Z3045,Z3045⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4435,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1499 93),Z5511,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2482,Z6386,Z2482,Z2482⟩,⟨Z3258,Z7364,Z3258,Z3258⟩⟩,⟨⟨Z962,Z4675,Z962,Z962⟩,⟨Z1824,Z5624,Z1824,Z1824⟩,⟨Z2663,Z6612,Z2663,Z2663⟩,⟨Z3517,Z7612,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1171,Z5163,Z1171,Z1171⟩,⟨(R u109 Z2121 109),Z5860,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),Z6861,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4266,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u92 Z1389 92),Z5425,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2313 109),Z6148,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3079,Z7145,Z3079,Z3079⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4490,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),(R Z5536 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),Z6432,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,(R Z7391 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z992,Z4727,Z992,Z992⟩,⟨Z1851,(R Z5662 u96 96),Z1851,Z1851⟩,⟨(R u113 Z2713 113),Z6646,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3575,(R Z7667 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,Z7774,(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z5096,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,(R Z5712 u96 96),Z1940,Z1940⟩,⟨Z2780,Z6694,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1216 56),(R Z5329 u96 96),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2211 u47 47),Z6004,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u106 Z2988 106),Z6952,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u12 Z462 12),Z4347,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u96 96),(R Z5454 u96 96),(R (R u92 (R Z1462 u76 76) 92) u96 96),(R (R u92 (R Z1462 u76 76) 92) u96 96)⟩,⟨(R u45 Z2338 45),(R Z6232 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7237 u64 64) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4543 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5578,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2575,(R Z6480 u88 88),Z2575,Z2575⟩,⟨Z3405,(R Z7538 u64 64),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,Z7801,(R u1 Z40 1)⟩,⟨Z1107,Z5118,Z1107,Z1107⟩,⟨(R u98 Z1969 98),(R Z5750 u96 96),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2828,(R Z6767 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z275 72),Z4130,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1317,(R Z5368 u96 96),Z1317,Z1317⟩,⟨Z2240,Z6050,Z2240,Z2240⟩,⟨Z3030,Z7017,Z3030,Z3030⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4402,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1487 93),Z5480,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6350,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3205,(R Z7320 u88 88),Z3205,Z3205⟩⟩,⟨⟨Z926,Z4586,Z926,Z926⟩,⟨(R u39 Z1782 39),(R Z5605 u96 96),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2614 113),Z6586,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3465,(R Z7571 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R Z7826 u64 64),(R u1 Z91 1)⟩,⟨(R Z1145 u88 88),(R Z5143 u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5802,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 Z2856 56),(R (R Z6828 u64 64) u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z300,Z4170,Z300,Z300⟩,⟨Z1350,Z5406,Z1350,Z1350⟩,⟨Z2273,(R Z6098 u64 64),Z2273,Z2273⟩,⟨Z3049,Z7092,Z3049,Z3049⟩⟩,⟨⟨(R u12 Z574 12),Z4450,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1503 29),Z5518,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2494 49),(R Z6400 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3263,Z7374,Z3263,Z3263⟩⟩,⟨⟨Z970,Z4687,Z970,Z970⟩,⟨Z1828,Z5642,Z1828,Z1828⟩,⟨Z2670,Z6620,Z2670,Z2670⟩,⟨Z3536,(R Z7652 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,Z5181,Z1187,Z1187⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5868,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z2950,Z6865,Z2950,Z2950⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4279,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u92 Z1393 92),(R Z5432 u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2317 109),Z6158,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u92 Z3085 92),Z7152,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R u80 Z711 80),Z4502,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1554 29),(R Z5541 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),Z6440,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3327,Z7493,Z3327,Z3327⟩⟩,⟨⟨Z999,Z5074,Z999,Z999⟩,⟨(R u98 Z1855 98),Z5670,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2731,Z6654,Z2731,Z2731⟩,⟨Z3593,(R Z7673 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,Z7778,(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z5101,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,(R Z5719 u96 96),Z1948,Z1948⟩,⟨(R Z2784 u120 120),(R Z6708 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1261 29),Z5335,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2219,Z6012,Z2219,Z2219⟩,⟨Z2994,(R Z6975 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z476,Z4362,Z476,Z476⟩,⟨(R u29 Z1468 29),(R Z5461 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),(R Z6248 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7265,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z883,(R Z4550 u96 96),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5585,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6488 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3436,Z7542,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,Z7805,(R u65 Z63 65)⟩,⟨Z1117,Z5126,Z1117,Z1117⟩,⟨(R u39 Z1987 39),Z5758,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6775,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z283,Z4138,Z283,Z283⟩,⟨(R Z1330 u28 28),Z5376,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2248,Z6070,Z2248,Z2248⟩,⟨Z3034,Z7059,Z3034,Z3034⟩⟩,⟨⟨Z528,Z4415,Z528,Z528⟩,⟨(R u93 Z1491 93),Z5498,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2468 80),Z6366,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3209,(R Z7335 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z932,Z4602,Z932,Z932⟩,⟨Z1811,Z5611,Z1811,Z1811⟩,⟨Z2626,(R Z6598 u64 64),Z2626,Z2626⟩,⟨Z3491,(R (R Z7577 u64 64) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R Z7836 u64 64),(R u1 Z101 1)⟩,⟨Z1149,Z5151,Z1149,Z1149⟩,⟨(R u72 Z2069 72),Z5808,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6851,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u15 Z317 15),Z4182,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1374,Z5411,Z1374,Z1374⟩,⟨(R u106 Z2282 106),Z6118,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3054,Z7103,Z3054,Z3054⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4462,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1507 29),Z5522,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z6416,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3302,Z7378,Z3302,Z3302⟩⟩,⟨⟨Z980,Z4699,Z980,Z980⟩,⟨Z1838,Z5651,Z1838,Z1838⟩,⟨(R Z2677 u120 120),(R Z6628 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3543,(R Z7658 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3855,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1195 u88 88),Z5191,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2178 106),Z5962,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2964,(R Z6877 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z406,Z4302,Z406,Z406⟩,⟨Z1400,Z5438,Z1400,Z1400⟩,⟨(R u109 Z2321 109),Z6170,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3089,Z7165,Z3089,Z3089⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4510,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1564 29),Z5548,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),(R Z6448 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3337,(R Z7504 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z1008,Z5079,Z1008,Z1008⟩,⟨(R u98 Z1859 98),Z5677,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u56 Z2746 56),Z6662,(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3614,(R Z7678 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7786 u64 64),(R u65 Z28 65)⟩,⟨Z1091,Z5105,Z1091,Z1091⟩,⟨(R u98 Z1956 98),(R Z5724 u96 96),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6723,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z256,Z3884,Z256,Z256⟩,⟨(R u93 Z1287 93),Z5343,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,Z6022,Z2225,Z2225⟩,⟨Z3006,Z7002,Z3006,Z3006⟩⟩,⟨⟨Z502,Z4369,Z502,Z502⟩,⟨(R u29 Z1473 29),Z5467,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),Z6270,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3181 u64 64),Z7279,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z905,Z4567,Z905,Z905⟩,⟨(R u98 Z1751 98),Z5593,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2590 49),Z6571,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3454,Z7546,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R Z7811 u64 64),(R u65 Z67 65)⟩,⟨Z1127,Z5132,Z1127,Z1127⟩,⟨(R (R u39 Z1999 39) u47 47),Z5777,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u56 Z2841 56),(R Z6805 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4146 u96 96),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u92 Z1336 92),Z5381,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u12 Z2252 12),Z6078,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3041,Z7082,Z3041,Z3041⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4426 u96 96),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1495 93),Z5507,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2478,Z6374,Z2478,Z2478⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7341 u88 88),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z955,Z4614,Z955,Z955⟩,⟨(R Z1815 u97 97),Z5619,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u56 Z2646 56),Z6606,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3501,Z7606,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,Z7846,(R u65 Z115 65)⟩,⟨Z1158,Z5156,Z1158,Z1158⟩,⟨(R u45 Z2095 45),Z5815,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u49 Z2895 49),Z6857,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z332 72),Z4254,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1383 u28 28),Z5419,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2299 45),Z6138,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7137,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4470 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5529,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z6424,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7384,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z986,Z4707,Z986,Z986⟩,⟨(R u98 Z1847 98),(R Z5657 u96 96),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2681,Z6636,Z2681,Z2681⟩,⟨Z3569,(R Z7662 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3860,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1199 u88 88),(R Z5316 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2185 106),Z5980,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2976,Z6909,Z2976,Z2976⟩⟩,⟨⟨(R Z429 u13 13),Z4318,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1405,(R Z5443 u96 96),Z1405,Z1405⟩,⟨(R u109 Z2325 109),(R Z6188 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u92 Z3094 92),Z7180,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4515 u96 96),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5554,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6464 u88 88),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3352,(R Z7508 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u92 Z1024 92),Z5086,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1869,Z5695,Z1869,Z1869⟩,⟨Z2751,Z6676,Z2751,Z2751⟩,⟨Z3618,(R (R Z7684 u64 64) u88 88),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z7771,(R u1 Z6 1)⟩,⟨(R u92 Z1035 92),(R Z5091 u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u109 Z1917 109),Z5705,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2777,(R Z6688 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 Z1210 56),Z5325,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2199,Z5998,Z2199,Z2199⟩,⟨(R u106 Z2984 106),(R Z6931 u64 64),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z455,Z4334,Z455,Z455⟩,⟨(R u92 Z1448 92),Z5451,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2332 45),Z6212,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3099,Z7207,Z3099,Z3099⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4534 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5574,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6474 u88 88),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3373,Z7533,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,Z7798,(R u1 Z36 1)⟩,⟨Z1102,Z5115,Z1102,Z1102⟩,⟨Z1966,(R Z5744 u96 96),Z1966,Z1966⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6756,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z270 u8 8),Z3963,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1307,(R Z5363 u96 96),Z1307,Z1307⟩,⟨Z2237,Z6036,Z2237,Z2237⟩,⟨Z3026,Z7011,Z3026,Z3026⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4387,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1484 93),Z5476,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),(R Z6290 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3198,Z7313,Z3198,Z3198⟩⟩,⟨⟨Z921,Z4579,Z921,Z921⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5599 u96 96),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2605 113),Z6580,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,(R Z7556 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z7821,Z88⟩,⟨(R Z1142 u88 88),(R Z5138 u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5786,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 Z2850 56),(R Z6821 u88 88),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z292,Z4155,Z292,Z292⟩,⟨(R u92 Z1347 92),Z5389,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u106 Z2269 106),Z6090,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3046,Z7089,Z3046,Z3046⟩⟩,⟨⟨(R Z564 u79 79),Z4446,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1500,Z5512,Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z6390,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3259,(R Z7369 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z967,Z4682,Z967,Z967⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨Z2664,Z6614,Z2664,Z2664⟩,⟨Z3528,Z7618,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1172,Z5164,Z1172,Z1172⟩,⟨(R u109 Z2122 109),Z5861,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R Z6862 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4270 u96 96),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u92 Z1390 92),Z5426,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2314 109),Z6150,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3080,Z7146,Z3080,Z3080⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4491,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1536 93),(R Z5537 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2519 113),Z6434,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3319,(R Z7394 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z993,Z4730,Z993,Z993⟩,⟨Z1852,Z5663,Z1852,Z1852⟩,⟨(R u113 Z2714 113),Z6648,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3578,(R Z7668 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R Z7775 u64 64),(R u65 Z19 65)⟩,⟨(R u29 Z1050 29),Z5097,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1945 u34 34),(R Z5714 u96 96),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2781 u120 120),Z6696,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3877,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 Z1219 56),Z5330,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2212 u47 47),Z6006,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u106 Z2989 106),Z6956,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z465,Z4350,Z465,Z465⟩,⟨(R u92 (R Z1463 u76 76) 92),(R Z5455 u96 96),(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u45 Z2339 45),Z6238,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7257,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4545 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5579,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2577 49),(R Z6482 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3432,Z7539,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,(R Z7802 u64 64),(R u1 Z41 1)⟩,⟨Z1108,Z5122,Z1108,Z1108⟩,⟨Z1974,(R Z5751 u96 96),Z1974,Z1974⟩,⟨Z2831,Z6770,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z276 72),Z4131,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1327,(R Z5370 u96 96),Z1327,Z1327⟩,⟨Z2241,(R Z6054 u88 88),Z2241,Z2241⟩,⟨Z3031,(R Z7026 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u12 Z522 12),Z4403,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1488 93),Z5494,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6352,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3206,Z7324,Z3206,Z3206⟩⟩,⟨⟨Z927,Z4587,Z927,Z927⟩,⟨Z1789,(R Z5606 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6588,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3467,(R Z7572 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R Z7829 u64 64),(R u1 Z92 1)⟩,⟨Z1146,(R Z5145 u96 96),Z1146,Z1146⟩,⟨(R u56 Z2042 56),Z5804,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2859 56),Z6848,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u15 Z314 15),Z4171,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1353,Z5407,Z1353,Z1353⟩,⟨Z2274,(R Z6100 u64 64),Z2274,Z2274⟩,⟨Z3050,Z7093,Z3050,Z3050⟩⟩,⟨⟨(R u12 Z580 12),Z4451,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1504 29),Z5519,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2497 49),(R Z6402 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3291,Z7375,Z3291,Z3291⟩⟩,⟨⟨Z971,Z4690,Z971,Z971⟩,⟨Z1835,Z5645,Z1835,Z1835⟩,⟨Z2674,Z6622,Z2674,Z2674⟩,⟨Z3538,(R Z7653 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,Z5182,Z1191,Z1191⟩,⟨(R u106 (R u98 Z2173 98) 106),Z5872,(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,⟨Z2953,(R Z6868 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4290,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u92 Z1394 92),Z5433,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2318 109),Z6162,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3086,Z7154,Z3086,Z3086⟩⟩,⟨⟨(R u80 Z712 80),Z4503,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1555 29),Z5542,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),Z6442,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3331,Z7494,Z3331,Z3331⟩⟩,⟨⟨Z1001,Z5075,Z1001,Z1001⟩,⟨(R u98 Z1856 98),Z5671,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2734,Z6656,Z2734,Z2734⟩,⟨Z3594,(R Z7674 u88 88),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R Z7781 u64 64),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z5102,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1949 u34 34),(R Z5720 u96 96),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2785,(R Z6712 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨(R u29 Z1266 29),Z5337,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2222,Z6014,Z2222,Z2222⟩,⟨Z2999,(R Z6979 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z491,Z4363,Z491,Z491⟩,⟨(R u29 Z1469 29),(R Z5462 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6258,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7271 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z894,(R Z4551 u96 96),Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5586,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z6490 u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3439,Z7543,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R Z7807 u64 64),(R u65 Z64 65)⟩,⟨Z1118,(R Z5127 u96 96),Z1118,Z1118⟩,⟨(R u39 Z1990 39),Z5760,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6778 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z284 72),Z4139,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1331 u28 28),Z5377,(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u12 Z2249 12),Z6072,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3035,Z7060,Z3035,Z3035⟩⟩,⟨⟨(R u15 Z531 15),Z4418,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1492 93),Z5500,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2470 80),Z6368,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3211,(R Z7336 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z933,Z4603,Z933,Z933⟩,⟨(R (R Z1812 u97 97) u103 103),Z5614,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2628,(R Z6600 u64 64),Z2628,Z2628⟩,⟨Z3495,Z7597,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R Z7839 u64 64),(R u1 Z102 1)⟩,⟨Z1151,Z5152,Z1151,Z1151⟩,⟨(R u72 Z2071 72),Z5809,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6852,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4183,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1377,Z5415,Z1377,Z1377⟩,⟨Z2285,(R Z6122 u88 88),Z2285,Z2285⟩,⟨Z3055,(R Z7106 u64 64),Z3055,Z3055⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4463,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1508 29),Z5523,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z6418,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3311 u120 120),Z7379,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z981,Z4702,Z981,Z981⟩,⟨(R Z1839 u34 34),Z5652,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2678,Z6630,Z2678,Z2678⟩,⟨Z3563,(R (R Z7659 u64 64) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3856,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1196 u88 88),Z5192,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5966,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R Z2970 u42 42),(R Z6880 u64 64),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z4306,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,Z5440,Z1401,Z1401⟩,⟨(R u109 Z2322 109),Z6178,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u92 Z3091 92),Z7174,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4511,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5549,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2531 49),(R Z6458 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,(R Z7505 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u92 Z1017 92),Z5082,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u98 Z1860 98),Z5678,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u56 Z2748 56),Z6666,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3615,(R Z7680 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,Z7789,(R u65 Z29 65)⟩,⟨Z1095,Z5106,Z1095,Z1095⟩,⟨(R u98 Z1957 98),(R Z5738 u96 96),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6724,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z265,Z3885,Z265,Z265⟩,⟨(R u93 Z1292 93),Z5347,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2230,(R Z6026 u64 64),Z2230,Z2230⟩,⟨Z3009,Z7003,Z3009,Z3009⟩⟩,⟨⟨(R u106 Z503 106),(R Z4378 u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1474 29),Z5470,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2364 109),Z6272,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3182 u64 64),(R Z7282 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z906,Z4569,Z906,Z906⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5595,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u49 Z2591 49),Z6572,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3455,Z7547,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3758,(R Z7814 u64 64),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1128,Z5133,Z1128,Z1128⟩,⟨(R (R u39 Z2001 39) u47 47),Z5778,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u56 Z2843 56),(R Z6806 u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4147 u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1341,Z5384,Z1341,Z1341⟩,⟨(R u12 Z2260 12),Z6080,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3042,(R Z7083 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4430,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1496 93),Z5508,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2479 80),Z6378,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3242,(R (R Z7342 u64 64) u88 88),Z3242,Z3242⟩⟩,⟨⟨Z957,Z4615,Z957,Z957⟩,⟨(R (R Z1817 u97 97) u103 103),Z5620,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u56 Z2647 56),Z6607,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3503,Z7608,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R Z7848 u64 64),(R u65 Z116 65)⟩,⟨Z1160,Z5159,Z1160,Z1160⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5816,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2921 113),Z6858,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4255,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1384 u28 28),(R Z5420 u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2300 45),Z6140,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7138,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z671,(R Z4471 u96 96),Z671,Z671⟩,⟨(R u93 Z1532 93),Z5530,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z6426,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3315 u96 96) u120 120),Z7386,(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨Z988,Z4722,Z988,Z988⟩,⟨(R u98 Z1848 98),(R Z5658 u96 96),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2682 49),Z6638,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3570,(R Z7663 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3861,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1200,Z5317,Z1200,Z1200⟩,⟨Z2189,(R Z5982 u88 88),Z2189,Z2189⟩,⟨(R u106 Z2978 106),Z6910,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4326 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,Z5444,Z1406,Z1406⟩,⟨(R u109 Z2326 109),Z6198,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3095,Z7181,Z3095,Z3095⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4518 u96 96),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1590 93),Z5556,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),(R Z6466 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,(R Z7509 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z1025,Z5087,Z1025,Z1025⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5696,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2754,Z6678,Z2754,Z2754⟩,⟨Z3619,(R (R Z7686 u64 64) u88 88),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z7772,(R u1 Z7 1)⟩,⟨(R Z1038 u88 88),Z5092,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z5708 u96 96),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2778,Z6690,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z200 1),Z3874,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1212,Z5326,Z1212,Z1212⟩,⟨Z2209,Z6000,Z2209,Z2209⟩,⟨Z2985,Z6950,Z2985,Z2985⟩⟩,⟨⟨Z459,Z4335,Z459,Z459⟩,⟨(R u92 Z1454 92),Z5452,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 Z2333 45),Z6214,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3105,(R Z7231 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4535 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5575,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2557 113),(R Z6476 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3375,Z7534,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,Z7799,(R u1 Z37 1)⟩,⟨Z1105,(R Z5116 u96 96),Z1105,Z1105⟩,⟨(R u98 Z1967 98),(R Z5745 u96 96),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u39 Z2803 39),Z6760,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z271 u8 8),Z4126,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1315,(R Z5364 u96 96),Z1315,Z1315⟩,⟨Z2238,Z6038,Z2238,Z2238⟩,⟨Z3028,(R Z7015 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4398,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1485 93),Z5478,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R Z6291 u64 64),Z2435,Z2435⟩,⟨Z3199,Z7318,Z3199,Z3199⟩⟩,⟨⟨Z922,Z4582,Z922,Z922⟩,⟨Z1765,(R Z5602 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6582,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3463,Z7559,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R Z7822 u64 64),(R u1 Z89 1)⟩,⟨(R Z1143 u88 88),(R Z5139 u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z2035 39),Z5787,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2852 56),(R Z6822 u88 88),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z293,Z4166,Z293,Z293⟩,⟨(R u92 Z1348 92),Z5403,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u106 Z2270 106),Z6092,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3047,Z7090,Z3047,Z3047⟩⟩,⟨⟨(R u12 Z567 12),Z4447,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1501 29),Z5515,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z6394,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3260,Z7370,Z3260,Z3260⟩⟩,⟨⟨Z968,Z4683,Z968,Z968⟩,⟨Z1826,Z5640,Z1826,Z1826⟩,⟨Z2668,Z6616,Z2668,Z2668⟩,⟨Z3531,(R Z7622 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1173,Z5178,Z1173,Z1173⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5862,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z2946,Z6863,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z386 72),Z4274,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u92 Z1391 92),Z5429,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2315 109),Z6154,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u92 Z3082 92),Z7148,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u80 Z708 80),Z4494,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1552 u96 96),(R Z5539 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6436,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3320,(R Z7396 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z995,Z4731,Z995,Z995⟩,⟨Z1853,Z5666,Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R Z6650 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3589,(R Z7671 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,Z7776,(R u65 Z20 65)⟩,⟨Z1065,Z5099,Z1065,Z1065⟩,⟨(R Z1946 u34 34),(R Z5715 u96 96),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2782 u120 120),(R Z6698 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z5331,Z1254,Z1254⟩,⟨(R Z2214 u47 47),Z6008,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2990,(R Z6973 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z471 12),Z4351,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u96 96),(R Z5458 u96 96),(R (R u92 (R Z1464 u76 76) 92) u96 96),(R (R u92 (R Z1464 u76 76) 92) u96 96)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6242,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7261,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4546 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5580,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2578 49),(R Z6484 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3433,Z7540,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,Z7803,(R u1 Z43 1)⟩,⟨Z1111,Z5124,Z1111,Z1111⟩,⟨(R u39 Z1983 39),(R Z5752 u96 96),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6771,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z277 72),Z4134,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1328 u28 28),(R Z5371 u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2242,(R Z6056 u88 88),Z2242,Z2242⟩,⟨Z3032,Z7029,Z3032,Z3032⟩⟩,⟨⟨(R u15 Z524 15),Z4410,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1489 93),Z5496,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6354 u88 88),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3207,(R Z7331 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z928,Z4598,Z928,Z928⟩,⟨Z1799,(R Z5607 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z6592,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3488,(R Z7573 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3771,Z7833,(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),(R Z5146 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2044 56),Z5805,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6849,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4178,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1358,Z5409,Z1358,Z1358⟩,⟨(R u106 Z2279 106),Z6106,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3051,(R Z7094 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4458,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1505 29),Z5520,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2498 49),(R Z6404 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3293,(R Z7376 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z972,Z4691,Z972,Z972⟩,⟨Z1836,Z5646,Z1836,Z1836⟩,⟨(R Z2675 u120 120),Z6624,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3540,(R Z7654 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z3852,Z139,Z139⟩,⟨Z1192,Z5185,Z1192,Z1192⟩,⟨(R u106 (R u98 Z2176 98) 106),Z5954,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨Z2959,(R Z6873 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4291,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u92 Z1395 92),Z5434,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2319 109),(R Z6166 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u92 Z3087 92),(R Z7157 u64 64),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u80 Z713 80),Z4506,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5545,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2526 49),Z6444,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3333,(R Z7500 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z1002,Z5076,Z1002,Z1002⟩,⟨(R u98 Z1857 98),Z5674,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u56 Z2736 56),Z6658,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3595,(R Z7675 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,Z7783,(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z5103,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1950 u34 34),(R Z5722 u96 96),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2786 u120 120),Z6714,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨(R u93 Z1281 93),Z5339,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,Z6016,Z2223,Z2223⟩,⟨Z3004,(R (R Z6981 u64 64) u88 88),Z3004,Z3004⟩⟩,⟨⟨(R u106 Z492 106),Z4366,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1470 29),(R Z5463 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6262,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3158,Z7273,Z3158,Z3158⟩⟩,⟨⟨Z900,Z4555,Z900,Z900⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z5587 u96 96),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u49 Z2588 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3451,Z7544,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3739,Z7808,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1119,Z5128,Z1119,Z1119⟩,⟨(R u39 Z1996 39),Z5774,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6794 u88 88),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4142,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1333 u28 28),Z5379,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2250,Z6074,Z2250,Z2250⟩,⟨Z3037,Z7061,Z3037,Z3037⟩⟩,⟨⟨Z554,Z4419,Z554,Z554⟩,⟨(R u93 Z1493 93),Z5501,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2471 80),Z6370,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7337 u88 88),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z934,Z4610,Z934,Z934⟩,⟨(R (R Z1813 u97 97) u103 103),Z5615,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u56 Z2639 56),Z6602,(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3498,Z7599,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,Z7844,(R u1 Z103 1)⟩,⟨Z1154,Z5154,Z1154,Z1154⟩,⟨(R u72 Z2074 72),Z5810,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6855 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4186,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1380,Z5417,Z1380,Z1380⟩,⟨(R Z2293 u76 76),(R Z6124 u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3060,(R Z7110 u88 88),Z3060,Z3060⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4466,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),Z5526,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6420,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7381,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z984,Z4703,Z984,Z984⟩,⟨(R u98 Z1845 98),(R Z5653 u96 96),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2679 u120 120),Z6632,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3564,(R Z7660 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3857,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1197 u88 88),Z5313,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5974,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z2973,Z6901,Z2973,Z2973⟩⟩,⟨⟨(R u1 Z414 1),Z4310,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,Z5441,Z1403,Z1403⟩,⟨(R u109 Z2323 109),Z6184,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3092,Z7175,Z3092,Z3092⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z4513 u96 96),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1566 29),Z5550,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),(R Z6460 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3341,(R Z7506 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z1019,Z5083,Z1019,Z1019⟩,⟨Z1861,Z5679,Z1861,Z1861⟩,⟨(R u56 Z2749 56),Z6668,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3616,(R (R Z7681 u64 64) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3684,(R Z7790 u64 64),(R u65 Z31 65)⟩,⟨Z1096,Z5110,Z1096,Z1096⟩,⟨Z1960,(R Z5740 u96 96),Z1960,Z1960⟩,⟨(R u56 Z2794 56),Z6748,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z267,Z3886,Z267,Z267⟩,⟨(R u93 Z1293 93),Z5350,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2233,(R Z6028 u64 64),Z2233,Z2233⟩,⟨Z3015,Z7004,Z3015,Z3015⟩⟩,⟨⟨(R u106 Z504 106),(R Z4379 u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1476 29),Z5471,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2365 109),Z6274,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3183,Z7285,Z3183,Z3183⟩⟩,⟨⟨Z907,Z4571,Z907,Z907⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5596,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u113 Z2602 113),Z6574,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3456,(R Z7551 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,Z7818,(R u65 Z69 65)⟩,⟨Z1139,Z5135,Z1139,Z1139⟩,⟨(R (R u39 Z2003 39) u47 47),Z5780,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u56 Z2844 56),Z6810,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u72 Z289 72),Z4150,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u92 Z1344 92),Z5385,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u12 Z2261 12),Z6082,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3043,Z7086,Z3043,Z3043⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4431,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1497 93),Z5509,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2480 80),Z6380,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3245,Z7362,Z3245,Z3245⟩⟩,⟨⟨Z959,Z4618,Z959,Z959⟩,⟨Z1818,Z5622,Z1818,Z1818⟩,⟨Z2648,Z6608,Z2648,Z2648⟩,⟨Z3505,Z7610,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3801,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1165,Z5160,Z1165,Z1165⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5854,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2933 113),Z6859,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4258,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1385 u28 28),Z5421,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2306 45),Z6142,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7139,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4479,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),(R Z5532 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z6428,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7387 u64 64),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z989,Z4723,Z989,Z989⟩,⟨Z1849,(R Z5660 u96 96),Z1849,Z1849⟩,⟨Z2705,Z6640,Z2705,Z2705⟩,⟨Z3572,(R Z7664 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3864,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1203,Z5318,Z1203,Z1203⟩,⟨Z2191,(R Z5984 u88 88),Z2191,Z2191⟩,⟨Z2979,(R Z6920 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z440 65),Z4329,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5445,Z1412,Z1412⟩,⟨(R u109 Z2328 109),Z6200,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u92 Z3096 92),Z7184,(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u79 79) 80) u96 96),(R Z4519 u96 96),(R (R u80 (R (R Z826 u76 76) u79 79) 80) u96 96),(R (R u80 (R (R Z826 u76 76) u79 79) 80) u96 96)⟩,⟨(R u93 Z1592 93),Z5557,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),(R Z6468 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,(R Z7510 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u92 Z1029 92),Z5088,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5697,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2768,Z6680,Z2768,Z2768⟩,⟨Z3620,(R (R Z7687 u64 64) u88 88),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37376 ok37376)
