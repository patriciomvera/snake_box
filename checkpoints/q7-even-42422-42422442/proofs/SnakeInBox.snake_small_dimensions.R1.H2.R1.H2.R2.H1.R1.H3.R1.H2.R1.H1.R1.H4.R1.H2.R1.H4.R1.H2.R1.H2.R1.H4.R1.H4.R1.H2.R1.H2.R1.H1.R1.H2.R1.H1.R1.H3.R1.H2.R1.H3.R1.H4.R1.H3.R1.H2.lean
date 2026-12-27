import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s25143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870333050617872) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 7527091320773662916632) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 1130531060825522212) (lf 13758980235) (lf 13758980235)) (node (lf 7449960495) (lf 8707908145663846449220) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624270987) (lf 900827139535339566) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 8265060173910305767468) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400518164) (lf 1130538762238869612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986913385)) (node (node (lf 3556941829) (lf 1008918479804039244) (lf 3556941829) (lf 3556941829)) (node (lf 12416622745) (lf 1008905279020580916) (lf 12416622745) (lf 12416622745)) (node (lf 8389369941) (lf 1108015258624950280) (lf 8389369941) (lf 8389369941)) (lf 3277079)) (node (node (lf 12751913102) (lf 7379517363785671557136) (lf 12751913102) (lf 12751913102)) (node (lf 581699) (lf 1135023662652096590) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1071939182068629526) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 1335443) (lf 878301993096364056) (lf 1335443) (lf 1335443)) (node (lf 61026184060971) (lf 8855337958876459368472) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062962225558880396) (lf 140754334040102) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 9076897081329353392216) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918828891447050372) (lf 1080962877555081268) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025301) (lf 7527091332868290822190) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564352199) (lf 972858889278226440) (lf 14564352199) (lf 14564352199)) (lf 2056435)) (node (node (lf 10256632912558071889926) (lf 1008922877850550356) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1466539) (lf 7822320307239519846454) (lf 1466539) (lf 1466539)) (node (lf 141302345474265) (lf 8707754992490189996044) (lf 141302345474265) (lf 141302345474265)) (lf 3211559)) (node (node (lf 1351843) (lf 8855337954478412857360) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 138003205521416) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1153052357497307172) (lf 16040911015) (lf 16040911015)) (lf 3228009))) (node (node (node (lf 11074183301) (lf 1008889885857701912) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 9298239960631389061144) (lf 131404458746023) (lf 131404458746023)) (node (lf 7584096335) (lf 1130534360702631992) (lf 7584096335) (lf 7584096335)) (lf 16577896691)) (node (node (lf 1187857) (lf 918839882200670272) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 8855337970971087274030) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 1062940778772611080) (lf 5973385241) (lf 5973385241)) (lf 210014640652350)) (node (node (lf 1677910037) (lf 6715299469142098378768) (lf 1677910037) (lf 1677910037)) (node (lf 12953559213) (lf 918839882334961728) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 9002749779680795328532) (lf 1876131) (lf 1876131)) (lf 3375413)) (node (node (lf 8412526040113556504708) (lf 9298239956233342550032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1130538755796418572) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1108015258624950320) (lf 16040943819) (lf 16040943819)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 94568939372588) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446929) (lf 8264961094718503436332) (lf 62126769446929) (lf 62126769446929)) (node (lf 1745107) (lf 1130537660177088582) (lf 1745107) (lf 1745107)) (lf 139104664461525)) (node (node (lf 9731948684) (lf 918844288233209928) (lf 9731948684) (lf 9731948684)) (node (lf 35737953558581) (lf 8264961099116549947444) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 1098986069003108360) (lf 761939) (lf 761939)) (lf 3219847)) (node (node (lf 5973155865) (lf 8855211853688846254096) (lf 5973155865) (lf 5973155865)) (node (lf 12819292335) (lf 1008916274136858696) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 9002902902068126203924) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 15570616484) (lf 783709903281045528) (lf 15570616484) (lf 15570616484)) (node (lf 5973286921) (lf 1130538756333289492) (lf 5973286921) (lf 5973286921)) (node (lf 139104396091597) (lf 9076861034940148318264) (lf 139104396091597) (lf 139104396091597)) (lf 734170311808974864)))) (node (node (node (node (lf 1106053) (lf 1080953530431176720) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 8855256894083166552088) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167947789) (lf 1130538757407031332) (lf 5167947789) (lf 5167947789)) (node (lf 132507192090799) (lf 8560262136579375169606) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3020005381) (lf 1008901980485607470) (lf 3020005381) (lf 3020005381)) (node (lf 64325255864357) (lf 1080958476085739564) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 140754334629998) (lf 117112149942421) (lf 117112149942421)) (lf 7986815033)) (node (node (lf 99516071190661) (lf 1135019267223158860) (lf 99516071190661) (lf 99516071190661)) (node (lf 499755) (lf 8855446060660679245876) (lf 499755) (lf 499755)) (node (lf 1024093) (lf 140753863868424) (lf 1024093) (lf 1024093)) (lf 3440925)) (node (node (lf 12751913102) (lf 8855256889685120040976) (lf 12751913102) (lf 12751913102)) (node (lf 1630403) (lf 9298239993616737894484) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 8560181045397803286550) (lf 7047274535) (lf 7047274535)) (lf 3359067))) (node (node (node (lf 872488965) (lf 900803493190197272) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 8265060162915189489688) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 138003205521456) (lf 7449731143) (lf 7449731143)) (node (lf 7584194609) (lf 1153052362060709992) (lf 7584194609) (lf 7584194609))) (node (node (lf 43433863536651) (lf 900819985864613942) (lf 43433863536651) (lf 43433863536651)) (node (lf 9002857885867424759956) (lf 9297978763947629002798) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564253847) (lf 1098959680723648520) (lf 14564253847) (lf 14564253847)) (lf 1711436585662906428)) (node (node (lf 12282175639) (lf 1135023667417153620) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 8265060179407863906358) (lf 1548349) (lf 1548349)) (node (lf 17181712604) (lf 9076861010750892507148) (lf 17181712604) (lf 17181712604)) (lf 3326247)) (node (node (lf 1351717) (lf 8265060158517142978576) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 138005084798984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 7305793449980110340134) (lf 1908841) (lf 1908841)) (lf 3244397))) (node (node (node (lf 1105927) (lf 1134996726496591896) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 8264925065921484406828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583932489) (lf 1130512371275055172) (lf 7583932489) (lf 7583932489)) (lf 9224480056519836713138)) (node (node (lf 26939175854089) (lf 954868685058244672) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 8265060175009817395246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272277) (lf 130849266073608) (lf 15101272277) (lf 15101272277)) (lf 141304224686305)) (node (node (lf 1677910025) (lf 684626313432203280) (lf 1677910025) (lf 1677910025)) (node (lf 16980091053) (lf 9298077853035035983936) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 1062930883168043028) (lf 1892515) (lf 1892515)) (lf 3522869)) (node (node (lf 10847144907794593103878) (lf 7379472332187444281368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 1130531059349127182) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 140753461166128) (lf 68727060930637) (lf 68727060930637)) (lf 3416479))) (node (node (node (lf 13356032135) (lf 1008900885470511148) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 864785691690139692) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1130533263338471512) (lf 1744981) (lf 1744981)) (lf 1135041812513980596)) (node (node (lf 1204243) (lf 954873077803057219) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 7527136372163099492404) (lf 4362543159) (lf 4362543159)) (node (lf 1558297154291384394) (lf 1044943972181000200) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3514795)) (node (node (lf 119307280507029) (lf 7527055287578597376016) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592305) (lf 9298113886230101524552) (lf 4362592305) (lf 4362592305)) (node (lf 6778560549) (lf 9002983966861419020308) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 3154485291) (lf 9297942723055982067736) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 137998776008726) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127393965) (lf 1153056756886061112) (lf 139104127393965) (lf 139104127393965)) (lf 783715955024183312)))) (node (node (node (node (lf 1597573) (lf 774708756306296856) (lf 1597573) (lf 1597573)) (node (lf 846771849111306380) (lf 864774696573861912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 1130511269750145062) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796782) (lf 1153051260267364422) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95117487743109) (lf 1135002771931029550) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593337364) (lf 9298167914032467279916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 76969035268104) (lf 134704738771093) (lf 134704738771093)) (lf 7852466233)) (node (node (lf 954846693886673028) (lf 123151745400899) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1414164371881738282) (lf 7527136373262611120182) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 14832804045) (lf 1153002877862707212) (lf 14832804045) (lf 14832804045)) (lf 3244321)) (node (node (lf 532497) (lf 864770298527350800) (lf 532497) (lf 532497)) (node (lf 46734412161093) (lf 137998641561608) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 891802890870849572) (lf 7986798631) (lf 7986798631)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 918841536568459288) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 1008889885857792024) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 138005084799024) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419363565) (lf 9076897092324469669996) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731956875) (lf 954863182198366262) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 7822284274044454305838) (lf 1499191) (lf 1499191)) (node (lf 135254427451590) (lf 1044917583901540360) (lf 135254427451590) (lf 135254427451590)) (lf 141304224719069)) (node (node (lf 12282159251) (lf 1135030259721961539) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 8855446061760190873654) (lf 8389140541) (lf 8389140541)) (node (lf 827427) (lf 1153056753933271052) (lf 827427) (lf 827427)) (lf 3359023)) (node (node (lf 12148121765) (lf 1008885487811280912) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 1130494775330652172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257865) (lf 1153051258119880742) (lf 15638257865) (lf 15638257865)) (lf 3375473))) (node (node (node (lf 4764803079) (lf 810742501865848876) (lf 4764803079) (lf 4764803079)) (node (lf 26941189365777) (lf 7379508371979579588652) (lf 26941189365777) (lf 26941189365777)) (node (lf 7583932433) (lf 1130534361507938372) (lf 7583932433) (lf 7583932433)) (lf 68727329415221)) (node (node (lf 26939175837705) (lf 1008911876090257472) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669463) (lf 1008901980485697582) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272217) (lf 891813885987192840) (lf 15101272217) (lf 15101272217)) (lf 141304157569248)) (node (node (lf 1677893641) (lf 9297843639466133225488) (lf 1677893641) (lf 1677893641)) (node (lf 4362592303) (lf 1135012667535769664) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 8781478922788425629716) (lf 1990851) (lf 1990851)) (lf 3359035)) (node (node (lf 15503515783) (lf 8264916047727113371672) (lf 15503515783) (lf 15503515783)) (node (lf 48933166964745) (lf 137998641790996) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792233005) (lf 1153030368606601272) (lf 68726792233005) (lf 68726792233005)) (lf 3539325))) (node (node (node (lf 9740205143286557491204) (lf 1080971124496269356) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282405043) (lf 9298023798844391161900) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 140754334449752) (lf 64327403610181) (lf 64327403610181)) (lf 1135041811574325428)) (node (node (lf 14161191059) (lf 1080973874818842696) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 7527172400960118521908) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 1107994367903711240) (lf 1728715) (lf 1728715)) (lf 3211529)) (node (node (lf 118757524684948) (lf 7379508356586416799760) (lf 118757524684948) (lf 118757524684948)) (node (lf 141300197728441) (lf 1008918473160114252) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 9003074038853966594068) (lf 15638241445) (lf 15638241445)) (lf 3227975)) (node (node (lf 15772000427) (lf 7527082313574408159256) (lf 15772000427) (lf 15772000427)) (node (lf 118760746303684) (lf 1130533258909286422) (lf 118760746303684) (lf 118760746303684)) (node (lf 9298240007368015970476) (lf 8781541999571487998020) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 864770297789153296)))) (node (node (node (node (lf 1597575) (lf 810737553325326360) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 9298023787849274884120) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1130533259983028262) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 9003056061838852423768) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 954862087988478004) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573477) (lf 8264952088618760306734) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 81367081844744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693418338862694456)) (node (node (lf 954862087250813060) (lf 138549404860494) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056381) (lf 8855301946572114755638) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 1062926485121531916) (lf 794719) (lf 794719)) (lf 3227941)) (node (node (lf 1297089473536000016) (lf 9298023783451228373008) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 97926681115941660810297348) (lf 16844718088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 8707755005684329529380) (lf 15638257863) (lf 15638257863)) (lf 3309923))) (node (node (node (lf 4630814725) (lf 954852741401444376) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122137102) (lf 8855392002071987912728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302231057) (lf 1130512370469748792) (lf 5302231057) (lf 5302231057)) (node (lf 140753663541484) (lf 1153055660998295662) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745239183) (lf 1135007169977540662) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 7527172397661583638574) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1062939679260966920) (lf 1777753) (lf 1777753)) (lf 9445872513900345000124)) (node (node (lf 1237127) (lf 1135039060579942512) (lf 1237127) (lf 1237127)) (node (lf 499757) (lf 7822320312737077985344) (lf 499757) (lf 499757)) (node (lf 1892581) (lf 9076861011850404134926) (lf 1892581) (lf 1892581)) (lf 3211569)) (node (node (lf 15369412773) (lf 8855391997673941401616) (lf 15369412773) (lf 15369412773)) (node (lf 12027736542807803314182) (lf 1130531059214909452) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110461640) (lf 891820483057057840) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408249))) (node (node (node (lf 2617434119) (lf 900814488306475052) (lf 2617434119) (lf 2617434119)) (node (lf 62125695688721) (lf 7084369473998944649260) (lf 62125695688721) (lf 62125695688721)) (node (lf 7584096273) (lf 1130522267014070342) (lf 7584096273) (lf 7584096273)) (lf 7852433461)) (node (node (lf 139273) (lf 1135012670153392192) (lf 139273) (lf 139273)) (node (lf 9076653869361651925142) (lf 9298113871936450363438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307448473) (lf 972885277557686280) (lf 119311307448473) (lf 119311307448473)) (lf 141303352131776)) (node (node (lf 48929945329673) (lf 7527046280379342618640) (lf 48929945329673) (lf 48929945329673)) (node (lf 516143) (lf 8855446067257749012544) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 8707745989688981749780) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 15637880999) (lf 6715398552731947221016) (lf 15637880999) (lf 15637880999)) (node (lf 4899512329) (lf 1130531059751780372) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873101) (lf 9076770962947600744504) (lf 132507057873101) (lf 132507057873101)) (lf 3441023))) (node (node (node (lf 1006739467) (lf 878301994572759086) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 8855337969871575646252) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 1130538761970434152) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 974951)) (node (node (lf 1220629) (lf 112163272900684) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 7822338320538517733428) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 1071975465952673800) (lf 1810525) (lf 1810525)) (lf 3326217)) (node (node (lf 172045) (lf 8264952072126085890064) (lf 172045) (lf 172045)) (node (lf 140750441922748) (lf 8855392030659290234956) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 9076870022348193775636) (lf 16443547845) (lf 16443547845)) (lf 3359055)) (node (node (lf 24741897609229) (lf 8855247886883911794712) (lf 24741897609229) (lf 24741897609229)) (node (lf 127557845983428) (lf 137999715532836) (lf 127557845983428) (lf 127557845983428)) (node (lf 7584211047) (lf 8560262135479863541828) (lf 7584211047) (lf 7584211047)) (lf 89619861979152))))) (node (node (node (node (node (lf 90117) (lf 1008895936393117712) (lf 90117) (lf 90117)) (node (lf 90671650296583557193433100) (lf 819738700300075032) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1053954476615417994) (lf 1130533259848810532) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927727) (lf 9076861041537218084932) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 95668451000366) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 8855355984270085161004) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307530437) (lf 140754334613612) (lf 119311307530437) (lf 119311307530437)) (lf 7986913369)) (node (node (lf 5704687637) (lf 1080976071694614604) (lf 5704687637) (lf 5704687637)) (node (lf 12953526425) (lf 1080962874132250676) (lf 12953526425) (lf 12953526425)) (node (lf 761941) (lf 1099009158747635720) (lf 761941) (lf 761941)) (lf 3424537)) (node (node (lf 1228942) (lf 7527091316375616405520) (lf 1228942) (lf 1228942)) (node (lf 614467) (lf 1080987063388209230) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 140747555078166) (lf 7449944167) (lf 7449944167)) (lf 3375445))) (node (node (node (lf 1597587) (lf 864780748853870616) (lf 1597587) (lf 1597587)) (node (lf 34637904994343) (lf 9298059816646293913624) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062970472097464460) (lf 138001057775664) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584210993) (lf 8781713156148537688168) (lf 7584210993) (lf 7584210993))) (node (node (lf 918828891648401540) (lf 1135006073083625524) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322458773) (lf 819750794927980590) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577667283) (lf 1044916484389896200) (lf 16577667283) (lf 16577667283)) (lf 2056427)) (node (node (lf 10268893331) (lf 1080980466318344259) (lf 10268893331) (lf 10268893331)) (node (lf 2056371) (lf 8265042165009354391606) (lf 2056371) (lf 2056371)) (node (lf 140752589652184) (lf 9076689873965052117004) (lf 140752589652184) (lf 140752589652184)) (lf 3227943)) (node (node (lf 1368227) (lf 9298059812248247402512) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 138004279394312) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781959) (lf 1153055656032239652) (lf 16577781959) (lf 16577781959)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 1008913529116033048) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 7084333445201925619756) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510206993) (lf 1130537659237564472) (lf 6510206993) (lf 6510206993)) (lf 16443662547)) (node (node (lf 9346855575561) (lf 105564055650368) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 9298059828740921819182) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288969) (lf 107756703318024) (lf 6510288969) (lf 6510288969)) (lf 210014640521278)) (node (node (lf 13745439023113) (lf 7084234350616960499728) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980123837) (lf 7822338327135587500096) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 1153011674492731412) (lf 1925351) (lf 1925351)) (lf 3391797)) (node (node (lf 1368103) (lf 6420241640352802766872) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1130493675953225742) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 140753326932016) (lf 1941613) (lf 1941613)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 107213927071788) (lf 13355835527) (lf 13355835527)) (node (lf 11216124826914795126800) (lf 9297978762848117375020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 1130538759688732742) (lf 14295916691) (lf 14295916691)) (lf 139104664461493)) (node (node (lf 9731948684) (lf 109962102161480) (lf 9731948684) (lf 9731948684)) (node (lf 31339772813337) (lf 8855256909476329340980) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 1107993268392067080) (lf 778323) (lf 778323)) (lf 3350935)) (node (node (lf 48932092846089) (lf 9297933711458680799248) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 1080973869248528456) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 1153030366190682132) (lf 7315693605) (lf 7315693605)) (lf 3178821)) (node (node (lf 15570763942) (lf 7822203197156533583896) (lf 15570763942) (lf 15570763942)) (node (lf 7047028745) (lf 140754333892628) (lf 7047028745) (lf 7047028745)) (node (lf 139104396091565) (lf 9076870042139403075640) (lf 139104396091565) (lf 139104396091565)) (lf 878285499884830736)))) (node (node (node (node (lf 1138821) (lf 1134996725959720976) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 9297978751853001097240) (lf 103915460010125) (lf 103915460010125)) (node (lf 7315496973) (lf 140754334023716) (lf 7315496973) (lf 7315496973)) (node (lf 132507192058031) (lf 8707836089169320017990) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5167751181) (lf 1008913530592428078) (lf 5167751181) (lf 5167751181)) (node (lf 64324987297813) (lf 1135001672419491884) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510599237781) (lf 1130538762775740532) (lf 121510599237781) (lf 121510599237781)) (lf 7986683961)) (node (node (lf 117108257235077) (lf 1135019264605519939) (lf 117108257235077) (lf 117108257235077)) (node (lf 516147) (lf 9298167918430513791028) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 140753998102536) (lf 15101305045) (lf 15101305045)) (lf 3490077)) (node (node (lf 204817) (lf 9297978747454954586128) (lf 204817) (lf 204817)) (node (lf 1663171) (lf 9298240000213807661152) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 8707908120375079010326) (lf 7449927751) (lf 7449927751)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 900827138058944536) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 8855355973274968883224) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302181903) (lf 138004279394352) (lf 5302181903) (lf 5302181903)) (node (lf 7584161841) (lf 9076897090125446414440) (lf 7584161841) (lf 7584161841))) (node (node (lf 9961448974183116652550) (lf 900827140072210486) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002839869819446395028) (lf 7379562416274619760686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577667223) (lf 1107966880112607240) (lf 16577667223) (lf 16577667223)) (lf 1711436585126035516)) (node (node (lf 1253527) (lf 1080987066810892384) (lf 1253527) (lf 1253527)) (node (lf 4362575925) (lf 8855355989767643299894) (lf 4362575925) (lf 4362575925)) (node (lf 17181712600) (lf 1153051256375050252) (lf 17181712600) (lf 17181712600)) (lf 3375405)) (node (node (lf 10773348927599370608674) (lf 8855355968876922372112) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7822338331541218279556) (lf 138005219033096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584161865) (lf 8707745999584586399782) (lf 7584161865) (lf 7584161865)) (lf 3162479))) (node (node (node (lf 1006706695) (lf 1134990677303123992) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260750) (lf 8855220876281263800364) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5167980561) (lf 1130522266879852612) (lf 5167980561) (lf 5167980561)) (lf 2007157)) (node (node (lf 1140973577) (lf 954868679756505152) (lf 1140973577) (lf 1140973577)) (node (lf 105015777091751) (lf 8855355985369596788782) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 134148203610120) (lf 14564368585) (lf 14564368585)) (lf 141304224686273)) (node (node (lf 3825410071) (lf 7822104113566684741648) (lf 3825410071) (lf 3825410071)) (node (lf 1135012671898681516) (lf 954868679756595264) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990891) (lf 1098959680723877908) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 10847144912192639614982) (lf 7527046284777389129752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5973286983) (lf 1130485979774369812) (lf 5973286983) (lf 5973286983)) (node (lf 68727060930605) (lf 140753863868464) (lf 68727060930605) (lf 68727060930605)) (lf 3441021))) (node (node (node (lf 9739988966106397196292) (lf 1008900880973979692) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3691421747) (lf 7822284272944942678060) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 1130534362850115672) (lf 48933972369429) (lf 48933972369429)) (lf 1135041812513849524)) (node (node (lf 1543675923) (lf 954873085252239432) (lf 1543675923) (lf 1543675923)) (node (lf 3825655833) (lf 864790089736650804) (lf 3825655833) (lf 3825655833)) (node (lf 1810643) (lf 1062958370958917640) (lf 1810643) (lf 1810643)) (lf 3547567)) (node (node (lf 119309428007063) (lf 8264925050528321617936) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575921) (lf 8855446071655795523656) (lf 4362575921) (lf 4362575921)) (node (lf 15906709733) (lf 9076770943156391444500) (lf 15906709733) (lf 15906709733)) (lf 3342661)) (node (node (lf 7181033515) (lf 6715425574329711493144) (lf 7181033515) (lf 7181033515)) (node (lf 128107668906183) (lf 1130511268676403222) (lf 128107668906183) (lf 128107668906183)) (node (lf 9298240007368016167116) (lf 7969885260326791331908) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 819744752043212816)))) (node (node (node (node (lf 1138823) (lf 878296495538143256) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674276) (lf 7822284261949826400280) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871693) (lf 1130512369261789222) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268718) (lf 9076870049835984470086) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 112709673787525) (lf 819754099167117364) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025196665124454420) (lf 7084360467899201519662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007206597) (lf 1062926485121237000) (lf 134705007206597) (lf 134705007206597)) (lf 7047159865)) (node (node (lf 954862087250813074) (lf 123158389325902) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564861) (lf 864791189248278582) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 7305649320498383061004) (lf 16980353237) (lf 16980353237)) (lf 3277089)) (node (node (lf 794641) (lf 7822284257551779889168) (lf 794641) (lf 794641)) (node (lf 97926681115943860034904130) (lf 137998775795720) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 1098968476816900132) (lf 6912794663) (lf 6912794663)) (lf 3162467))) (node (node (node (lf 4630618117) (lf 89620398850072) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169894) (lf 1080947480969461784) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302231113) (lf 138005219033136) (lf 5302231113) (lf 5302231113)) (node (lf 141303419363561) (lf 1153055660864077932) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96216999387275) (lf 1008906383028650038) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772796967) (lf 8265006131814288850990) (lf 31339772796967) (lf 31339772796967)) (node (lf 118761350283414) (lf 1062931982679457800) (lf 118761350283414) (lf 118761350283414)) (lf 141304224719037)) (node (node (lf 1237139) (lf 1135030264486920288) (lf 1237139) (lf 1237139)) (node (lf 4094074925) (lf 9298167919530025418806) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 1153012773601722382) (lf 876647) (lf 876647)) (lf 3408175)) (node (node (lf 11611185285) (lf 1080943082922950672) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 1130504670935449612) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 9076870032243798425638) (lf 16175145189) (lf 16175145189)) (lf 3482023))) (node (node (node (lf 1543626759) (lf 819749701120606252) (lf 1543626759) (lf 1543626759)) (node (lf 62125695688749) (lf 7527082324569524437036) (lf 62125695688749) (lf 62125695688749)) (node (lf 7584096329) (lf 1130537660042870852) (lf 7584096329) (lf 7584096329)) (lf 8389566549)) (node (node (lf 1140957193) (lf 1008913531800387648) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 1080959575597367342) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564270233) (lf 972878680487821320) (lf 14564270233) (lf 14564270233)) (lf 141304157569216)) (node (node (lf 3825410069) (lf 6420241635954756255760) (lf 3825410069) (lf 3825410069)) (node (lf 532543) (lf 8265096213702441074752) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 9002839851673342902292) (lf 1990819) (lf 1990819)) (lf 3391803)) (node (node (lf 8486322024707295297670) (lf 8855211858086892765208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 1130511268542185492) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623630630988) (lf 8560262128882793775160) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3359103))) (node (node (node (lf 9740205143287027277830) (lf 1135001675037114412) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148170899) (lf 7527172396562072010796) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1130533264412213352) (lf 48933972254741) (lf 48933972254741)) (lf 2023543)) (node (node (lf 12013723795) (lf 1135017065582231619) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 7822320306140008218676) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 140750776483848) (lf 2056403) (lf 2056403)) (lf 3227913)) (node (node (lf 972878684850667668) (lf 7527082309176361648144) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115624304824) (lf 1080976068271784012) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 9076861015148939018260) (lf 16443613413) (lf 16443613413)) (lf 3293511)) (node (node (lf 8633859947400709554314) (lf 810731501045317656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127556839325892) (lf 1130537656955863062) (lf 127556839325892) (lf 127556839325892)) (node (lf 9298226494919463764140) (lf 9002902928456405270596) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 878307490117713936)))) (node (node (node (node (lf 1204363) (lf 878300893584719896) (lf 1204363) (lf 1204363)) (node (lf 1062952877763625100) (lf 900803493592891416) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629901) (lf 1130534359494672422) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211053) (lf 9076843038133824847960) (lf 7584211053) (lf 7584211053))) (node (node (lf 918813498284261508) (lf 954870335466537012) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447573) (lf 8855247898978539700270) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 828743699054886920) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1693418338057388088)) (node (node (lf 1237015) (lf 138546787237955) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 9298023804341949300790) (lf 1564851) (lf 1564851)) (node (lf 778319) (lf 140746883989516) (lf 778319) (lf 778319)) (lf 3309861)) (node (node (lf 303139) (lf 900799095546380304) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 138001057775624) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 8707908128071660404772) (lf 15638257831) (lf 15638257831)) (lf 3342691))) (node (node (node (lf 10000375941) (lf 954846689523949592) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943849737030778894) (lf 9298113859841822457880) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510207049) (lf 1130522266074546232) (lf 6510207049) (lf 6510207049)) (node (lf 140753663541480) (lf 1153056760509939822) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222795) (lf 900825483422752832) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 900815588220796974) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288981) (lf 1071946878649925640) (lf 6510288981) (lf 6510288981)) (lf 9445872513899808129212)) (node (node (lf 1499287) (lf 6346364587667236257808) (lf 1499287) (lf 1499287)) (node (lf 8389107757) (lf 8265042170506912530496) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 1153052356020912142) (lf 1925349) (lf 1925349)) (lf 3244337)) (node (node (lf 15369281669) (lf 9298113855443775946768) (lf 15369281669) (lf 15369281669)) (node (lf 12027736546106338197510) (lf 1130533258238197772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 1071964470836232240) (lf 7449976939) (lf 7449976939)) (lf 3424633))) (node (node (node (lf 4764917767) (lf 900827139401121836) (lf 4764917767) (lf 4764917767)) (node (lf 35737416605713) (lf 7379517379178834346028) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716463577138528272) (lf 1130531063107223622) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 68727329169461)) (node (node (lf 3288473609) (lf 1135012667535679552) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 8855446057362144362542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622395033) (lf 1044942872669356040) (lf 123709622395033) (lf 123709622395033)) (lf 1157563658807279808)) (node (node (lf 48932092846101) (lf 774698305979777040) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575607) (lf 9298167925027583557696) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 9002893894868871446548) (lf 7852597349) (lf 7852597349)) (lf 3375425)) (node (node (lf 15637880997) (lf 7084333434206809341976) (lf 15637880997) (lf 15637880997)) (node (lf 48933166948361) (lf 1130533258775068692) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639725) (lf 1153040264211398712) (lf 139104127639725) (lf 139104127639725)) (lf 3473791))) (node (node (node (lf 9597722763) (lf 864786796906020910) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 9298059827641410191404) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 140754334580840) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 974903)) (node (node (lf 3556974613) (lf 954875276826345539) (lf 3556974613) (lf 3556974613)) (node (lf 12416639129) (lf 8265060178308352278580) (lf 12416639129) (lf 12416639129)) (node (lf 8389402717) (lf 1062977062656868360) (lf 8389402717) (lf 8389402717)) (lf 3162383)) (node (node (lf 761869) (lf 8855247882485865283600) (lf 761869) (lf 761869)) (node (lf 140750441922744) (lf 8855446073854818779212) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 1153052356423565332) (lf 16443547813) (lf 16443547813)) (lf 3408207)) (node (node (lf 26941055082509) (lf 9297969744653746339864) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1130511269615927332) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 8707836088069808390212) (lf 7584211023) (lf 7584211023)) (lf 79170072240144))))) (node (node (node (node (node (lf 155659) (lf 1008885487811190800) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651620) (lf 7822239225953552613400) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 1130534359360454692) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 1153051260133146692) (lf 7449731119) (lf 7449731119))) (node (node (lf 3020038157) (lf 954858784151855150) (lf 3020038157) (lf 3020038157)) (node (lf 29140480991253) (lf 9298077842039919706156) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 1130537662861443182) (lf 119311307530389) (lf 119311307530389)) (lf 7986913337)) (node (node (lf 99516071190675) (lf 1080976068271767619) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845495992472) (lf 8265096207105371308084) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369933) (lf 1108016358136594440) (lf 8389369933) (lf 8389369933)) (lf 3375389)) (node (node (lf 1556630) (lf 819734302253563920) (lf 1556630) (lf 1556630)) (node (lf 680003) (lf 1135030259721961550) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 7305793441184017317910) (lf 7986815079) (lf 7986815079)) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 864774695835664408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 918817892102406168) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 138001863180336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194665) (lf 9003074085033454960744) (lf 7584194665) (lf 7584194665))) (node (node (lf 1171471) (lf 1135014320561684532) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 8264961095818015064110) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564352151) (lf 1062930883167813640) (lf 14564352151) (lf 14564352151)) (lf 2072701)) (node (node (lf 10268893331) (lf 1135023665269669972) (lf 10268893331) (lf 10268893331)) (node (lf 2056363) (lf 8855337975369133785142) (lf 2056363) (lf 2056363)) (node (lf 15101296856) (lf 8707908114877520871436) (lf 15101296856) (lf 15101296856)) (lf 3260711)) (node (node (lf 1400995) (lf 918813494055895056) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 138004547862536) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 1098969576328527910) (lf 16577781927) (lf 16577781927)) (lf 3342697))) (node (node (node (lf 13221798021) (lf 1080953530968047640) (lf 13221798021) (lf 13221798021)) (node (lf 131404458745999) (lf 7379481350381815316524) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583948817) (lf 1130538758749208632) (lf 7583948817) (lf 7583948817)) (lf 16443662515)) (node (node (lf 1140973581) (lf 105558351306816) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 918829986730311726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 108856349163528) (lf 6510288921) (lf 6510288921)) (lf 210014103650366)) (node (node (lf 31337759301653) (lf 7379382255796850196496) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 8265060184905422045248) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 9002758786880050085908) (lf 1990887) (lf 1990887)) (lf 3424565)) (node (node (lf 56628540203047) (lf 6715389545532692463640) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 1130504671069667342) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792478797) (lf 1099009158747635760) (lf 68726792478797) (lf 68726792478797)) (lf 3375485))) (node (node (node (lf 11208417415) (lf 954857684640227372) (lf 11208417415) (lf 11208417415)) (node (lf 11216124835161333678096) (lf 7379562415175108132908) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1990867) (lf 140754334302278) (lf 1990867) (lf 1990867)) (lf 139104664330421)) (node (node (lf 1187982) (lf 109956397858883) (lf 1187982) (lf 1187982)) (node (lf 3825655861) (lf 9297978767246163886132) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 140750642249736) (lf 778315) (lf 778315)) (lf 3449251)) (node (node (lf 84628054252196339615170568) (lf 6641611572038928285712) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564847) (lf 8265096218100487585864) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 8560262109091584475156) (lf 7852564549) (lf 7852564549)) (lf 3195205)) (node (node (lf 15570763940) (lf 8264925054926368129048) (lf 15570763940) (lf 15570763940)) (node (lf 57730333745161) (lf 1130493676490096662) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057627309) (lf 1153052358839484472) (lf 132507057627309) (lf 132507057627309)) (lf 774708755769425936)))) (node (node (node (node (lf 1204357) (lf 1134986279256612880) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 7379562404179991855128) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 137999849750566) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131957436268774) (lf 8707908146763358076998) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 95117487743115) (lf 1080959579020197934) (lf 95117487743115) (lf 95117487743115)) (node (lf 93089501971846011145191444) (lf 8265096202707324796972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771141) (lf 140754334679156) (lf 134704738771141) (lf 134704738771141)) (lf 7852597337)) (node (node (lf 117110136316053) (lf 1135019269370642508) (lf 117110136316053) (lf 117110136316053)) (node (lf 516139) (lf 9298239976024551850036) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 639588116121894924) (lf 15101305037) (lf 15101305037)) (lf 3522845)) (node (node (lf 532505) (lf 7379562399781945344016) (lf 532505) (lf 532505)) (node (lf 1728707) (lf 137998104625160) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 9076861016248450646038) (lf 7449927719) (lf 7449927719)) (lf 3490139))) (node (node (node (lf 2483101701) (lf 918823944382414872) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 9298077831044803428376) (lf 61026049810471) (lf 61026049810471)) (node (lf 7449731087) (lf 138004547862576) (lf 7449731087) (lf 7449731087)) (node (lf 13577312605488510992432) (lf 9076870070726705397868) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961593089371192508422) (lf 100066497511478) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002857884217955877012) (lf 7527136368864564609070) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14161600663) (lf 882787994900283400) (lf 14161600663) (lf 14161600663)) (lf 14020088509751603462204)) (node (node (lf 10268893319) (lf 1080987068958376032) (lf 10268893319) (lf 10268893319)) (node (lf 4362575917) (lf 1008906378532208694) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 1153052355886694412) (lf 843877) (lf 843877)) (lf 3391789)) (node (node (lf 10773348923200854310916) (lf 9298077826646756917264) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412634141899923931268) (lf 17181925384) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 8707908129171172032550) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3285391))) (node (node (node (lf 1543577607) (lf 1135014318682636312) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 6715425585324827770924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096333) (lf 1130531062973005892) (lf 7584096333) (lf 7584096333)) (lf 7852679253)) (node (node (lf 139279) (lf 954870336271843392) (lf 139279) (lf 139279)) (node (lf 101717107859607) (lf 9298077843139431333934) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368537) (lf 17180262408) (lf 14564368537) (lf 14564368537)) (lf 141304224555201)) (node (node (lf 31337759301641) (lf 8264825971336519286800) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 1008911876090347584) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 140747420860436) (lf 1925315) (lf 1925315)) (lf 3408183)) (node (node (lf 12282355879) (lf 774702704026288152) (lf 12282355879) (lf 12282355879)) (node (lf 7047028807) (lf 1130493676355878932) (lf 7047028807) (lf 7047028807)) (node (lf 62129722466349) (lf 140753998102576) (lf 62129722466349) (lf 62129722466349)) (lf 3473789))) (node (node (node (lf 79791760533807327459983364) (lf 1008913530458210348) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3557187603) (lf 8265006130714777223212) (lf 3557187603) (lf 3557187603)) (node (lf 64327135158341) (lf 1130537661385048152) (lf 64327135158341) (lf 64327135158341)) (lf 1103514964915290292)) (node (node (lf 10134659219) (lf 1008916280780783688) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 8265006135112823734324) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 1071965570347876360) (lf 1810635) (lf 1810635)) (lf 3383707)) (node (node (lf 119309428007061) (lf 6715425569931664982032) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543153) (lf 9298167929425630068808) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 8707908119275567382548) (lf 16443580645) (lf 16443580645)) (lf 3162439)) (node (node (lf 11745468587) (lf 7084360455804573614104) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 1130512368188047382) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298240007368016167084) (lf 8560181070686570725444) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 864770297587589136)))) (node (node (node (node (lf 1204359) (lf 783715955561054232) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 8265006119719660945432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 1130522264866586662) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957436235950) (lf 1153055658313941062) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112711552868493) (lf 864790095440904244) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 7527082325669036064814) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330671253) (lf 78068546912264) (lf 121510330671253) (lf 121510330671253)) (lf 1693418338862825560)) (node (node (lf 7822230218758660702340) (lf 131952334995534) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548467) (lf 7822284278442500816950) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 8707601870102859120652) (lf 16980353229) (lf 16980353229)) (lf 3178789)) (node (node (lf 794689) (lf 8265006115321614434320) (lf 794689) (lf 794689)) (node (lf 97926090784102505085681668) (lf 137999715434504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 140748494602276) (lf 16040927463) (lf 16040927463)) (lf 3195235))) (node (node (node (lf 2483200005) (lf 83568118751256) (lf 2483200005) (lf 2483200005)) (node (lf 91277957880799342247591950) (lf 1134990677303214104) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6510207053) (lf 17181925424) (lf 6510207053) (lf 6510207053)) (node (lf 141303419347177) (lf 1153056760375722092) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956871) (lf 1008906378532118582) (lf 9731956871) (lf 9731956871)) (node (lf 31339772698647) (lf 8855301942174068244526) (lf 31339772698647) (lf 31339772698647)) (node (lf 135254427451542) (lf 882795691481792520) (lf 135254427451542) (lf 135254427451542)) (lf 141304224653533)) (node (node (lf 12282159251) (lf 1135039058432458864) (lf 12282159251) (lf 12282159251)) (node (lf 499765) (lf 7527172407557188288576) (lf 499765) (lf 499765)) (node (lf 843843) (lf 140747018207246) (lf 843843) (lf 843843)) (lf 3457327)) (node (node (lf 15369347237) (lf 1134986279256702992) (lf 15369347237) (lf 15369347237)) (node (lf 12027628456416746422278) (lf 1130511268005314572) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15638241481) (lf 1153052357631524902) (lf 15638241481) (lf 15638241481)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 864785697394393132) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622097) (lf 7822230229749414133804) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510157841) (lf 1130538759554515012) (lf 6510157841) (lf 6510157841)) (lf 8389566517)) (node (node (lf 139277) (lf 1080969474624847936) (lf 139277) (lf 139277)) (node (lf 7010591510958326464662) (lf 1135002771931119662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 140749836845064) (lf 123709622493385) (lf 123709622493385)) (lf 141304157438144)) (node (node (lf 5972893717) (lf 6715389541134645952528) (lf 5972893717) (lf 5972893717)) (node (lf 4228309039) (lf 8855392024062220468288) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 1153022669609173012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491)) (node (node (lf 12416508069) (lf 9297933715856727310360) (lf 12416508069) (lf 12416508069)) (node (lf 5973286981) (lf 1130512368053829652) (lf 5973286981) (lf 5973286981)) (node (lf 110016382146554406048989228) (lf 8781623057767711047736) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3383707))) (node (node (node (lf 9740205143287027277828) (lf 1135014320024813612) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16308936883) (lf 900814488709169196) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 1130534363923857512) (lf 64327135043605) (lf 64327135043605)) (lf 974963)) (node (node (lf 14161207443) (lf 1135017070347386952) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 8265042163909842763828) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 1044953867785797640) (lf 2056395) (lf 2056395)) (lf 3260681)) (node (node (lf 118759605084310) (lf 810727102998806544) (lf 118759605084310) (lf 118759605084310)) (node (lf 1153027620231151800) (lf 1135019264605536332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 1153051256911921172) (lf 15906676933) (lf 15906676933)) (lf 3342663)) (node (node (lf 1417261) (lf 7822230218754297856024) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 140754333909014) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9298240007367613317292) (lf 9076689904751377694788) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 900827137522073616)))) (node (node (node (node (lf 1335435) (lf 819744752580083736) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 7822320290746845429784) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 1130537658029604902) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946225) (lf 9076861052532334362712) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7527046280383705464964) (lf 1008905283517022260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973625493) (lf 7084369475098456277038) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 882786895388639240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1693417238545760312)) (node (node (lf 10256632912558071889926) (lf 138551552344142) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564843) (lf 7527172402059630149686) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 8781532961585907662860) (lf 1843297) (lf 1843297)) (lf 3326245)) (node (node (lf 319523) (lf 7822320286348798918672) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 138001863180296) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 9076861023945032040484) (lf 16577847527) (lf 16577847527)) (lf 3178857))) (node (node (node (lf 11074117765) (lf 954870333587488792) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 8855446045267516456984) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583948873) (lf 1130531062167699512) (lf 7583948873) (lf 7583948873)) (lf 140753663525096)) (node (node (lf 11745222791) (lf 900827140743299136) (lf 11745222791) (lf 11745222791)) (node (lf 34638307581975) (lf 7822320302841473335342) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385289) (lf 140748494503944) (lf 5973385289) (lf 5973385289)) (lf 9335178535360133824700)) (node (node (lf 12282159239) (lf 6420151563962208682000) (lf 12282159239) (lf 12282159239)) (node (lf 1024061) (lf 8855337980866691924032) (lf 1024061) (lf 1024061)) (node (lf 1990885) (lf 8707538824106122330132) (lf 1990885) (lf 1990885)) (lf 3260721)) (node (node (lf 99517413499013) (lf 8855446040869469945872) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 1130534357749841932) (lf 15503794375) (lf 15503794375)) (node (lf 13355938164705535279146) (lf 1062958370958917680) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3449251))) (node (node (node (lf 4765048839) (lf 918828892922937388) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446957) (lf 7527091331768779194412) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473472877395984) (lf 1130533262130511942) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 139104664576213)) (node (node (lf 401425) (lf 918844286085726280) (lf 401425) (lf 401425)) (node (lf 9076653869361651826838) (lf 9298167915131978907694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627771322520) (lf 1062957271447273480) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3187075)) (node (node (lf 3825410057) (lf 7822194185559232315408) (lf 3825410057) (lf 3825410057)) (node (lf 12953575599) (lf 9298239982621621616704) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 1153029266679037972) (lf 7047258181) (lf 7047258181)) (lf 3408193)) (node (node (lf 12349391012) (lf 7379481339386699038744) (lf 12349391012) (lf 12349391012)) (node (lf 57729259970569) (lf 1130534358286712852) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823949) (lf 9003056044246666379320) (lf 132507057823949) (lf 132507057823949)) (lf 3506559))) (node (node (node (lf 13624254603) (lf 864786790463569966) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 918828887218683948) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 1130534364192292972) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16577880247)) (node (node (lf 5704458261) (lf 954875284275494988) (lf 5704458261) (lf 5704458261)) (node (lf 12953526453) (lf 8855355988668131672116) (lf 12953526453) (lf 12953526453)) (node (lf 794717) (lf 1071986461069115400) (lf 794717) (lf 794717)) (lf 3244303)) (node (node (lf 1279072875734794252) (lf 9297969740255699828752) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 140750441906360) (lf 9298167931624653324364) (lf 140750441906360) (lf 140750441906360)) (node (lf 15369543845) (lf 1153055654958497812) (lf 15369543845) (lf 15369543845)) (lf 3457359)) (node (node (lf 59926672416805) (lf 7084369463003828371480) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 1130512369127571492) (lf 7181279307) (lf 7181279307)) (node (lf 7584210991) (lf 8781623064364780814404) (lf 7584210991) (lf 7584210991)) (lf 107212048023568))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913528579162128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 8264961083723387158552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7315497029) (lf 1130537657895387172) (lf 7315497029) (lf 7315497029)) (node (lf 110620845065368920025317422) (lf 1153052359644790852) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5167521805) (lf 1008901984982138926) (lf 5167521805) (lf 5167521805)) (node (lf 31339638464533) (lf 1008900880974069804) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 1130538762373087342) (lf 134704470319301) (lf 134704470319301)) (lf 7986815065)) (node (node (lf 117108257235091) (lf 1080976073842098252) (lf 117108257235091) (lf 117108257235091)) (node (lf 499763) (lf 8855392017465150701620) (lf 499763) (lf 499763)) (node (lf 761933) (lf 140753461166088) (lf 761933) (lf 761933)) (lf 3391773)) (node (node (lf 1556622) (lf 8264961079325340647440) (lf 1556622) (lf 1556622)) (node (lf 1614019) (lf 9298167936022699835476) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 8707745990788493377558) (lf 7047274567) (lf 7047274567)) (lf 3424597))) (node (node (node (lf 1089541) (lf 878307490654584856) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 7822338305145354944536) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097415308) (lf 138001997414448) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722695729) (lf 9076861061328427384936) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 43433863553039) (lf 864791194952532022) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857885867424759972) (lf 8855256906177794457646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577667271) (lf 1071938082556772360) (lf 16577667271) (lf 16577667271)) (lf 1711436585663037532)) (node (node (lf 10268893319) (lf 1135023662652096579) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065187498) (lf 9298059833138968330294) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 140752589652184) (lf 9003074034455920082956) (lf 140752589652184) (lf 140752589652184)) (lf 3309863)) (node (node (lf 1466531) (lf 7822338300747308433424) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 138004682096648) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 140748628820006) (lf 15503777959) (lf 15503777959)) (lf 3391851))) (node (node (node (lf 882795696851353733) (lf 1080947480969371672) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 855780147877691534) (lf 7527055302971760164908) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510190665) (lf 140754334187576) (lf 6510190665) (lf 6510190665)) (lf 16577880275)) (node (node (lf 1140973577) (lf 107215269249088) (lf 1140973577) (lf 1140973577)) (node (lf 93696104703966975552176150) (lf 7822338317239982850094) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973286937) (lf 129749620228104) (lf 5973286937) (lf 5973286937)) (lf 1720439936224313406)) (node (node (lf 48929945346069) (lf 7526956208386795044880) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091061) (lf 8855355995265201438784) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 972858889278455828) (lf 1892547) (lf 1892547)) (lf 3506485)) (node (node (lf 10846928735012479320070) (lf 7084324427007554584600) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 1130512367651176462) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478765) (lf 1108016358136594480) (lf 68726792478765) (lf 68726792478765)) (lf 3391869))) (node (node (node (lf 13355901063) (lf 954870334929666092) (lf 13355901063) (lf 13355901063)) (node (lf 11216124835161333661712) (lf 7527136367765052981292) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728659) (lf 1130531064315183192) (lf 1728659) (lf 1728659)) (lf 1135041812513980628)) (node (node (lf 1187980) (lf 109964249645128) (lf 1187980) (lf 1187980)) (node (lf 35737953558553) (lf 7379562419573154644020) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 972886377069330440) (lf 680011) (lf 680011)) (lf 3482023)) (node (node (lf 101715094462613) (lf 7084333429808762830864) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 8855392028460266979400) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 8781623037976501747732) (lf 7852564517) (lf 7852564517)) (lf 3227973)) (node (node (lf 1400875) (lf 8855220865286147522584) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 1130494776001740822) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127590573) (lf 9076897063737167347768) (lf 139104127590573) (lf 139104127590573)) (lf 878296495001272336)))) (node (node (node (node (lf 1335429) (lf 1135014318145765392) (lf 1335429) (lf 1335429)) (node (lf 130304812884109) (lf 7527136356769936703512) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 1130504672680280102) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317913796782) (lf 9076861042636729712710) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112709673787531) (lf 1080971124630487086) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337380) (lf 8855446056262632734764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 140754334695542) (lf 119311307415701) (lf 119311307415701)) (lf 7852597305)) (node (node (lf 810731505810817156) (lf 116553870327875) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 417835) (lf 7379562420672666271798) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 8707529812508821061644) (lf 16980386013) (lf 16980386013)) (lf 3211553)) (node (node (lf 794649) (lf 7527136352371890192400) (lf 794649) (lf 794649)) (node (lf 1613893) (lf 137998238859272) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1153052356557783062) (lf 7986798663) (lf 7986798663)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 918817891968114712) (lf 4630585349) (lf 4630585349)) (node (lf 34637770711055) (lf 954846689524039704) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 138004682096688) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192107241) (lf 1153052362329145452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81605370723237347941498886) (lf 100060793167926) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857885867424645268) (lf 864786791201767470) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577519767) (lf 891795194289242120) (lf 16577519767) (lf 16577519767)) (lf 141304224719085)) (node (node (lf 12282175639) (lf 1135030262339436640) (lf 12282175639) (lf 12282175639)) (node (lf 532541) (lf 8265096208204882935862) (lf 532541) (lf 532541)) (node (lf 876645) (lf 1153055654421626892) (lf 876645) (lf 876645)) (lf 3457325)) (node (node (lf 10773348927598900822020) (lf 954842291477528592) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 1130493675819008012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145191) (lf 9076861025044543668262) (lf 16175145191) (lf 16175145191)) (lf 3342703))) (node (node (node (lf 2617319431) (lf 783720904101576748) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622125) (lf 7084360466799689891884) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510190609) (lf 1130533261996294212) (lf 6510190609) (lf 6510190609)) (lf 7852679221)) (node (node (lf 1140957193) (lf 1008911880586788928) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 954858784151945262) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 882806686598234120) (lf 15101272265) (lf 15101272265)) (lf 141303419248833)) (node (node (lf 48929945346057) (lf 8855121781696298680336) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592311) (lf 1080969471202017344) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 7969822183543728963604) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 15503581351) (lf 7822194189957278826520) (lf 15503581351) (lf 15503581351)) (node (lf 4899528713) (lf 1130494775867523092) (lf 4899528713) (lf 4899528713)) (node (lf 59930162339885) (lf 7305793459875714990136) (lf 59930162339885) (lf 59930162339885)) (lf 3506557))) (node (node (node (lf 9740205138888510980100) (lf 1080958479508570156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7717969971) (lf 8855301941074556616748) (lf 7717969971) (lf 7717969971)) (node (lf 64327135158293) (lf 1130538760896692312) (lf 64327135158293) (lf 64327135158293)) (lf 9298262528114529304756)) (node (node (lf 12013707411) (lf 1080973869248479299) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 8855301945472603127860) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 1098987168514752520) (lf 2056413) (lf 2056413)) (lf 3178761)) (node (node (lf 101165338640532) (lf 7084360451406527102992) (lf 101165338640532) (lf 101165338640532)) (node (lf 11806208975238779568176) (lf 9298239987019668127816) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 1153049057888632852) (lf 15638241477) (lf 15638241477)) (lf 3211591)) (node (node (lf 11611234443) (lf 7379508360984463310872) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296258756) (lf 1130531059885998102) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8855504637150434525356) (lf 8707755023276515573828) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 864780748316999696)))) (node (node (node (node (lf 1335431) (lf 878297595049787416) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674252) (lf 8855301930079440338968) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 1130531060959739942) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407344877742) (lf 8707908156658962727000) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112711552835717) (lf 918833290969448500) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740197) (lf 810743595673223214) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 1062927584632881160) (lf 134704470204565) (lf 134704470204565)) (lf 1693418338862825528)) (node (node (lf 954862087049461892) (lf 131954482479182) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548459) (lf 8265006136212335362102) (lf 1548459) (lf 1548459)) (node (lf 1135030266232471756) (lf 891789696731316236) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3195173)) (node (node (lf 6510092305) (lf 8855301925681393827856) (lf 6510092305) (lf 6510092305)) (node (lf 97926681079912863791333380) (lf 137999849668616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 7305793448880598712356) (lf 16577798375) (lf 16577798375)) (lf 3228003))) (node (node (node (lf 4630683653) (lf 107212584894488) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 8265096191712208519192) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583948877) (lf 1130511270958104632) (lf 7583948877) (lf 7583948877)) (node (lf 132507124990184) (lf 9076897093423981297774) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 96216999387271) (lf 1008913531129298998) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508519) (lf 9298023799943902789678) (lf 65424767508519) (lf 65424767508519)) (node (lf 135254024700054) (lf 891802890870751240) (lf 135254024700054) (lf 135254024700054)) (lf 9445872513900345131196)) (node (node (lf 12282159239) (lf 1135039055815114819) (lf 12282159239) (lf 12282159239)) (node (lf 8389107765) (lf 900825483825446976) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 8707745986390446866446) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178801)) (node (node (lf 12148056197) (lf 8265096187314162008080) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 1130512367516958732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145161) (lf 1153055656166457382) (lf 16175145161) (lf 16175145161)) (lf 3375481))) (node (node (node (lf 4764852231) (lf 900814494413422636) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446959) (lf 8264952087519248678956) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583899665) (lf 140754334285892) (lf 7583899665) (lf 7583899665)) (lf 7852564533)) (node (node (lf 3288473609) (lf 1080969471201927232) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 8265096203806836424750) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493337) (lf 891820483057057800) (lf 123709622493337) (lf 123709622493337)) (lf 1157563658807279808)) (node (node (lf 31337759285257) (lf 7084324422609508073488) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 9298113881832055013440) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 7305793440084505690132) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 15637733541) (lf 6641611576436974796824) (lf 15637733541) (lf 15637733541)) (node (lf 7047028805) (lf 1130522263658627092) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091627) (lf 9002983986652628320312) (lf 139104396091627) (lf 139104396091627)) (lf 3408255))) (node (node (node (lf 1138699) (lf 819750794189783086) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 8265042159511796252716) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 1130537662458789992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986896951)) (node (node (lf 945853788350218387) (lf 112155421147203) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107974297) (lf 9298059832039456702516) (lf 101717107974297) (lf 101717107974297)) (node (lf 137453719142602) (lf 1062968266563715080) (lf 137453719142602) (lf 137453719142602)) (lf 3293449)) (node (node (lf 118759605084308) (lf 7822230214356251344912) (lf 118759605084308) (lf 118759605084308)) (node (lf 1153027620231151800) (lf 8265096220299510841420) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 9003083046053221351444) (lf 15906676901) (lf 15906676901)) (lf 3457357)) (node (node (lf 26941055131685) (lf 8264952076524132401176) (lf 26941055131685) (lf 26941055131685)) (node (lf 127557845983430) (lf 1130494776941264932) (lf 127557845983430) (lf 127557845983430)) (node (lf 1957999) (lf 1153030369411907652) (lf 1957999) (lf 1957999)) (lf 918841536031588368)))) (node (node (node (node (lf 1597579) (lf 819738699561877528) (lf 1597579) (lf 1597579)) (node (lf 26941189349415) (lf 8265042148516679974936) (lf 26941189349415) (lf 26941189349415)) (node (lf 990904631520952460) (lf 1130538757541249062) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211049) (lf 1153052360986968152) (lf 7584211049) (lf 7584211049))) (node (node (lf 918828891648401546) (lf 1008913530995081268) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702591025317) (lf 7379517380278345973806) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 891794094777597960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2072827)) (node (node (lf 1252013892092182534) (lf 1008922871206674499) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 2056383) (lf 900819986267308086) (lf 2056383) (lf 2056383)) (node (lf 794713) (lf 1153029266142167052) (lf 794713) (lf 794713)) (lf 3162407)) (node (node (lf 417827) (lf 8265042144118633463824) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 138001997414408) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 1153051257985663012) (lf 16040911047) (lf 16040911047)) (lf 3211625))) (node (node (node (lf 13221601413) (lf 1008895936929988632) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 9298167903037351002136) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302198289) (lf 1130533261190987832) (lf 5302198289) (lf 5302198289)) (lf 7986913395)) (node (node (lf 783705509597364358) (lf 918839888039215168) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65425170161703) (lf 8265042160611307880494) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972287513) (lf 882796790993436680) (lf 48933972287513) (lf 48933972287513)) (lf 210014640652382)) (node (node (lf 1253401) (lf 6641512492847125954576) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 9298059838636526469184) (lf 12953559221) (lf 12953559221)) (node (lf 1876163) (lf 8707601874500905631764) (lf 1876163) (lf 1876163)) (lf 3309873)) (node (node (lf 125906229502117) (lf 9298167898639304491024) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 1130537656284774412) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 1099008059235991600) (lf 16040960235) (lf 16040960235)) (lf 3539321))) (node (node (node (lf 10134610055) (lf 918841537910636588) (lf 10134610055) (lf 10134610055)) (node (lf 62125695672337) (lf 7822239236948668891180) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716473472743178256) (lf 1130534361642156102) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 139104664576181)) (node (node (lf 9731948684) (lf 918844280247222339) (lf 9731948684) (lf 9731948684)) (node (lf 1515577) (lf 7379517383576880857140) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1071964470836232200) (lf 778333) (lf 778333)) (lf 3195139)) (node (node (lf 5972893705) (lf 8264916043329066860560) (lf 5972893705) (lf 5972893705)) (node (lf 1581247) (lf 8855355999663247949896) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 8560181044298291658772) (lf 7047258149) (lf 7047258149)) (lf 3522881)) (node (node (lf 127555698213028) (lf 7527055291976643887128) (lf 127555698213028) (lf 127555698213028)) (node (lf 7047159881) (lf 1130537656821645332) (lf 7047159881) (lf 7047159881)) (node (lf 132507057823917) (lf 9076843020541638803512) (lf 132507057823917) (lf 132507057823917)) (lf 3539327))) (node (node (node (lf 11476787339) (lf 900815593925050414) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 7822338316140471222316) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726246480931749908) (lf 1130537662727225452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 135805928259766)) (node (node (lf 46732801155093) (lf 1008918473160097859) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288703129) (lf 954862082686828596) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 1099008059235991560) (lf 6241820749) (lf 6241820749)) (lf 3162391)) (node (node (lf 12819030159) (lf 7084369458605781860368) (lf 12819030159) (lf 12819030159)) (node (lf 565315) (lf 9298239989218691383372) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 1153056754470141972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178833)) (node (node (lf 59926672416781) (lf 7379517368183718068248) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 1130522264732368932) (lf 15772262603) (lf 15772262603)) (node (lf 62129856700463) (lf 9076770969544670511172) (lf 62129856700463) (lf 62129856700463)) (lf 954842291477438480))))))
set_option maxRecDepth 524288 in
private def p25143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca43ac87ae8ea315bc3a8426586da09923a8c48f1ed91c063ea875106211bd638087ad0de9071e0ce80c9044a01cc77281c69f170d141564f6b833a3daa7c4c0d700e510be2c5842f076d1cde1c087369f0f190433f4f85892213727c0c05d1f013d4e1a08210875f0e1c1d74737833a164c15a8f5303951c7e39b871e8ec700dc23980eb073204843b186ff8f821bfa298c5310a5a0ad40e54f7b870e00fc7bd4f83854212443364f819eca3d7c03ac19d00e917562dd85d49eff03ac0904f7d807639327a6c38105823d347b78f5f9ebe1dca7bdc4190759105e20b841109ed3de61c082b11ea63dba3e1c15f00e51e563e187950a6d3c060ce804f00eb1644780407380e6000403a4f7786fe00bc1cc4f758106039a7b6c3871ed93d9e0288f6700dd3bce02883811ea51d9677987649ee700bc7aa4f71833a164416081ca9edb010c7b64f6f833a164c0e543b987020ee27b6c3ed075d3dae11281c89ed30e042c983b89ecf164c770c3811dc13d961c08f4c9ec7002400c8579091a0eba3b6c76d029a1f0437780709ec31df43b74f5f8f1e1c9a7aec54b0c2d3d6e25284f69eb33b643ce4f539ea61ca27abc22703913d561bf856508e20e627a9c7590eea0ee2755c0691d553d462668f4f88c212d272dc3871cb53d362c783b88def1e8c03882dd8f1e1bda16dc2db06360b72029c053023d3b360cd8ecc9e9306747a447238e461bf63da86fc9e9706740e48ee500e13d262c4805903950efe3d68700855f018c1df42ab855e0c541554f478a1614927a2c12b096919c6285866b89aa14922fac6710a7a19aa2f8c5f50a7617c27a1c50f1e831b24294472f8f661cba79fcf3f146610e45154f3f88a211145124f3d8da614aa79dc1e9046d3ce62be81c09e6f122427b47c7846e1f1c3e487329e6b19043344f338626061a798c50f0da53cbe33f84b083a70d8c1b281d29e5b0d8416a4f218a7214ec30747a58eb21e92396cf210e593cae07681149e5301ec04e4f2781da3c9603d80249e473a143364f218f921f5a78fc18b032628f207ac0f509ed3c762d281d29e370d747524f19870e142c28683b09e2f0d7c1bc4f158fbe1d5e18887610ead3c4e1628f118fb21d3e3de874e9e1f14e43074f0d8cfe0b4c25946bb83261aea785c07b0135343606680d501ba3432784c1a503de0092778c0511de13c1e7228f058606043a781c5950c193c0615b81ca9dff005c2aa4efd8b260eda710c5a10c210ede1c083b69bb33884347868d1bb138866f386931c41374e34286831ba53bee02181109df3068c2d085549def06740a482c100d6072c772c6150ddd3b8637786dd8dba3b82771c05d079e3b8a4ddc5a11dc925f64dd897d0ca625da4ddc6550cb226ea77ac06f0e2f1c5c779c7c30de11cee3da873a9ddf16b40e486150f391cde3e087369dc73b8c777806e8eff3b643bf4ef187020edc037876d1ddf1f043774eed87c60f345cf4eeb83da091a774c4771dcf1f2c3c3c7bd0f0d3b96318860c8c8f1554350864709ed3b8e1c08ee18eda0ee276fc2eb05e62c3a76ec35106dd1eee3e586990dcb1b943dd439786fe0e5a76dc7151db31f043b641ad833606b276bc1910316285a76ac18d132d3b4e12386109da316542dc46438d42190a767c37f0aba0f5c1cb46438c8613da766c2870abe00d40d74ecb8cca1ae2764c18506ca184a051c12b0311027e04f800b014539761b18e5c8cc314441cd841e8cbb198432e85548dc30cec2e886aa8d77062c0c88a1486fb145435d41198d3e1ae435d86410ae61552089c113001a04621bdc37d06260dea36fc0430755001e00386e10dbd3b1e2e084028e071ef43814ec58ade0ea2761c55f03593b06243849309ed3afe1c381a1008a009275ec46109ed3aee1f48eb48f571f043d54eb98afa01141d647698f1e1da275bc7c30e2d3ad62cc8eb09d6703b438ec04105460452371c6e30e393ac61c483be9d570e247554eaf83660092756c5bf0c193aae2d383be9d53068c0e9410b820e042c0124ea78a9619a2752c1ed04953a8e288849a9d43068c2d381d29d3f0d0c1bc47798faa1de23d4c7b50f511d2632086668dd71bac3a44e9d8d3e1aea3bec7c30ec91b9e373877c9d371f243964e998ed21e3c38d44258a2a109274bc7450f7a1c2274ac12b02e93a4e3b287c30f3d3a4632a83370d513a3e2df85ec9d1b1d143de87ca8fa71f4c3ea87409d1707b41244e898b2e16e2743c5390cfd3a162a2854b0c193a0e29c853b0c19393e28d8e4e9d031ba43e74e7f8b3a19fa733c3391ccd39f672387c49cf70d041b94e71866a39c273cc3411cef0c0c1b94e4385fe390a73ac1a5034e0c9a739c69f069217a435e46ed8dda1d2c1624e718a12195435447078f921c1a737ce6506dd39b60d88345042103d607a81848e871f243a14e6b87160e3427b4e6984d60a42733c5090b961aaa732ce490eb9398e0c681911289398617d81749cbf14243544e5d8252061272dc579075d18563e0871e8c27184c2a186148ebf1bac3af4e598bfa19ec3604e578bf6146c33d86be8f271b743c985369cab1b14729c2371ca31f6c39ac7b30e69393e2fd86c48e631f543984e4d81da0092725c461093939263e487c69c8f1f543e94e4585fa390e19f83729c830d141094e3f8fa61f543ad46e98dd21c2a71ec3ff0839) (q (ReplayFast.packedGroup 6 0x116c20283b09d77340471681d31c4e160c21480d91de109962c1861f08523cda0e9cd011b82035c0e98e0f1fc638b40e98e0f1b8209947dc8dae84cb38b40e98e0f0b1634040eb8d9d005a3fea0e9c2651a02074c000804d009e36346d784a91fd238741f080730de23aec3be8eb71c0609dc68084a91c3a0f840d1806307123e3c7ec8d291ae601ec7be41d39c5a370468081d31ae600ac7f7806b0dde18547ab8daf0de23adc1328ebb1c0609dc7ecc5691fb23f9e0ec8de09d77018c75d41d384ca018c6808fbb03a600bc7e2cebb1c053eee68083e107b23f1470e41d39b8238b413280630712340403786f10dde1bcc3be86150e761e047ab8daf03463eec694807b0076074c0128fe581da36327ddceb507d2380c7c7827783ae36720e9c11b1c5a37047ab8daf034609940318599071201ec01d8fbb1d52009413b81d903a60b627abc58d1ead3eee01d8dc11c5a0994311821d04c607d403d80630142101422f8eb50a3e0fac70e42659b8238b46808d3904ca37847f286151f7607646d74fe584ca37842178d011b82032402586ef00de01ac6808fe31c1e3fbc6b98fe51c061d441f08e1c9fcb3f8c7078d0107b638742548fe4885f340401681db1b3909966808dc1019238b4132802f0056380c6b987511c3a058c21786ef07c201ca217cd010c2a3b647dd842f1b5e383c0348eba84cb34046e080c91c5a012c80486ef1db210bc1328e0e885f3f8c2174fbb8b1a1e5a2fcc289200509966e08e2d04523404064804b20121bbc379873b04ca3eec30a85f91ed63f9c6d74fbb9a02012c6e080c9201238b480586f30f020f041f58e1d0c463eea805c42d1c594026680806f00d6058c0a681571c3a36346b984a90ea2383c1e48e02a00f019c75a50058ad20e5a801c567035d40060af80709f1f15a47c74fff8b163ff601480d31ff710a47784ff984e20b627fbc4a902ed3fd62cc82ae9fe73b940e44ff187b638727f7cd01028605647f6cd8d1fd712a470e4faf9d6a0fac2048faf1c393fa668081d9095237840b18e1c9fcf01a475a4fe5829236327f1c3cf1a013f8631583cd0b593f7e1ad8e449e6f3cdc1db4e93872e3a4c2d64fdd806207ec0d64fdb9f5a38d27ecc037050e06ba7ebc0950841049609280f69fab0d747224fc19f8238727e9ceb70f3e16b27e8c76b0dc606ba7e7c05d0b263d5a7e6c47307311b7636e85ac9f5b16547d64fcb86820dcc18e82169f933c543604fbb819a3eea7e3c1af1b393f163a88e029f871a4c70e4f9d80720e640d784691f393f063468e30884f0f041f38e030c3e3bda210c42109da109a7dfc59300ba3b641dc4fb98b26017411384290f913ebe01b8fb89ebf161c1e683b70ee23b643c0879d1f5d122e12185a11d5112167af8032828b122c242411d81d6051408e423f847e0c9a3bfc77f076d181e11486069f7b150c2f54fbb8a3e1172767c4071d9d3ee623983949d8701547614ed18a1a10723bfc77f08b500ce0198ed09f6f15941cc4fb5891e0eba7d7c45b0b5a10147d74fb38ade0eb27d8c35f03013ebe2ab83ac9f5b18cc2dc4fab8066161c7688f619ec20ee27d4c7810ecd396e24b8e5a9f2f2ff427b4f8f88120e5a7afce931ded3bf677b855d006e1e7c3be83989ddf3bbc77e4f4d8b0e0eda7a5c0551f2d3c362c481c89def15742d64eef8efe1172771cf5f1edd3b462048ece8f931f2477e4ecb8c5618a46cd4ec39f4e164c11287c89ba73a0c76847d58d9e0dea391ca1b031a2cda057c0af0e4607223e4c7750e5207223b1c05d1ed1051e0a387628f7b169478647b5809a3bda3d9c58f1dc51eb60278f4a8f4f1624777479b8ab23e3a39bc05d0e6d1e660258f968f2f013c7b5453180b214c23c8c05d1e991e3e3408dd28f17066c76147618d3e3b2a0d5c19b035506be0cd81ae87270dfc1c9439586fe0e520e4c19d03910ed61c083b487770e041dd470d8ec21c323acc7910f151be63ac86f88ee71e3c3b947778f661dda3a2c7bd0e8916f63e485bc8ea71f243a943118f920c42274c7d509d11d2e3ea874a8e271eb438947818f6a1e02388c7b50e2116f63d385bc8a6f1e6c29b478d8f3214da3c4c7970a6d13a63c484e88f171e3427447538f1613a2188c75306213e9e2c9805d1f4b10ac1db442f80ae10ba7d1c4c91e8d3dbe02e8f6e855f0e2415741d38346074a79cc1a11e713bf602e8efc9d8f0e2c763437d8d3e0df236fc3870dbd39ee1ae8e7a9d8b0e1c76246498d4219220f9c1a503e5100e1c58402838306840e043ab870e0eaa1d8c38707611ae634f86b88d6f1a7c35b427b834e09ea35ec69f0d79397e19e8e5e875b0e1c1d643a9870e0ea2750c0691d413ae61c38eb89ce714547394fa18486184a10dc1230049085610a831704353e7e2d18eb09ef7167c75847558aea3dea385c70b06221e443aa4f9d84fa0452394c7590e513e6e20084229ebb16747ae8e7e9ddf067411386211ddd1b761c086dc9eb3002c05f4f379eb216b236ec6dd0f391e163e48784892b125479b439986fe0e620e5c19d03953e66061806e9e3b01940d182d31e393d5e0ce8f569f2f16247b54f958aba160c31085ac9f27035c03747a58df21e942d64f918f4a1be27c7c6270b593e36772806a9edb0f0475847c1829201aa242c48509ed1bee3e086fa8e3f1c7c13147af8c0e) (ReplayFast.packedGroup 6 0x6bc29685691c0616e4680804b07820fa47d28e0e848315a413b40779a0201dc701802f03a616841208e0f00d23db42ae8d3900963704064806f0de21df41cb839908d23adc2d4823f0c563ac41fc84d3099e12a46c6845d090f28cc21a8a3c88bb34040a1814d1ae6378408981d504fa3f1a03bc1d30b4209047078069047e340469c8dc10192012c03b845c80fb00fc1d5407783a616840348f6d1a02145c03782dd0f4618ac3788eb70d261a346f08e3103aa36740cd855f0f1606bc71a85ad03ea09f46948535007e152c249848700fa01dc1cd8eb080fb01a41c481a3190201f22a5c5791e45145e6808027005a00ac6ce8d7303aa15f46f08fc3073b0f9c7da42419a02370469c80c9073a387428b8e030c56090228bc5871a020f4c6e08d39019200bc3d5439d9a020f4c2c38d39009637040648e2d1fb108fe6808d391b82032402586191f1e145c11f8e0f0f4a36740ea8de11f860906680804b0f4a36742c383d304821014215877e84833404358848f1ae610ac0158ef0847f145c0e985a100d2117411f85171d8e34a401f81d30b4201a47b683870c32068c6808c811fb21bc416e8eb70f461a4c3468de11c6207542bc8d9d0762066c016855f0f16124c24385ad03ea14d403b807d81d2009403e84f680ef001c03b80a0847f074c2d080691eda145c2d48d01190218f47cc839b073a0f9c70e8fd90de23adc349868d1bc238c40ea8d9d005a157c0d7827d0bea19b4359854b0c8a185c120823e9fb334040378073005a058c7ec8d9c9d8f074c2d080691eda145c6e08d01005201bc3788eb71c6a3fa46ce4e358abe3f72358c57d008a0ec228bc6191a02380c1ee802f0aba01bc37882dd0efa3adc3d18399072e3bdc20285871c1e116c0198d2888b7074c2d080691c6a11a4701855d0b523fac6ce81d51bc21a4c3478e1d1c623ac40e98c81099e3b1c22d86b10a2d3fae0e984691a02380c0178c81035e09f432c8e310bea1ac47cc83f908b63b1e03e8ec69f3301a40e985a11d613e3e0e98e271efb18cc71a4ebf89523f0a716c6ef1db23e923d2c58707a600b42af87a48f5710ac778452f805e01c2213c61303a50ede2a5853b0cd9074e71681d31c4e0edc694852f084e36746e0855f0b0618847e98fdc8dbb00a40258f98884f38b40e98e271efa1eac70e86dd05ba1e8c29783b71a5238b40e98e270b06340477b85ad1c06155c2ad80451c623ff42468e0f084e0eba3d5c6dd0dde18547168d010f5636bc0278f571b811eae0e98ebf1c4d1b763d58d8d0a5e0edc6948d011f1e033c02880730dba383a7c7c52f1a020edc6948029019e01ba3d5c52f1a020edc6948029009a3fac3d58d9d1a02013429783b71a5238b40e98e270b061bc416e877d0f463ff47c780331c1e155c2ad8e031c6201148018de10d263874213848d075d400e3d58d9d1a0238b402686ef0c2a07546e08f571b5d3fee02283ae9fd705240384f8f8052160c069861f0f4b1e9403747ab9a020edc69480cf03a6389c2af8d01009a14bc1db8d29005201bc3788eb71fba3702297cd0103a60f8c713445b894213da1dbc1d31c4e34041f18e2d03a6389c2c18d010a5e36742af83b71b8218842d687a305ba3e221dbc1d31c4e14bc6ce855f1c5a160c1db845b05ba1e8c7c743b7876e383c680804d1b1a1b760af8fea88b7116c303cf371a0114be22d8d010dba34e4025852f018e01ba297c6dd1a7238b40e98e270b061bbc16e87ab0f46370431085ad0a5e10b430346dd8dba35cc01e81a108b60edc70783891a0201ec031802501d23fec80180710dde1bfc099811f1b19400e680804d026636327fdc1511a013fa675883e71c3a3afe3498fd88dbb00f40d0845b076e383c1c48e2d03a6389c2c18d011d7e34e403d8063004a03b46c6804d1fca01bc16e87a31fd2187c77b85ad1c06156c36e8e309fd3340401e83b71c1e0e240d08ebf1a72018c03d802501da3634026845b1fca01bc37786ff0c2a03a40e98e27017e087408f8f0d029a36bc7ecc1d51bc13afe01e845b1b8234040258e2d03a6389c2c186210452032403786f305ba1cec3d182631dee16b40fa8e030ab63ce41518e3088b7074c7138e2d0c3e116c75f8fd91fcb03646804ebf88b60edc7078d01005e380c0168d9d005635cc716842d1a7201ec03180bf1d7e08740768d8d1fd203647f24fe99a0200ac6b9802f1c0600b46ce83b71c1e15f4716842d1a7201ec0318ebf01de116c05f836503a6389c30f80270b0632042d6855b1c62125c15185f503820d2410483269fcb34040178e030002074c713879d0f46185416e8f0d00e636bc0a785a708bb38741f38eb088b738b40e98e27076e383c680802f1c0600b46ce861f005635cc013858301821b74718855b08b616b421687a31a720b7403d806300e63afc0a48fe488b7074c71380271a0200b46ce802f1c0600ac6b986dd1c62156c06083b71c1e38b42c1861f0b5a1e843c0845b08ba101475c83e70a3e387236ec57d092e0a8c1d8809503810ede68080511c5a074c7138583076e00fc701855d0dba074c7138f7d1c593f6631b89b29f831a3470e4fb9891e1b7a7c7c5ad1efb18846e04f3780de035c6e04ebb892e3f021dbcd0100a238b40e98e270b06187c21482651d7603641db85570aba156c01587711c0638c46b98781092e))) (q (ReplayFast.packedGroup 6 0x44c0f1806101df01ec2be8387034200940778105020e0704358820b041202541938245017d08fe6808e2707a6161c117cee10c0d07de030848a82cf000c0d4816700c207820b3ce2702ce383c0fb8d291a0201441e98dc1005a034477a8e3483ef34040b38e0f00a206a4713800303a601ec6e081e1048602fc060862b0f49059e0d4800303a6018c0f281e10916059c1658184819f000c03181d31a02033c6c684a91c3a047402781c79b5e059e09d848a823b400468040cf9a02013479b40c79a02058c0a68fec8187033c03940ab8006074c1e0809d1fc6383a04ec0631ef501de14e811280db00f4073405388ea3eda002c6190c25000e05580051a0234e402580031c0600bc29a806f0dde18540368daf00a636740ed823e80a734040018e03005e001469c804b0a6a01bc378877d015601dc04e816d1c3a3d5402981671b1a04fc16f8eb701f201b46d781ad035e0ccc6e081f7038e0ae415e80ad8e021d04148409d800a340469c804b0006380c017853500de1bbc30a806d1b5e124c05580051a0234e402580031c0600bc29a806f0de23adc3be807700da36bc2968589072e389c20281db1b3a06b40fa8dc11fba34a401d83b50036039404e40ab9bc200146808d39009601b46d7815d015a363415a80aa815b00146808d390096000c701802f0a6a01bc377861500da36bc0568e0f0b26124a056cd011bc2057405680051a72012c0018e03005e14d403786f30e2212a470e851f05d20662056c0051a0234e4025806d1b5e02ae0e38dc080a700146808d390096000c701802f0a6a01bc377861500da36bc2968492800b34e468080c71a02000c70183c91c1e0f6c70e84a91b1a01b46d78d39009602b437786fb0dfe05240298005015608946e040ad8006380c68083c91c1e0f6c70e84a91b1a00bc69c804b0f81000e03b806d1b5e340469c804b0186047470e87511c4e000c6ce802d015a090422e40ad8abe00b42c4804b0de21bbc75b86150f1606bc3cc8f0d039609ac199822b045e1c043958206800701b46d780770086047470e87511c4e16242478d011a72012c2be839d075e383c1e08fa70856032c3b88ef10dfa000c056411d80ee34e468082771c4e032c7dd811c84ef340469c83e5018e047608e87c31a0104760368daf1a0234e43778615023a08fe71387991b8104763778ed900ee01b46d78d3903a615bc7dd8fa704ee383a061c0770086030c713823f1cb638c47e080c31c4e01dc021823f1cb638c42ad806d1b5e16246808d39091e0ebc2be8d9d09121c8408e44899a0200a475b85f9035e378413e816d022508fe0368daf1a02030c71385891a720f0436e86ef0c2a04763cb8dc0818734e468080c3005201dc0368daf0ea2387408e8e0f0b260f443d5411d8ade01dc3a8804307d20ebc2448eb500ce12d203bc06d1b5e340469c804b1ae600ac11f8de102ae01dc060806b0de204743be8d8d0a9614b42c985891c1e389c03384a91c3a3f1401583db1f99152e69c8d01009601b46d78d73005608fc6f081570a9501de6b98d01047e37840ab806d1b5e00ac69c804b019601ac3778615092634e4680804b00da36bc6b9802b047e37840ab80cb00d604746c686f10efa14b42c98e0f095238741f0864500ed047637786ff056a0472322c6451c4e34046b9802b00da36bc11f8de11a72012c0ab80cb00d61bbc76c8fa71c1e0fa44a28ff71bc236bc6c682db056a2602322cd011ae600ac0368daf047e378469c804b02ae032c03586ef1db21bc475b83e31d9a3e9c6ce8e0f0afa011434786931c62387424683e7075d152e065806b0dde1854249cf6b1b8108fe6b9823f1c4e124c6e04535848234e228bc57d1ff5124e0368daf1a0200ac69c804b01923d2c39382dd08bb0f8c037423f9a0200ac0368daf1a72012c11f8fef1c1e164c6e080c91ed61c9c16e83cf00dd08fe680802b1a72012c11f80c700d508fe0368daf1a02076c6ce802b1a72012c37886ef0efa18546e080c91ed608fc29685931c62383c2b684931c3a0f8422e449383a60fac7ed445d9a0200ac0e98fcd1c0609de1f48fda8483031c68040779f9a380a036c0771c4e01b47f3423f8ace0a2c03580e18e2e06ba036c06d00ee389c11f8d011a72370406481d30b42012c13b8d9d005a4024378877d1d6e17e471880e11b1a0534120845d1c0609f414385691ae6145c08940e19a02057403b8e271a02370413b8d9d005a34e402580c920121bc475b85f91c6215b43be806d047e074c2d0845d04fa0a1c6b980ed0b720f042498d29042a07ec070893a8927124c01d8e03076b15a47ce427780ee075c713406d80ee389c11f8d391b82074c2d0813f00da380c0ec8de104ee0906680856f0192012c016845d050e40241448d730dde38c424b80431db20ebc1e083e91c1e10ac1da406d80ee389c6808d391b820324025806d1c623f9c680802f20121bc475b85f904ed01b6680802f1a72012c6e080c9027e074c2d0823f00ee389c29a806d0de23adc0eb8d9d0ad23f7469480771c4e0904680802f1a72012c6e080c9027e074c2d0823f00ee389c29a806d0de23adc3be8397080a01dc71381d71b3a06b40fa80e5013d14d62b683c10b71145e680802f08d212447f88398892700ec24b811688bb340401680c9009601ac3788eb70bf238c42b686ef1db2) (q (ReplayFast.packedGroup 6 0x126e23084cb09353df61518f7c9f6b0e1c1c5841c9f3307a40538f989f5f0d8c09d81849f4f151429c866c9f4b0d8c09481809f4304ac0c14f9d825606127ccc2511f1f0d643028e54826f0d8c09b81809f130d7c36c4ee583261fba668c3c307b233423e9c5390a8617cc31b42939dca072a103c32d049e081a0e9c26b03a61f4c1494f7d8af607027b6c435166d081e0f482069ed7178420e42db839a0b6a56fc2ef05d22b7a7b4c50f0ee13d2e30282369e6f195432c8b689d77143c75d4f258c0a394c3634f238cb60a42770c46701ed3b361a18ec78d9a0de275fc08b040d387607c877e8fa31b441bd470d8672071c32d870d0fa2387275dc6cd1d393a3628286aa9d0319ec1358f150d850dde19f83769cdf1b3c2944e658f76397a72dc699048a1b0a726ce1d1d0205f2718c1cd049138b6365837a85ff0bfc1bd41d38a32074a713c1e904a6081a70ec5d10a0a1ab2707ce471c9d1b8628286e08f7f0bec0ee46eb8dd61efa701c35306dd37861a986c29b830bf41bd4daf85f20dca6cec1b104e60a926c6c519041135ce33d86988a630d242984d398a1a1492680c0911a0134a62fe86c49a0302340124c81836207723eece6f0d511f0e13587c18cb61cfa077c5010d3203bc35447ab86de399435547a184d61cfe19b873e8f33134429545318a1e14c23cbc67b0d86091434b477f9eea05f2231c46301ed1dc626885248a631b2429847598d9214aa3a3c7c51d211cfe14887450f961aa239bc33d0a12170c355471d83621bfc38bc6af04251bfe0d882a68dfb0d0411f46fb88c212ca22dc50908b51b7626885268d670cf4355464580c20092303c6530caa2bca2a5c21f058514d604a80e68a63178c74e411f8a16047a28fc2eb0cf6082432984c104ed13fe2f28497812a085a249c5011d21122e1a1823e89130d940ac445b84d60cdc32d810305221d1c3a286e90f9605f435680830b86085a217c6050d89109e746829087db1f5c7248e9087d70ab4190821287cb020c0be43b58cf6194c28d83570d8639f472f42cb8a02194c35442bd8ca6397a15cc67b1c7509de34c82458dca1f62120c7590fb908fe1ae8378845f391c104420b8a3608261ab81d38cf61b0a0e4c26b0e01071e19984ff0116059e081817c82b302e40c341478a16149a090c30306f5047e2648526823b02e412540ef8dca1f2a075c7cb0dca1a72074c40309ed033e10881f10bd502ae24885f48093174469540339dc201c2002c5691fb9000e0e98003000a012404e8e0f0066164c6d781d901d100ce05580cf03a6000c024809d1c1e00cc11740e9800603a40d4800503a607747be8fa081d336740e98049000a15c47ed40cf83a6000c024809d1c1e00146808027005a00bc0158029085e36747018d731a5237840d081d7070e01ec7f18daf0e6e3634063c05f1c990126002804907da38741e08033018e0474002804907da38741e08d01085e37840b18f891b81031e002804907d2383c3778615018e00cc00181d3043a090c6d785930391031e00285b7084d01266e08e030092383c680802f000a16dc1e080330006074c06386ef1db23e847b48dae818f0f040198f931a0101de03d80a08093340401780050782000c1c4806307d6033c70e86f10dde1df475b86150dfe3d5471880491b3a076c6f080c700ee36340748d2908123ebc1ca8d7308d2010415180ed022d03a60d08003007a01ec099802480ef00140ed8de103ae36bc0d08d01005e0dfc01980030a620ad40a38397024235cc20480e900823c9469440499a0200bc70e83c11eaa38c400285b70b6a074c2b481af073209f42348f228067074c0018d010092013402781c71b1900166808e2702ce3674002804d009e01446c68daf1c1e075475f8de0800b370403b8e0f1c4e00146b981d30b3e000c0318f6d1a0200ac06782dd0f461bc475b877d013a18ac07583e71c0615741cb839900663bdc2028d290b12116c6d740eb9c4e01dc70780051ae618ac7f281671b3a074c2cf800300c63db4680802b019e1bcc39d86ef0dfe185404e8e1d07f205643468693008a38c46f081d5053e36bc79c8589039607d4158826706ce0c140958d8d01d6047a002c0ef02ce367400180771c1e074c04e8e27000a3784349868f1c3a38c426582a30225001607781671b3a010471380771c1e074c2cf800300c63db468081d5053a36bc6e0858904161e743d087a30c2a1cec16e8f0d03960874158830506ce0014067802f0411082e71381671b3a07546d785891b8203bc03b8e0f04160b743158e2703a6167c00180631eda02740b38d9d1a023bdc2d68e030ab60f9c7188e1d092e1c747f280ed00e6053c6c6420b9c4e059c6ce81d51b5e16246e0829d01de010403b8e0f03a6167c00180631eda1c9c39f8f0d03960874158830506ce001477b82099c063ce40fa8fe504cd001600281d281df01dc70781d30006027426983f902ce367471382090d621014077420983a6000c04e84d31d7503be6808c8103a6000c0b38d9d0082018c0778d291c4e167c7b6813f01861bcc3c0809d01a6134c70e8dc10c56147c22f407782ce36747138d01076608fc013802f005600a47018d731a5215f4104820b00ee0ebc0b683f680ef059c6ce8e27041201dc105c48f1d7508260b38d9d1c4e000c0e98c811bc21a3c71882a3092e) (ReplayFast.packedGroup 6 0x437626c8176a1b70d2419350d9839a0bec322506f8b6641ba86bc01b002a02fa86ac2e30589434e28884f70822127a868c659170d433e1aa81c8a15f433c8578aeca19f0bbc1728b16a19b0d942a4854f0c1a3cb2865c5490a9e183235fc5f70d7d36be1ad8daea1932cb4863c26b0cad43161708b32a1870cdc74646518ca21e52860c1a10346077a85fc53b0c2d42f63098dc8a17740f412c8b58a14b040c8524fc99f922b6c85cc5fb15a13f262fe8fc89cef0d7c73b50b784d639c432b87c4a16b0d7c1a083788caf19ec116464f8dc606b229bc64f0cae14da859c1030cb20a42858c5990aa908e63258238a15f0ba4570508586c64212320c6411f4e19fa856c35f1d3d42ae1428202861f0c3c13f82029d4f15cc753430d8b5218f211cc1a9051d08d611c830d04693c8e0818f22a15308bc73847c18a12040c3e050a78ada19a2852ce9705211cfe284873ea1470074007809aa143423c36c509f86ba3a7a84ec3531c9d0816196820484ef2d4c5a68b170982082c33d8276a0ab0c0482a509b80120442829c1b720a542661a386650a261af2833d067213128de51b84c709822d9251bca37097a287a833d04520cd42668228b16877b0ef41fb4ea387363a8a796c1a50346092211ec23d1e59425e23084cb0a220e6c24c505584e24152117c7c50a3608ba817c6a1205d3af62888ebca12b002405f50938c823a1c333449d88c2127c24e84cb0ea942463e282caa06719ec07742a9854a15ec154502384e2408a128d03304a22aca792c51b1e49423e28a908e84a309541288a6ca11f178435e42bb86b21cc415d508d8b6e078a3a5c7d720f508b61aa8e470e9608b4380508b8b363aa27a5c359014e3d2a729c5fd06b2394c69450898a06422211bc3590bfa08da844c0fd09821202843c511083941b68368202a10b04ec0c44e4386be390a841c42f1705420628d8b4c8f0b138c3c2847aa0db06a4836429986420a64109507f8bfa371a83ece4720f70d5472c50798a8e15343064663868a198c2f386b6a0ef19ec6f44e0f86ae383a83ac27105a940268048210a0e7061402f8186a0c30d6483050718cce0a9a837c5af0aa908ae159822aa0db03e4152506b8b2e19fa0b9c4cd02e53f263028b8284570d5415b822b1f9141a683486c6a0c3181428d90611ca21b1a834c6051699419e1758a14a0cb0d7c1b945df86be39120dfc5df037d41863029060a0c71414205c40b0d5541860538238a0bf04e40c1505d86621aa2116c22d0d81416e28d86c2a0b306c410a50578bca085238ec3470e3908660418218a0ab0734322505382120a921bec5e106f910be28d842ea0a305ac0c2504f821a09cc23150398bca3c2a15dc2bb0465086e093821a88c7048c231422d861e08b416140bd817a40e2077c653098203ba826c18700f640aa825c6670551412633382aaa08f16dc207504585e60ba450350438a22409a820c39b084140fe7dd8184a07b09541308adaa0770c8418b82a6a07302ec012492d925624b42aa5037810201ec20f5035807e0fe2819c25504b62922818c1b103c140be13a8326a00b4014156502d864e39d40f88554a05706140c3805f017d40a601f83b0a04f0e6c20e5025853a0852811c363064d1cbe3978206849b0d9412643eb868a06c41f5502189e21072746c5c91d19407e0dc81e4a00b0c8410c41bf868a06fc305c1ed04251826304860b0aa91e5e1ab879680670f1c01940af80aa02ba7e6c5891f993f661e88fd884cb0f341324fe18b0e3f827d5c3cd1f5534a61ac8d2887d315bc1f44f998a363e620a1c02b02851bfe1a286fe9ee700e48024f6587b63dca029c03700a50e76021839c80b7016c7b24dd986be061a6ebcdd90d021a243438dd6807b15dc01e4ebb86863aea79cc0451e7140761af8f9ca037135c2935019839a3cb215dce470d820aec3805017863a0c4c109501584ae3b7274fc6cb1d3d1916094836305a90c5619083150362084a125c249049601ec3224f6186620b2a20ac5e906f9103e0d881e4807b00f410681c08617103c20a84f6859315cc7f14033805e161c0198587005e15742608f6107310b1e164830b058d3c360278f0ca02709f42fa501180123ac2807c30303b93a662b48e98a01b02542f547c980ba1f2274cc0391d31402e01c8569035940262f2809a9dff006477f4e99872e3a640d64ef188523bc23e4c5930f91400e08180fd127d400631587a49fff15741cb47b58a4a1b422c8c5910f693ff601d809887d30fa47d64ffb8ad200e477acef503593fde0a68072890b0f5c24240af8462163421680ae9f533ea41cb4fcd8ab216b2359c5090d653bbe2148eee84c73f341314ff1879e3ffa38fc2270e3e3d5a002c0390ad2001474c83969fdf00a47c94fed82ba01ca7c6c04f1f1a3d5a753cea70bd93bc62c58ef09efb01047be4feb8de201aa7f4c08b13a51e9602887a48f4f01743d34fe78b3e3ab27f2c05107713f8e2df8ef887eb0e1c1c483f4859f0b3c33f4fdd8342068c0f04fdb87e623827ecc05102c601c27e9c6e30a6d1cee39d8266828701340a1806a8ecb0e5c3b2806e9f9b3adc39c4f7f809a050c7bf4fc78b6e0fca7e2cfd30f153f0e36382bb04651d8628983470ec117760e682fb03c517662ec85dd0aa93f062ba857309313eee099813900493ede28c84fd0ea5)))) (q (q (ReplayFast.packedGroup 6 0xadc5dc820d18e60dd630e80db0e3d0ade8b9859f18ea07d40278c2b01a2456a154c13f1e5501d60f18075181e461418c831f064613cc0d0857121620adc2d785970b620b5c1e484b123060dd42ca87ad0d420c6434f8323099a05a415447ad9dbe27fc1748a0c8b2b2b7c58782e515cd0f260d08571216213cc8c48517079e318c88a84b0856f06842b890b100ea303c8c286a30d4245cc2aa82b7189200bc1ec8c270d420f2409d867e8793304c0278c631e021c9c1e2c2dd1f250ade18f8323056e00bc1e483c505ae1654191831f05ae3e043d685b70cf622aa3d6d18318411656192831f1866307c2c985950b6e41e41248c87044e1f242fd888e8b2b16e445582eb0f5a323c1138633190d0f1615b83c90d420c6418f869f0cfe12ac09782b1077230540b1882b0b6e0f4461043b99dc61d8a15bc6a11822164c15b8c550cfe12ac15883c51de63dba15bcc110b263c04393877300a20f3c1dc4075a322303c8c281a1174615c48588b9f00ea45cc43c8b9c80eb2e5c2c9805d17320c9418f83230b5e165c2ca82d7175609245d38075056e089c3938aa70ee617ec1dd4879871e42c45cf8b970d461a842aa887917563de425583c49ef3164c02e86a11ef219fa43ccb99172e1a8c18f83230ce60adc16b9199115621e42db918aa3330f0c5cf50b18d461a841c490b0a31b15f4350869f231946563478ba8a3271a245d55115891a1a146304c3b8d3e1a0461d8c43091a4452607cc0f186e45cc8c88c3d0b5e31068c18c46981f078c5cd919318720f246078325063e06842b88c23232a16bc2d885950492310411387c9232f17ec56051959846303c35183250d420c7c2aa91950492310411387c9110217ec2db888ea32b41e43198c4690f30c9418f85f7044e092433d8878a3271a8c35081a10712464461e8571216146462d481e2a31f1a143458c7718ce46362468666a31718345d3452f87ba14ba8c2c323063e0b5427981e320d646142cc84b6a313460c632918798ae0f245d6518583420c8c18f82d503c615c483586a30d4215542798389096d460e18c831f0d3e0f461b986d2878b0f145d08c590792312a1e2c3c5173a0f4462443c5878a0f6c5cf506b8d4241aa8bfd17f187146062488666a2ff1a3c630517d988e1a24647517b879a0f5c62451798d12318a353c64b0b861a9a8bbc59f0c2d30ee34486871875187e30f8c2ea2eb187c613859f185d45ce35186a103420e1c2be8554a2e31e6c8b7c68f18fd45b63b98762a2d715747f047c9844e1f228b4cc5b189a0f245d151678aba156c6294fa9880e15847d4845ea29f0d0c8a7516583fa06b28b1c5791c9526ae8b189c10ba226aa8b1c5cd0b9626b28b0c5950b4207828afc35f03094576017856107311bde01785870dee3bda8adc6230e3d4566016806ea2af013c0375155891218427f4cfe91455454e2888498a137005484d5151812a085281fc35f207d453e36686b89c97142c2648e4a8f771eec82e514d84ba0dba1bec3430d960df289dc2e106dd406e36c84149e2b07a478a8d28806701440194fd9805a3f62231c32f2275041e0838462885f0d642174f2d8a16406a125cf2d0495074e1ab81d29d030d5c740514b86ae2a728a4ccd907ae33d289dc3392275451e0de8046824b041409251458af20ec28a1c013001202628a0c5a70aa940a620c9028a00b40141d5513f868e1af289ec31b06260a9a078c0f1022144d60d09134a2770cf453851398bc64262797c38d0aa2151c7975137871a15442a3867f096d44d60d28212a267145c210412588ce0492898c255148d3ae675c83a90dbe15e4155512f8ada15c4153512d8ade0eba802c04520090a661a282989923036406a80dd19214376180810d21b9448e0d09122a257024c01251298a82153c2f9412584e60492893c19503262632816c3452059449618d80f6a247068c0ee51218aea0ea2814c5752051011e0848046a23f064c4bf511d8a3a065435d818f128540161a2803f0086401288dc31506021bfa88cc12b09a612ca030c05f00c241d288bc969049e256288ac5450a72199a838c1a1034e154c2a09070a097131425d8a1285530aa4825511385d22502888c32d0662258a887c2eb12fd443600a8009022d1cb6713872d1a51442e6948e7d1d191cfe32a873ea21309ac87051078bea43446e550f58af619a2868d0f521a22c2a87ac65521e909ee17c82fd04f543168628b0aa20b064446751038cb6040c654509580164252880c19115d942ee18081b703b9370e0c88dc30d7643ec6e190ba82cf0cd42818166a1df0c4c7ce4dc39b8643961a18f16a1772acc85d90ee8e8f43943a3508386de420c3ad50ff83222d6a87dc3651f39370e0c88dc321f611145a650fb9b8643e60c88b589b8742d46e150f7a0f6091434d42359ca208d26e1c12106be370c87b837785fa0dda87bc18b13ed370e13e90f721f243ec2e5825f0caa370a87ec7c51ccd43ee0c589d0a1f3062c51f50f78316048451e50839c8e420a87ac6531609370e6e58ea71b8543ce1188da6a1e30cac14850ef8c263f246e450ed96020b8459650eb95320b8455250e986621aaa873c40716bd439619b90c6884f109c78746478b46191a85fc539217d438e1818e2ca1c307a419983109e1f0cdc3564e8f9d1e16fc78744158692105286fc51316a5) (q (ReplayFast.packedGroup 6 0x460c2348b910c323bf2061c04103ae00ac5d181d5173601d62bd919480b71684351842b0c2e090c5c740458082075c0158ba303aa2e6c8b985a5232500ce02081d700562e8c1d98eec80570f3c02081d700561a8c35080330b02163c2c58c7918ea19fc0e68616806701040eb81d5005630f402880330af615f463b8c4d0d0a1a440178c7918ce12ac7f2876d17dd00ce02081d703aa00ac61e805107661a842798033189a00bc0228c770d0a31e47f287750df201c43de84ab029a2fba022c02f0082075c0ea8c3d0d461a8434f90f50cce06c4151846917b2055c03886f10efa45741ca8c73080a17ca019c04103ae075461e86a10d3e45cc2d2918f18f100ae020802b22e61694019868f0d261a24637918d191500ce020802b22e616940ea8c3b188900ae1e9858700a201040ea805b0056308c61b8c4300ea06dc0d88033008a3bda019c02f0f3e1e8c3be82dd1ffe01bc20280c101a203245d98f29178900ae02d804103aa00ac01980c318da03b40a68bf30d1212ac64540ed87a6014437b861923063232061c0510d421a7c2bd80750546030c29786f10efa199c23483fc818700cc0ab814d17ae2f2c255868917c101d6350869f21e900ae02d8c53005604fc0b18157029a312c5e98beb09223aca015c05b18a630941e9858700a23f943ba87730df21e8c03880c30f3600ac5da8c4f17a60a8c01e405b8082075402d868f186d016e02081d507a60144017805b0f460b74037868f01ae308a02dc5871dee1a3c022c6191881010603a82b7053e30340228c1100b6304c8b5879f0efa0a7c15b8b97008a30441ee807500b6304c0198c150dde30740298bcf00820ff4234816d053a04540768be700a21e8c16e81490a5d016e02d8c150dde30742538681183d016e1c486a309ea13bc0d08687183e191c2bd83c6808b0a7c03a82b7008a304c1c381a10afa13bc35184f50c8e307c3778681183901168b98045053e2e5c03a8c0d056e076c1d9805100b630541fb862b01b63d7c2148c1b0b3a1a1c60f43c78d1a307202dc6ef183a156c1e9805122e601141328fe101b6306c3ce87a30b3a3b6416e8c1f00b601bc0398be7005604fc5e7829d091e3caa14fc3c70f3a185403a829f17320adc3778ba90d021a345d58ba107ce0ac41688f4917250f9e35084a71cfe2e7c7e78ba6878f01d414f8b99056e162435184f509de06841e38b9d070e15f431586ef1752156c34085ad1756191c77643c780ea0a7c5cc82b70b120f9c5d4868d17421a045d58bad0b3e0f1c2538b9e8b3f1a8434f8ef71f2a18645d386d305f239fa1f3c6ef00e90a7e15b829f0e4e0f9c1e9916c87cf0a7c30a879d0e4e0b74390877d056e162403a86a10d3e0f9c2d887ad22e615f41c386a309ea13bc0d0859f0ab6318463686470d0e322a2d8c6ef0b6230946148f65186116c68b3804f0b1216c401783dd073214bc77b8f950c3a130430c8c6b18b23f9c63445b198a61a3462543fd8aba0f747bb43e7853e18543ce872705ba0adc2c480750dde0ff48b9859f009e15642ad8c3118c231fc1f18fef07ce1d545df459f87c616b4315917487fb01d4377829f0c2a1e7439382dd0e421df415b916707c616242d683fd0c5630921fec5890b5a013c0178fff08a201ba14fc2b707c601d4350869f0f5a01d415b829f0b3e0ff43d182dd0b62013c03a82b7053e167c3ce8ed91eae3c3410e8c510b7a1d8c62445bd8d4645da1fed167009e3d5c2c481cb05623c3410e861d0b5a18642de86810c9a00bc1bf8f0d04b2087c0278f570b12072c0ce91570de20b743be8fff07fa3dda326c6a118aa39fc62845bd8c2632121fec64d0f1a0ff42de874a8b3f162402781cb05621a843778c310d021a346198c290cfe129c2cf8c268ddf1a8434f87ac853f0adc03a86a309ea1a84277869f03420e1c2be829f0f92191c61986810ddd1f268b9804f0d421a7c613859f0ddf1eb4618459f8ab61a04619859d04ca30ba14fc04f056e162403a8f570b3e18ac06d86ef053e0a746428bdd0ab600ac3c8c5ad1f22455a377c04f1eae15f41c386a309ea13bc0d08791190e191c62f86ef1fde2ef401e887918f91e460278f570d421a7c34087908b3f0adc8b9804f00ea1a8434f859d0b3e1bbc7f7888f0f92187434088ab154e00f487a8bbe954f1a8434f90f518fd22ae2be86a30d3e0a7c0d88c7f177e10642f947c9856e01d43e4859e911f013c7f78bc10c56036c037802b17c20a7401e800310f33f343e4cfbf0f391bbe7df86ee8b3f45cc2ce859f0d421a7c631868118c21eb614f90f48f2343d4642461d8c4e3f322d8c02f07910ade15b807503b62e8c60b804f1856036c2d88c751eae188c393871f05ba07d4037802f005631345ec829d1e7116c603a81db18562e8c06d82b7182e16c430e859f013a45cc1fc84a7189a12a463c802f0b222fba30ec1db1856316c3c891731ef2187463c479183b6316c6158ba301b606842a3859d18f21e445f7861d008a1ecc02f802900562ee47938bd88c3b316c5d180db189a00bc3d945b1982e30ac3518325063e091c5e486171d8616562cf8c5a856f01d40ed8ba3056e0f6462642b780ea076c5d182b7079e316a15bd17300ea076c60b8ba318560adc2cf8f3918ea0a7406b8bd9005605447c643c981ae455a15bc1f522e6013c615859f18ea) (ReplayFast.packedGroup 6 0x4400f809b1a22102406a87f68acb1594421818d216a234a2b2c195031e42d441344758092008c0088111003e11d42b287ad1026194c42685150dde20c23d6c18f0f1a145432989328f1b21b4008801f12021bbe050808b1a2115961c38d5d0a9a14fc287850d0be635d42038653121911d61c38d5d0a9a14fc41e818f1242143c28685f311fa101c6ba40498a9a14fc008801f0dde05e42b28475107a219c0c789210a1e14342f9892911fa0284024456582f200441c3801f1a3e028428685150aca063c3c6883c8ddf1bbc07e90b5104e0654421850f0f1b194c42646ef907a063485a88cc8c8f022c4094565924203f4421416982d239aa296c655113505a61918319005614b42b286ef02d200ac605838718ae0e345f1849f0c8d05a618f816903091bbe156816d054d15962b28469004600441c38c5708ea04445f145658a5a00ac18c8323004600442b286ef113604441564565870e315c0158c0b007215941c6849f0f1a09f43cd83c11fa20e5a3cdc79b09921e423cdc38918ca0e1c8c347919056063c476478d8046004408746ef8056302c011801104fa0a2c08a8be28a5b0e1c62b838d07de12646388471124214b41c4838d0ddd1e061c5838d191a13da3b6c1930fc51bbe259812f1e5d174e1c583871ed50fbe2e986ef0b6e0fba377c5250b7a142c475850f11ea194c19e84f90ba614ac36786a90dde1f1447384891c8e10bc44047678a1e1a7c735476587120e1c1f845d387120e1c1f885d28def231c0c688368ba7174c1f7c6f707de1d2e79e873b8a1e149237bc3ef0b7a14ac36483f5117a23d437785250912142c473888111d610bc73e8f608ddf16f43fa819111791a4e34989070ba221c2349c5c90b96217a1f7c5bd0a9a14fc1c48551070e0fbc29586cd0d9e23d447885250a161434475866711c217ac32985c91b7e18ac712468d90362084426883d04d61f02100cdbd1b22080468b468986ba3baa2c5c4290b76162a341c343067e429a2f7c1fd2015162e2c585ee8c4b1c640c6873a8b7b16f4312464d92521964452464788ea0a2c44d462587120e1c3128cd90786339a312c389070e0f3c1ec8dea8c3b0d940c346158a1a3ed22f7c05d044e1ebc7ab45d38a8e14fc2dc45bd87c20e241c383d50796335a2d8ce47085d167e1b281848b1f10bc489457d87120e1c7e345778a4239aa2adc65311f914ce4188435106d14be29788f9089a245a297c4350882241a296c4c51079123e77f80be88bb14e42a185ee8097012c065845c829b01340a6445f80a200b477a43e78abe16b20a6c02d029a01c2002c40900090f762b19164878f0dec1b983430da10e662af8fe0872f00e41cc43958a1e453a1c7cc470d2631ea1bac58901b618ac3c842cf8c36175215bc09d030d0aa63518f02853f245c3118c2c80af015c2158f4c841b1a842d282ce83770c7c0c241b998f61a0464640ed8d0630c2068c6050bfa2d8a061c3cf07862e7203acb9f07b23122034cb9f18be309c62e8053809e0dd2020c6bb223a25340c689948067188c113842915a500ae020803307823aac019802b0082075c5cf83e318b500ce015804103aa075c0d080530af6032461c8c5b006631248b985a522f100ce0d0804100a615ec064802b00d231740eb8c5b184e18ac01980db03aa30e4351869f071e0fcc03a8405081217cc1068bb680eb157401783970ece1dac3c086f908be01cc28e813f02c6055c62c8f8517a901a602081d700560684029857b0192316c613862b0d4613d435084ef0b8601a420e83f31892101c4708b5f1df218da034c033008200ac0d080530af6032461380db03ae316c0ea8c3922e616043cd87a305ba3fdc0398bed027e058c0ab8c5917aa12347594053806601040ea81d7034201d402980d10b4e03248b9855700d203b431285ad0f3e1e8c3be82dd018630dc6128beb01b63fda076cc2b189a2fbc06d802f080e01343b240698952169c03483f91d61034602985c300ea00cc015804103aa075c61c8c5b184e45c406d80ec818700bc7674053805601040ea81a10186014c2be80d081db1e8c16e8fec80a7030c03a8033008207540768577037606e461f8c4f185a31fc8b880db0f3e1e8c3be82dd07fa014c7fb807308d22f6c1548bf081db030c015804103aa0684068d17f01931a8c35083892281030e015804103ae1a8c35081a118b631cc1c485a7019101d6019802b008207540eb86a30d4206842c0917300ea030c62d8c73071203262bb8554818701040eb81d5005600cc2c09173034201d406186a30d42160c06485770aaa0e241f98c5f11e218c463240c9a2de30fa061c02b0d4613d427781a1018618ac2c28c27186630b41c485770c8d030e015804103ae1a846158c5b18e6188c1c485771fc631d203ac0750c521894615407589ea13bc2e1841d0b021a8c35080c3080e01d480f855507123f6a061cc37189a1a3c629407589ea13bc2e1841d0a5a14cc0178407072e1d9c3b587a90df2174c061858500ea31846218c8b0d26129c63640758ca6195403a40c3987a30ac62d80db00e6058c0a68c6709522fba03ac4ef09e62be4578804589961262019c02b008207540eb86a30d4206845d18b9b173e0e242d380750aa900ae0158045173a00cc02081d71746161c0ea8b9b0d421a7c061868f17522eb487a86670546))) (q (q (ReplayFast.packedGroup 6 0x3aa46848e391c2a36dc1e78eee871b0e2c3b38389070e0fcc1fa838d07dd1026277852887eb0fbc0118011003e15dc18c86d30c6a039c2ad861501410e3632680230a7e0e242a884d50ece199c37b84751c7210a470a438b815a0a7e4108023853e0e2c011864d01723c6a14fc4550716008c14f80ad070e10243eb8e49071a10947eb873707e9153619e817c87170a7c0568455071514ce28c8d288a5f34d48798dc88a5b0d74745445586be39e4011438d815a063c299438b831e1db213dc2f9078d07ce1ac8f1480470e2c2be8023053e0484368802302b30d0c73b402380460a7c056876d053e063c056402389120e341c5845502b2153400f81f3053e02b41c484090fae39241af8023002215441c38e4507e6043c1e3827b064e0ca41a1868307ea191c27d852d0d5111562be838a8813063c41b842f102d0fd60c7884c87170fd42de829f071a0e2c1c38409210e407426e44098812039c1c68159083639aa204c3f5053e02b4204843b0ff9102614f845501590fd614f901d0f210e3614f80ad071a1a343fe844f11f10e3642180e682b30a7c056854d0a7e1a7c29781590be620f41c6883118d10e3614f80ad02b214bc41e869f0bd610d4418838d10be07f46144159853e02b4204852f0b7a0c6418f84ef0d3e0e2c1c3841d0b860fd442d88f511ce0cec27d86ab0f8a391c217888102b20a7c05684090a5e16f418f831909de0e1c1c5841d07ea239c22187f487eb0fd431a8378881313bc34f854d0a7e17b47da84088d2700ac5ff8bfb08e2301a297c69f0a9a14fc2778387071614bc20e85ed053e02b4349843b070e0e2c277841d06320c7c14f837306f218d418f8389070e41441f987908d270c6418f829f015a0dcc0c79051106d1a3621a84430fed14be14f80ad0a5e10221c6c02b09de19341c4838b071a30142148f968bd7247447c85d110c514be2be883c8813153434f853f0be613bc297429f8c9a153429f838907de102436786cd0a4217ac2f686150d2639ac62e8c7d08520a7a2f5c5eb0c9a0e241f784090a421b343678387003e39ac18f918305be457c828902b1d16076416682fd0992133c346878d0f9117ae1a083ef0812148436686cf0a9a14fc43880950bd615dc2adc3250f5d102685a85290a1e142c29f85510cce19341c4850d0a9a00441c3801f0be6028431c86931c2234ac7178e051c6610a4204855b1239030e1e683e319ad01d606180748f93062c3fa47819cfa1b820b4c1690f0119363e480ad0c9a41e430a86310dfb1434294464d8c9a41e43e480ad0d9e15342a38011003e1f9c07386fd01411f9e3f387f7003e004404d8c908fcf41e43e480ad0c9a1b3c2a685470dfa1f24056886d0a16206c2a6853f0022007c05085f301ce14fc2a886671922203c3f388010116174443ac6531a4d21b683c87c9015a39bc32646fd8dfa185a40dd0790f9202b432686cf0a9a151c1a1881a8c9b1f24056886d0c9a1f7426883ee90db193443648719cd60c64192802b042121b63e480ad03220fbc0c684d10fc5219e05c90849087004400f80a0907b20f447c844711cd20f621a843b11c120c61c4838709720fc2413d181054920860c78195104d206e11f861690270d0473b48078aba00e474947c98c9a064c0c787c9203a1f8a326c54d0a8e122430b452d8a5a1932349c693127221d42e6890c8fbb1fcc0c588268f93064c0ca87f28f5f00ac109478da2f645a235bc02b064a0c64109452f87160e1c20e852e8c8f0e1c1c68511093d02b632380ad11a5191e3d785d3871204ac7d791368b1f0d242f186b68acb14542e9448b843e1c020efd0251f9502b62a8853f0a8e1534056892d09160b7c0ef888b0bbe227c19a86470aca163c17c88b704d60a4483e87408acb008c0088f04815b122c2ef889f05f222dc1358303015a159424582df0bbe227c32386cb0e7e24ca056c48b05be077c44585df113e0cd43238023002221b40f4830305f2043c45b826b06aa02b42c7c387071a192c32a865912661f24490448b891624cc71685510a7e151c2a6892d091624cc1a181df1116177c44f86470046004430785fd1cee210c08782f11aa1122e2ef889f0a12077c4458e910f8a391c2c741df83be177c44f86470a7e008c0088551091624cc33486551afa0484087448b8916077e2ef81df0bbe22dc1ae85470aa219fc33d878d0606210c0c58807017237623c6c37306861e320efc35d0a7e004417c81cd06e639ec18b81c10492077c31983c68c8f191c42180fb113e210c0c685df11a51ebe0c688428c8f191c44f8765860203e4095816e8c8f1d9407c864711a612e4081892105de0e2c1c687af0d3e144c27b47c98a26127a3d7c93304fa14fc2a88387071a19a432a87af0f7613e4280849f12411ebe72e867b116d1eb636c8dc28f1b24cc29f8551113e19a432a82e51bcd1d9632384cd1242040c721889e884b0e2c1c385e9012a1092377c3310fb9191e2de876511d90c5618a86fe8a5b194c296447582d2012428585130a2213bc1c581450a9a14fc008801f08ea191c0bc8565014217cc69586ef031e204c2e8884c8ddf24cc2e8886c8c8f11d4008801f0aca1e34050818f0c8e344223ac901031e20c2024c16900460044088804908ea159428686ef0712358c2a68547216a122437b84290c2e35ea377c3871aba) (ReplayFast.packedGroup 6 0x68c1eb855d0c5600ac27a84ef09e600bc06d804b01da18c46028f951de21e7c3d18f970efa0b740648f7700de15cc349804d09522f92076c3d700561a8c4d084891c420344602404b81b602ac019807107ae18ac35187a5009626840768e2104860392076ceab16c6317c21680d101722f1a025c0110c56036c3d2802f03460f5c2ae863101da3e543cf87a30efa3adc16e8397035e012c039806f01fe01347558bc717da2f5403d803b018d03b67558c5e80e300ac0f0406980562fec2af862b173a0f8c06d802d06ea1e940348c10806f00cc015832509ea0c64277869f0426107401b8bfb189a313c0cd856303fa01c453d8a7310b217140f08b9d041a00b462a878b0b0a19d47e94071989a0f8c5ce403789de13d420e8033005601c401b857f029a00440a7862700561a8c350840707ae2d7c07688dd0c6e301c2aa859d0d0230220a7c01100560c9418c82130d461a8460081fd080e18a45398a8310ba0f0c31b85950aa9053600884ef09ea107401583250632084c35186a10b0215540a68c0103fa101c42e414d87ae101c46e4037806601c427784f5083a00ac19283190426053401b85850b120f5c2038a7303fa30241068bf6829b00ac1928319042600cc18f8c0103fa101c3148a7315060f0c31b82b718b500de1eb86270ac203b4203802b0d3e16b4749879f006e1df45e68393054211a42fa40ed8c4e158401c81fd1f8901c6015869f180631cc31580390ad20f5c03880ed1dee1e7c3be8eb7072e06bc234901281db16142c48003041a3062038c01118e600ac35186a10afe31fc03885810b1215540d18c1880e300ac601856900723bdc3cf877d1d6e0e5c32c81ae8067076401940699d563122029c1ff175d00ce05586a3064a0c7c01980530b3202743198ed280a706ec015832506320c7c277869f035a0924109807100a62e9c6358c7d03720f843148857029a29e2029c02b00d22ffc60a8ba100a631a2034c02b0c4601a45cb8b95174a089c0fe8a4b109e0532034c02b07c2036c0348c191806089c2c6804f1fe64562034c62309ea13bc07690b10ade16cc20e90e700d103b6015885710fe07f41138bf680e300ac6148c0d17f230bc5cc8c2d0b1a013c1f085bb0ac601c42578c3301da19ec0ce81cb11521c8433a879481db1a8434f82f5214e03b2038c02b17f200b40278c2909e612d45f4906b029e0ac41498070837712a40dd4287805a16420a6c5b3216101a60158c11189e2e745fd8c5100a707f4029403381560044034802b0d460c943508319063e00cc30c86330c6a16bc2d98249042615540a683cf11c6215c43f8605037230ba0a6cb9717322e9c2c58ba4806701a40a68325063e0aa41248287079e2e5c5cc8033174d0a1e192831f049200ac0688c05174e306c643802d01b21eca068c0d1232e2aea0dcc02b180a07f463e41ad8c6a1ed2034cc130d461a7c5cf8c27009e0364034856b0c6a3eb42f68c5f03ea456a034cc2700562ff43518c5d03fa01a43198f02829b41ac16881ba8157053463280ab079e2eb2055c1ad18f6053463280ab0056302c0ec8c21175a30d43b1802d0eea1be41e441ad829a31941e680ab035a0834610802b1816157c0a68c651ef2167464487a7186906b60a68c65175a0f4c6478287184206b415883b8835b053463283d30056302c01685870abe0a7c1dc81b91fca3b6c0d641b983ea16a40dc83d30056302c01685870abe0e040cd869f0cee3f943b787731d6e1e543d181af0b8e0f9c13e8c830c323a9a14fc69f0cf62c9a143c14d18ca30d400883d30b0e00ac60585a90d420a1c1f381b90c42189c64482c919050a1e1e9802b1816014401683c50f45053618f8185029a12a4638414d829a13cc25c84b5029a323c343900718f5053618f84af030902ae0558c47029a41ac64786850d16323414f8c70829b311c01586a106321a7c1918c7b071e1a3c8be8c71191a19fc8498539050d02ae0558c65029a31ec1c7917d094e31c20a6c2d7034602ac63280c9188e00ac6058bad005a0c7c191856d0ade323462b85f90e361da47b28c71094e12a416c40ab80220b5c0d18c470056302c35183250d420c6419180ab18f6166c2aa856d0ade15ac8978c8d230e320c61a8213051207f452840ab87660b5c623802b18162eb401686a1063e0c8c27983d30abe0b4c5fa82d9029a1bc475b87bd015606ba169c2d705a645f216bc2b1188e00ac6058bad063e0c8c61082d705aa12bc6328f6f0e4e0b747ec84ab18e10a7e01586a106321a7c191856d104e429a143cf3509220a92055c02b18161a7c13e8289050e32340558be282d33cdc3038af6823b11842648498815b004410b821300f63aba047c33d0116393203ac321062e0a92024c011011e44aa011c36302520bdc7fc40118ba60124008802303221f72024c01100461fcc0c687e2803f02e41b28ea480330d9408e401180460e34024829f015a1d9c008853f053e02b403a85510032199c00f407580461b4a00fc1690a1a007c21e807480330a7c056838d0022008c369801880eb10cc483401987de142c3cd8e6a80230e2c1c683ef002201d400c857680eb008c024c8bd031a20aa00fc0230ded00661c4838700e9004630c8011003e039c00c85650a62028200cc64d0a3a03042a3853f071200642a884890a52142c3338faf0092)) (q (ReplayFast.packedGroup 6 0xa860d281a706e20c9a06ac2a90caa0a82050ce7501aa02841b8c371224502861e2833f07de0084007810f06f60b7c19482f907ea02841f383c910920b2440e85090d5a09ac3e587451e46047c41c43c98a9e15041e485ed22520f462868e6e879303ec2a085530cd2003c00e8d711a920f240fd83d0814315042a986690042003c087854f003a228c42886fd0be6028444b8e4b011621d444c43f58042003c087854f0a82068400e83fd07ea214437e85f30142225c0458d1487fb06842a085530cd20b246d143f58a82154c33481a101f6350469f83c922510fbe0d181a107de0782123c0b9048d0fbe1bd82df067e0ca42a085530cd20be41fa83ef031e153c2a081a3034234246e58e331b4636dc0168f8d0bda18bc71c43f5913a20fc1cb892f116603ec284826b084d0fbe0c782c887cf21cc15b88530a1209ac32a842687a3028468743c9831e1bf41cb43c58346068480740d5801e0074060809901ba0f1406a8d18878b003c00e80c10132153c2a085ed01aa03042a785490a82068c0d28553003a34341e28249091d0f163188d1a877306940d38341064d0e66450865512690e5e44e8655125d0e4e2f4834922690e3e1af838d868639d21c5c10310310e260c7818d119d05861c4815502be058464d43898712334c0a98ca0871305740a88d4e870f0d0400781a503420074804913486eb10bc192ce3f1db90c8e0c688d8862f06343f742e7802e00740c1818506ca02fa16ec18b0322208a16cc89511aa430c45f426184b6098443742d784d60b843e042d385a60b8c170882285a72064173889485a3214432a88728593206432a8848856f214407d88108553228c32c89248543194c44c429f84d64352149c67b130d09964d5895912c217244b1424b8496116422089488497253c2218a3281ff147407f8487145503fe220844d144900ae01583250ab6084431880fe84870d7c76641cf802600240e7421b86ca02e40c0420d849e3b720e7c10b016a060a0e5c56d0e9106ee2338133096906e68af81ad1bb100460c38011030906b603d803b0021053e332849d2131016e2ce8e9d0b7e016a063c03f20520ec42bc86bc80230044063414d802240fa08cc0112059042e008821a817b004405e40ff8022092a076c0111fc5036e0088608819300447dd40ab8022042a038c0111a0101be0088f0880d3004432e405b8022046202bc0110aa90096008802480a73ac42a18402809b398c506818b131900ce2d887c480030004019404b8022448c83740018d3e02ac0008319063e012c2d983d08097004401586a30d42448c2aa859b03b900de2b586350bd900ce000802b03c900160158bf8800300ac000804d000a157c5fc400580a600040028033006e012c0268c0d00ae1e8c16e804f00562fe406c915880af162430f85ac80a700045cc404d80660004615404b806600046158001009500de615804b181a00dc61383b90d420ac473f867b186500de18f82b6800b001418f8037030d012e1f18b98806f0c7c0fb82cd030900160008033000a187c6154005806600046158c2f000a309c0158bf90abe09940288b98800b00ac5fc819b185e30ac2c1855f000a068c34f80c907ce2e643cf8eb7006e00b40d78c250af215d46188c2d0c6e16ec5b788ef0ca100de0158bf907ce1e7c75b877d0abe1a7c01c8e93080e30b41fe81af0ae611a479b8c30800b3aac61583cd184d00060028037006602ac015804d0096014c0008ecb1802300c5ca8bfd07c629e42ac8fe10c6e1e740f08ed900ae01a45e14001805601bc776855f03c201c43cf879d1d6e3b643c58001005a2e7c1328f4d00b62e9a038c62b07320f9c33c820d18c501be6398ba318b6036c2b183cf08bd014e02580370d461a7c2ba87550bda17cc318805317462ee462d8ff118e9014e00880530c3200ac3508eed10ae29d42ec81e10b02073c1f38a450f3e181475b8e351779014e015806e809700dc01586a30d3e012c2ba87550bda1864318805300df2e545fe8baf1fe23012029c1fb17722e345db80db0f49012e015805301b6012c6018c7320023172025c05301b6012c01f802b03fa18a46008bfd0ab201441328f5f037210ac5e181e100d31a8c2d082430c2d014e0158b9503fa2e92026c0331d5601c2025c02b0096014c601404b83fa07ec5dd403780560c9418c82110eaa156a002c033005600146008c4d0ad200dc0fa8ba307b2036c7fd845f009e316c7558c16806f00cc0028c4d006e0f645d1403780660014626802b180215a401c803701561a8c35084ef0d3e13cc0258c67009a17cc2028f730ed61b8c0d7827d0cd231dc24c847104fa1a8434f866f16d2195463b404d8066319c0158c010ad200e4277869f09e615cc7e08c771eaa1dac3718f37035d012e351869f0096186431185ed1d0631d2025c31f030a03740158c0100721a7c026804b18e901363188e8f09122682025c4a917463bc462d4005815600dc03483d70aba18ac015832509ea0c64277869f0096107c10885f10c62013401780db06ea00142c18ef1090a2edc7558bb0800b00ac6028005177901360268ba6809702ac019803700d20f5c31586a300e2012c02689bb174d01360158b9500721574351869f0b063e54403879f080a1df475b8397201606bc0fa85f30ae619645d4404b815600cc01b806900e2) (ReplayFast.packedGroup 6 0x154c11482ed064e107c1b4836b032a24bc891830105f60aa43348397116639c46db826b09161f1220fc38d064e0d2c11482ed11b243bc89a85c3083d0c9e1a4832684cf025482b4229871a109c29882a70a3a18642a0800f0a523c64285838d069623240d080170182109c007802104ce1ce439e8eb70e26066409f80fd0222350c8058d5c802f109c10e854f0a92068c00b801d017e185c11444278696109c36981a7834a069c1438424884f0d2c2138349068a0aa436a82a711b2230c215c0331ce1109e1a59135064e170c36a82a711b2107e35987c51c8e107a1a5c341226a0d2c85a86351fb90d2e1a091350b860d2c1c784270d661f14723842b04b2062c73b8844885710bc3fc4229845234ec1128db4884f0e1c40582591269109634f90da8727068c296838721950e3601b8855071a00dc42a836906d60e4c427912305f60c0442881a310a609ac2a785490aa6218433f86170cf610bc3028db30fbe087c3ab4393806e215412381910fc90e3e2a78541034a0684108900d22690c9626d852486470654495428786960a1c46a8323064a0a841c988bf086e230a192c24704bd0c8e1a5828704be091c2a785490aa60d8c453860f071e1092143c323050e0c4c1a5825f0d3e153c0078021034e068400e9123048e0d8c7c482a10a1e0e4c89a84030d5e0adc18282ad022205147a3432384be091c15c832f22460b7c76e875b1c8e10bc48a842f06c641ec45642b9832a063444388150a1e0ade29285490a82068c0d084db056d0a1e143834b04be091c176854f0a92154c308832311aa21ec46183630bfe19fc15c88a68647063437e8322850f0a1c12f8099048e153c2a4860f1b92154c1b1867f1b9a068c6d381a11b2a333401685911b0605fc19242878132097c1a5912305f6091c143438989b614aa143c28701c90c960d1822907110a1e2a785490c22154c0bf867f050e0e3c1c4825706490e2644685fb11050a1e0d181a11b4236d46838d8f050e38ea176c2ed0712208a1dcc3b9006d0c96302891484bf02641a587ef04be20242138353065e02641b283630fd21fac17483251cb1109e04c834b062e3e743f044258cfe19ec6e3441f885e230a1fac2e104d643c2193c5e3226902661938099032f441406081971dc90fbe1ae83b88647211441984371059097e007801d07de0c8c12f438f91aa17f443d43278a1e3d04193409981320e3a1f7c1a503420e3c12f834904210e3e0d281a10686084401b43278132030434f81a5034e0b9c1c7832702fe34321c7c0c1003a0c4c866902a86971a7c1c740998182003c00e809906470e4c04d42a9912a0dc4153c41f07de0a9c7d18541001e00842a981a102224122153c2a707de107c1b38541001e00842a98669021e0d2c1fa8e4b055203541308bdf06c639d2153c41f06ce0a9c1918faf05510c8e1f783451f4641c2153c32307de107c15383f58a82003c01085530cd2043c72580d507e90c8e20f8367064621221f7c2df083e0d9c2a0800f0042154c0c681911f5e212440e87e10a120d3c24488151f460c14088866710720fbc329838d049e1bba20fc4d10a92154c72e812b0cfe12d420ec4eb0a490ff60f485ff0f8e399a1fac2611aa50fbe0d381a11f150f9e8658248854f142419781a5034e06841a282a7054a192c07c86a90f9e1ba41f282108733142c1cc43c98cf620721ccc4d70a490e360c688108717133c2954371832a227218cc1910fd50bb61c48195107d0b4e434824f110d091e0d181a506ca091a168c1e90bfa0aea164c5490a82068c0d082b78b720782130c261071620e2130c0fd01f6226212fc25f04c21f9412e880884bf1fbc46a825f10a90aa61698893114e0bb440e42a18542213c43d825d11190a86150885504ae21ba150c24f04a62352110ce470e02088436242298bee14bc11482271a65071e38581c6806f0d7c01b40a184d607ca022c483082d00de2a0855301421a7c277831909ea391433482a905420dcc1bc86d10002186415b803701aa0b240229027121210d448c40459c8a028434f85410aa619a4154831906f20a843688619006e035400084f509de13cc02242c9814239142a085530d3e19a4154831906f20a843688619006e0dcc15b84fb01aa000427a84ef09e614641648045a252011433042c98caa0cec34f80d5000213d427782c90ba2409c44b42c98caa1aac3e28e4704120be44494045a2521064022403780020f0434f854f034606846038c1d186207ec0fe8bbf18fe44a401b8405083231dc6298589100d0ade2a085530d3e19a42a4839705f219fc459867b19150a86050831906f20aa472285410aa6028434f866909ea13bc2a786cf000217b416482a1056e24d420e839b0c52035461842c98a82154c34f866909de31fc33580d4856f15042a9869f0cd206842e58399180e07f461842a99c8a15042a980a10d3e19a42a782d11862323415486cf0bda21bc3148c7e855339142a0855301421a7c33482d110e63234000885110d21b4427d85190b6e3a4486087c505f2391c104885281430e3405042a1854224d42e68908854317442e589028143028415082b706f60cfc2a0800f0042154c0d083c51e0e19a415482d105920dc46a181fd1a990dc61b881fd02a232f21b8c15119990aa60d08dcb1b460aa46be42b785420de2154c1fd056d))))) (q (q (q (ReplayFast.packedGroup 6 0x472112cfa30449091e7d0812b1ea21184116c4b30b460aba112c247044a08b44918759124e14140c887ff091222144878241870a0e0c120422d848e1cec1238525045a097c123816b09d6043c1438191101908b612f822c84c30634414425f84c208940b584bd11de3d0c479825f1cba3d8445487c51c8e082c4724261848e05ac47482610ffe149427584c710760a1e0558f4502563e7c259426182d6112c474425f897a1304414424d897a23ba123c4b909a21324116818d107508b61128197845a3d0c0878196845b063442342258a0e05ac1a9814d039f1124472414d870a0e0c28d814c8343133c16c8f310a55065e0c6884a82d7065c0b5837f070a0684338891b121e14040878f610ca612e426087cb045a20d20cbc1a1032e12240b5838107060d4c28d81cf112210bc30287d90fb61f7c3a786e70ebe10c4052818703060d8c08d88b90cf60ba416282c7060e08941b741cf8a36065c2448faf0a1204043eb842f041621da0cbc4cf032e073c12342498742126a123c73b1019065e0cb81cf832205aa0cbc1970ce21ffa0cbc50902d60e141c18f610f8a13a428d87fa82d7073c338819702d6146c48784c1203a20d20b5c1cf0486065c25c8d390a561b3c123833d02d5065e0e78243099e0e2c69c86cf032e091e48d890b086e24da0cbc671032e146c0d6890e832f0cf40e7838b0d9e133c69c824302d719c41188385070613a40cb87c502d50906217851b048108c62848503124d073e0e781a111b5073e33888cb0a060dfc1c281cf104a136c32982bd0f9608b63c3847f01f2083e0958170839f19c446580fd0a060dfc1c284c1057a3b9c23c41b9897206b6284837f070a0af43298ee8834b143416c41a3857a232a0d0c50f05b106663db869882d705ac7468922832f23ec19e816b870a0e0c28084e9212105361208e4e821f0dfc1c286530a023ba47b0410b88fa1384240410187060e143a940db8ca6196457240d5865a4532068c4fb07da3632064c35b20320b6c0e683210ce61afc12440bd84360342056c0ad01f6040c50e40ad93de03f4579407387c601ca002c005035902ae00281ce80b7001402d4011800a004204dc0050371026600280ac809300140244071800a0532035c005216101a6002810a80b3001405e4057800a036a027c005019100de00280aa805700140384025800a01a2010c00500ad00760028024802f01647b8400f86b23952002c02b000a026400e803710aa1fbc19c800f22460bec18088a7112a3da4467824710f607a428c8e80801f026400e80370fde21542a7854905da12247a1887b0542235414381e9030e455446180a5049a394411b40058056150400781a50042154c0d08005002e00dc1938341070e07d410990a30836101420c804f06060bf4164810f0cd20f0424e85410aa619a40078021021e068413080d51a823a646ad404f8056001400b80370682419200bd1231dca233c11888230fde23642a0800f0042154c18088950cd219541cc88c9022e440c08180d71a9500160d181a1000a00dc1af83b9068242d435b838f0c6a0782002c02b11b20cf4002809b002e3ebc41188a705d6236433d80ef1f46232200bc51d11b20cf4123887b018215042a9813f22463974180819905be229c44a86690e1e1c4413586551d6e1bcc0738083009e01ac38081e9002d01ae284833d0e0a1d043e2817d051e3c3c08083dc809f068c0d08ccb1b263694016804f00d5026e46c833d048e21ec176912306020b7c17d8895216e229a015c00506ce00ac04d82a7032a0bb4497824722460c04284820f072e0b7c377824f002d026e7d7802b048e06341b3801d0a9e15242a9867f0136143c7a182b70542183c15c8845079241fa04dc195065e0d9c459888705a619ec176912305be0c041b88edd04d608b43ad402b83220d9c2a485530462026c3f0825f032a200c72e86c90a1e0c6429382e705d219fc0b59076800b001401b82bf06520b740158099032d0ca60028037018200aa16ec7ef1cba0b7215fc037065100ae1a987ef06b2091c43d4005805600740fa834d0a9215040d1800f0042154c1dc8e4506820dcc17c8f070cd2005c33f8bd1186200146068c3305160afc449402b86a600741a5802b06b221ea1a5c1a303421efc194c35306ae229a193c1a503423d4c01b424d885e21ec0d181a501720932191c1e9046d065e1538196862f145435e430f8c7616fc31e42d9899e1492131c3dd03fa098a039c0d900e508c60c58316829f144c0a7408f8a0e023a08ec50b023908ae118822a855344848024285860e0c3a11fc3591e4908a61809052843f09e432441a7869217a424b4017871a005c00ec327034d005e00b838d043e00741898341041e3e74015409b8fde0a9c0ca880280570bb416e8247054e1fba00ed1350bca06940d08211001e007404d802b048e083a015c00f004208a411f835d00560fba114c3c5102a063c44382238d9e42d210fc017071a087c1c7822307261fa40c58e771029088e866820e843f068c0d2831306820f9c107c87b032a0a9c4434017871a068c0d0834b084e005c114832311aa069c1c788d906520d1428482a9041e08540418095117e0b642e487c50f9e36c46cf86e9043e088c0be82850e01083e0d3838f041e039a191c2570646069c1534229871a109c1a585410346) (q (ReplayFast.packedGroup 6 0xcac52940ff831e0f0407f84890326251a064c1b703c902de17c80c8816702cc05b801c81d703ac74840ff878203fc0c789de81ff10b40c7847d215a03fa23ec42d0782063c5128a2d085e1f5c724835f1ce239144f844798f8a391c2178a2487830f040c780fe88ef1b4485a4475832624fa1e0c42d215a11d40c78faf086a273451a8781078111d604b842d08e30d7c8398185026611a601580e6839307a40e4445f86b244221c6c38d09610926289824885a7131426184bb14390b0e16982c2838b0d5c0e241b9866a06e222cc3451b390c8e129832288ab0bf42fa43fd84a60ff2229c0a5001d113e1a485e30d79113604880e6885b065421644479d420fda221c443168210ec59a4443888e3db2216c18f141e10d4508442783de07c4201441f849e274a0e3c1e9038d106e027818486eb0cc41ba420d865a083220cc02b042d071e19c826b038d0fbe33d89fc87db17f45a743e785d22762161c2c3131d0f266eb8e1880df01bc10843c58b660082156c57305590f066c68a02877307b41a08f1b0d1218c40ea821281d31ad42ed80e8874317ec4f043978a7a3a1a1c9c1f703c501d603a8e6c871f168c7c3421f88ca087a1c6cf1d0965087e33e821e871701bc04c438783c2458475441898036003486b8188870b401c2584383a12a0d7c0c2807101023d6a1c0c5391f79033e0678214861f18ec187861686ff13ac81043738b2e3e1a154c3a90af20aa2116c12b045a3d121b8c04302e10dae801894b01f625da1b4c301208d0d76889894286b70bcc887434b8b820ca60408402827b2a741728a92826b04f409a801c864f264c4cc849312dd0c6627584b485db0d4c1ac914a85cf006c23380e885bb3634589412d825a05c216dc5b7206101661b28187030a04cc02c42d38886113c5a041998cf60662164c03309250b0e21a8990857f10bc4c84219887228ca0f5c533085e28ca080c0630039025e08083651f3a061c0c280bb009e064c28e8041031e25241a081ed0366084404b8435128d04067d78101203a0d041af81851c8a0dcc08d82df0326063c49f8941127a09ac1aa81c58cf63c4c6c64101832644740fa81950432040426982be820344740ca8faf12fe36343ec874f0fae1d0c38385190cf61fb44b384fd1f3a0d34095817102ea03e416f830112de0cd41358e81051a05f414882c303d6159c01881c50c9e040215fc2bf224d086688e81950432134c1644219a23a06547d7897f1b1a1f5c3a1870709fa3e7418e8313025605c40ba80f905be0c044b780d1066a09ac146899902fa06a42f182188593449c21d8990857f114c4cb42358c0a08d421742ab80ea1c5c15542b9836239b410a86af2075045600a800902290ade25e86590d390a9e74d832b06a207a485590e08543179c2ed8020851f0ba480a424d8b661772118c2310ba909060d88e4084631ea41184101820214da118c1010f1108960808792800f040400341cf814a046c0c141a3898e05ee2d5869a82d71b4c294410f8982194c07582bc8203040427e8385070606540c9816b0fe23edc244810f0fae21f41b18d8d048222ba0b5c35f021f3e74080838507063edc3eb8d8d031e3ebc40f4101821e0404468816b031a21020b5c10f02d6043c0bd8e5d116905ee087810111a20e141c182e90cf637843eb87df0ea61d7c28388ff03222014112810f020223440c8880506a60cbc1b7824f0a6a21aa080c1cf021e05ec47f8507020105ee0878911039e068c48f837f06be12240808dd9030a41cc444850902f602c4099801d0c0a24c402483a706fa184c68e4225891222220e7c10f100a043c0c5901d1081068e087901d108203f4281837f070a068c3c184c108f1040608783810706376424480a51222222428d86050201068e08783850706068a0dcc0fb05e239a20c4c04f031106b60f4800e834713a40b5c51b12210406080877b0861053605a80b1003904de05a8136821f05ac1bf8381029a132408781cf080a457c7d781b9095212ac85a81a31162219433d808b1bea01f469141a3829a073c28384d109720dfc1c281a3044a03f423c8783070a0e0c274851b035a246a112c1ad1095068e0d1850f0a51073e0a684d1099212e41bf8385070606e437e88fb105e140c07e84790f06089447b41b9829a132408786cf0346248c0b582b711d1068e0a684c9021e1b3411884b9070a0e0c0d681a30f0613a428d891a8347140c087814d09a212e41bf838508f211dc07e864b072a212a087c10f029a132446581a30372236a0d1c50f0a52043c0b588bb0d92235c21e88c4832f1b3c295414d9a72065c0878385070605340e788c511ae146c3ac84e911b63e8c3e281a2839f05340b5852b1f461b343678923126e09340d6414d9a72053469c816b039e23da130c50f0d9a149a0a6c14d032f13e40cb8526829b17ec28d8381070604040a6877b069a10c40528186832f043c0cb86cd0a0e23020cbc5090a0e242a087c10f0a1a149414784b909a2065c15342258a3613a2087c28f04c2089448282a10eb2242c0878fa311f50a3e15c828f0a1e06343b88834857310f4130428f84c205ac15c810f051d0ae630c83670da6098408f82b7887a243a087c4bd021d0a8611284d105410a9e0c68fa3107509860b5822511be34e4268826085430634417428f91e610f448d425f875a) (ReplayFast.packedGroup 6 0x1d6c06a8b71213a146c3ed800f0e6a08ac119440d899a05c21fec36d1bc90fae1f582db85b62d621face3f051d0fae00890fb07d62b6c3098b830c0a146c1a986d9085e37243ec836d0e9e379417d8301166211fc58443eb8db20f9c21b8ad087cf184c1c143b586a6397459882e921050e0e2fe82571b910de619a90b2867f0cd40b3865921490b6e21b8b4c84c3086c05c8123024e00ac06f40d581aa0dbc12b8a4884730ba45524223813e3a5c0b34219869208e204fc103013d001e0038fea820b0414084801c83cb2a34530809f8cb20fd203ac1b1060201d2043c08b14d900460f2801103be3ebc10c86cf023e021c5008a27144a09841da8a2c810f0864111809f0d9e047c7d7808704c2135416d86cf01ba346a16dc0871296194c16d90931a5d0b6e247894084c3376434f909f0a1e098210cc2191e7e251a10cc2db08a2086216dc485129d0a9e172874683bf00440f281df0d9e14ac1bd82df023e133c7a18529098a13e41af822309123ebc1bc833f054e28b44ef8a010e8e27c2153c2db07ce0e0c15389e30e8e27d21f3c9c91446287438689ee870728ec1c88a3b0bea044c4fd86590206356a153c433054d0b6e50589c5140a1c344f542ad8fae1f6472486e50d3616a439b863c854f273438689f283bf00440f281df1f4628e4019c243148212244f38a3300660af20efc01103ca37642448243014a0e8415389df144a28b41ac851b0d8a0ff43eb89cb0e0e39240ef42a78912090c15382ad067a146c74689e10f8a391c23e41df8d66170c72f864b067a14243298e91144e27c472583e503bd0ab6153833d22160ab2153c437146908de237817c8023004411b81e51e86286419e8fa314260b2c3e28e471422082c7d789fc802308dc0f280111f460a9c2778f610f8a391c7d7842d04160e0a153cf430939004611b81e500220a9c7d18a26854f3d0c516848913be11e47b0429983d2093c7c7401183ca3e8c0f28237054e3ebc1f385050662122416d89e3145e281421782e90fae1d1c72489f50d561aa42e1864b053202c40d883eb20b2405c00842db9f5e0f9c28284891ec21f1472382db13c2082c4ec42db9ec21f147238653085e120450187470cf627cc3dd84b9097a0b6c50d4011812200421f3c4890a6227a41978351146a3ebc50582e90a3610bc3ec87df0e9e1d7c76e847f13f6103426783e6881b0b6c1f3c43314450b6e2db844705b50a9e11b81e51e860cbc24482a7138627a4283808b0ba21acc3e287cd0f9e391c3bb86e902fa3ebc7d189d907ce278c33d82090ca61394732847308190a9e7a182a70832125c21787d71c923d847d189ce892f00cc370441986a20cbc4ea851b0c0a10bc0f4824f001e1f6c3ef80a50e6a1d7c0c38233041a0d8c1158a0a854f273451a85d10dc2022c39787cc846f08dc50784e1145612244ef835104ae073c7d78a00846f08dc24b8a168533061c7998183063a04e40998418846f0a6424282a6839f0ba483d87df0ebe1f6c39a87d90e9e19ec80a8309060e08dc0e782c4885b06444a0429983ca0a6451981a10866288214cc299091204c4156832f085a1f7c3af849b202910b684e842c82630d8c09b8185026211a2277c191129512760c88950854b192c3cb42998532285c15282a78322253a152c48913a6279c0f48a1706a2107c1968a2b1fd2141c519842f0a3618143eb87df001e1c1c74d83110ebe02940be820304d2083479980f9054e06a416f82a513f10a6614c849d141e13860c88946893b0a6424243838322252214cc4890532283c4e589df065a09741a881e90bfa3ebc50082bb0eb60ba406a4299892e0e0c2e68298870712241c1832d04ba0ab41a885fd09c23cec052818706c6022c24e44e183d21ccc74d8ebe893b0cb41568e271d361d7406a849b886e120224bc4371421107e24b841f142d125e12b8253138d0e0e4e98299886e27320f2ca2907060a6424e8a3f09c2079424b894c83cb14140f28a3113ca126c21744e19462274424e8a3f14523ebc50384b58f02082a24ec299215a0e0a24dc7d71c923a444fb81b105fa391480b86a722790a660208a29053228fc282849d147e2854277833109361f5c3838e4921d2417474885c30c9627dc1f5905907cb03e41f2449d853228fc51489d109de174450a850506621aac24e87c485330e0c2708041096a285208cc58f0bc61a7c33182990cbe090418e81190b5e18f225ac4b509df12244f244b586a6178c25a8faf140e13bc4fb824120b20c740f7c1ef0122106a277ca3109d3146c2178f1108fd12d61a9832f1f5e411425a836e89c301042448a2913a227945188a15049e07a4196842f0fae1f7c3838e9b0ebe3b7416f82ef20ce27dc1a382710a0e022c26bd06d02f911fe33d82e5092209ac2a54383947a11fc51442618706098226ac951087228d2262d1211d8a18f2261d0c70eb512d63ad849d9c8e126e2178a30892f10e45184491866a3a02247c67b1a61122e07884f6890f0abc0724485886e11444a4448194060ba450843e787ce276a23fc4371461021e043808b12750e862fe83a088fb457c09d842da0f6280a156c43713c1033e067832105590f06556842f168108e610982390d790d0614290e081db02e41a08e7b1e361a247428e8301da075430543b9a05e015a0f2c0b9216a0ee473d41b7865a))) (q (ReplayFast.packedGroup 6 0xb8c09f800706920c1436c8d550cf617f40898de91bca144c02d4099831a012e00385350095021e18e832105f60b52025c0a903be438c00380a903be021c2f182410602012c18a4087800e077c13080a9000e021c289844f1f5e06a40ef40878246020c7d790af010e026457d8a9915c22c045828507065e10bc28d83fb0fae1f6438387530dca05f4235846f1ae5026604c8b2904462dda091c1df000e02a42f181078692085c06ac31d1f3902a60548535000d02a605481df1026001a054c00720360352043cb1716a642bc1158aec80ab0de437582b680333e84092814c800f021c09f800700320d1c02a908f0c96178484c837d1f5e419c13b818d010f006402a80a9010e2742054c019000e01541be80a9010e2852054c019068e080c1a9832d00aa001c1be8faf0912281c83389e503d2093c1068a3101521d6a045c7d70e0e1dfa043c1251f4206740a64055800e42b402a8a6d031a01545408019000e077c043819f14d9021e36582fe80ab001c02a80190d96370202ac107000e006402a8b450d3e3ebc58b83570cf60ce4043808b01f203f45a98513213211840a785d709ee0ca407140878e0a391c84086c280ab041c00c81df00aa2c5c33d835721022d142838339010e1b0c3eb87070eca05f2083c18d0032077c0cf8055024e0ba408384891591041e1a9832d03d2093c106875b01522dc202acfa5025204dc17b83ea8033015400390e30032295c02a813f000e29b40918107151a040c7d7848903ca2922091ca6d033e2a0200cc055000e438c02a82070032001c0838aed00aa04fc0cf8afa8033015400390e3025e42bc0918b1704d60ccc1ab90810cf607cc559821b0236006416241f38cf642041ab82388247015409790af040e001c0f9810781ca039c05880b5012600dc0918069020e05c40b7831b20a107ce09f8127040a43ec0f9423988be1f5c83441238a26048a097c055025e081e02a800721c6081a115c26b067d081e7d782070456122454c422b95da2b841a7832d215e07a4127820d0eb602a458042079f5e42bc02a8333040e2d4c58b8659020609ac14887411f3a12241a68ab303d21c02103c0551f5e08ac11c820721f62b5a11cc489154908ae7d790af040a10b2103cf75044507ce55982491591049e58b819f1651015600390ad024e01545364127824e07cc5764127824e28547d78b17000e081c2448ab2840f19ec1ab80fb04d60b8c19981e908be1c043a687050e820b1404581b902362d1432581850626423a093cfaf031a049a102c33309860832093c489024d048e2f0812283e706344fb412380920e3a045c0870a0e05f2003c1230116001c2ef8b588247022c5848a8f0666001c5ac83431b5e2cc42448adb03d22e0c28d8e808117048c2ef808b024607c66ec80b100e2067604980e6824f27945038a3101bf07a406f408b8912022c5408437150d022e09183431b5e022c56884371591022e045907b0fae117c57d84371601022e5708b29165a0ccc04585cd024d048e2448122825f04bc2668e60824f146c3964123800e2d343098ab314da094c2fd86d91b91038628d81ac81bf146c24840738bfa42e2007c3070dd9001e14a800716f601cc05c818d0436003c51e40a98a36181472387311f861c02039c007151e2b6c0f8832d076a063451e4007852a001c540807300aa022605c800f043501ce003832f14920d447d78a61150e0fd47274055831a2742003c18d0912001a007c1270246012406f40079f5e0cbc309828d000e08e41a3827d0c2617f4168872b0f6207a41b380d50a2a097436c8e9d0b86341c10382050c5a01cc044855f01c1001e1a9832f018243ac168872b000e146c87640078bfa07a412e832f1a52003c3ed87350466067402a800704562b82003c25d03d217f4007832f05c22cb405481f304da09fc14182850502022400383a6851b0974701875b1c8e0a34168ce4704ba0b4484e8b2c874f340c65d8f7d194d0e3e2108423074e100400e429586ce10140c680d4851b427456841f184ae093c547404b881e07c432f804a84df08b47d04225876610c204ccfaf0022067c1a480d50bc6089404c42198e86086418842258a26113c0d4c0e70122023403482248133141c13e90af065604ac7d08f9d016a0c6c18e9017042e02640d480831dc203e40be87090e8a0a3414a826b0cb22cba134c741013d089626686fb071e3d3a10cc1e70431067e244819e80331d343a783110fb2079c36385f70031067e008819f14923ebc1124249949208965528249044a2a62124c08b04462b5c7ce8fa108c2133418d80b5016208b4083801d006e09220cfc0110832067c52b8225868e080e0928202833f3ebc20c826905d2067a101cf9d1f420c6c114814c833f093c04581e9065e141c106875b0eba195c15d87071d36067c13786030c0205f410382030b9e00d41128715035d09a65708347011607a4127832f0a0e0d4421682df165a10bc3eb87071d3609a4188442d841a1d6c723842f165909a613484d688333ebc20c8a6105c209ac19583510cae1d6c76e84e9150d079653082e104d60cac32b874103c910667d7832b05de08343ad8e47085e43221f5c0b1020a05ba06ac3eb168a2dec00880d504c22b241978e5d16522dc41fa909c81ab2dec87d8353150209741968ac903d217f472e8b290576) (q (ReplayFast.packedGroup 6 0xdc88341258daa342c06b8dcc8247095c0e740f985ca431a068c0370f59028674d8340812f07a411f4089969a00de0ca80970912048c04b80f903e200dc044818f0441025e01b8089031e064c7d78217128203440924089806e02242448037011203e404b818f0246028429a837d038e27a2050c037031e048c19a8207011203e404b8a1913b60d645088faf085e27f43eb826b062206640f3834909fd025e01b8089091200dc04480971f5e07140c781eb014228220f5c18f074207ac050c123014208ae08d915e83d714644ec89c503d2094c2298dd8838b14d407c4097831e00dc044820701f2147450c89db0db20d640f584151f5e1f5c0cc89fc811344741af818f03263ebc10b81c5128100de0448097006d08867d780d113f907be7d78b12838b06140e2812480cf018c0338fb0833b067455a85fb155d071e51a89d5085e3ebc3eb845f141506664ed89ed2212271a07fc5e91fad03e604480fe8037006c1104089806e0984044822b060607ba044c037038e00dc0738095006e02340488083032a08ac7d7806901121c1472383c1086a0b72044c33509fa059c0be819901f20222115c195006e14d480e844284430c040828458840b0d6411041f985de08120f9c5010f85028e19580a283bf0b4c51b41d382462a62074c69f01d107262668246838f098409140bb97023a4457f40a3869e44ea044c4d902e100de80e8037038e08aa01bc089038e3e8401b84cd08c204ac2598511045a018c05f839b206d00de2668461025612cc1b280a3045a018c05d8036804b1334230812b09663d442d1869f1d7a0ffc012909722a608b4185818106260c5a01bc0371d45071e04481a99f4202d405880370351071608d80a0835304ac20640a185ca09ac0e24089811202840ca901d03332d0c21a8b4a814302240ca901d014104f670787c4814343ec1188faf05da028421a8a691626071c55740a196822c4453380df1559022627e80a1011204f480e81950326085c193895712de118c3e28faf21f625fc17681c912cd04f60ca8193042e0df44ab896f21f6259c15f87d708be3ebc88f40a1811240740ca8193042e255c4b789970a320ce47d790fb12fe02844b34089a03a022409e819503323ebc0ca812303a62d2c12481a883a7048c0ca851903a608ec1648a6883a7074c091419982462adc55884930f9e1ba47ba8166827b02240ca8faf047214640918335027a3e74189908f0c96074c52c81f305ca431c0cc41d383d2074c2488b1283a70cd421787d70e0e117c0ef843b161d04f628c8123066a085c54e8a43156209ac0818f9d0626423c325813d03a60cfc0fc849084733ebc28c812304723e847ce80a5069a067436287d70fb61cd41258a6f088229a2125c45f06462c62124ca6b08be2c5211ccaaf08822ad210bc217049208e488e424984fa1224091423b832a29c211cc27d046343ec091422b832a0b0a111c67b0d35086e73e82bc842f09f47ea8122840f09f409142038daa376a0f9c4bb14d507b671e860c837f0f3c704401f86ca07b40df83450772007a0f7c4d302af055c07380e5000a05d20f2cea1071907461c9863a83531f5c217419f812a41620abc4d302ed048e0ca8123033e055c0d4901d152506a6721810909a62abc21d8aaa82af048c0ca819f02ae064c4b241579c86055a0cfc123032a06a42ef819e8353063c4eb419f831e276a0abc19312cd048e0ab819f024606540d48535102607420d4c1a9203a067a0d4c157033e048c0ca8a4f067206a20e8c1d115d106a627e83590a3206a457586c50fae1c1c21d8ae703bf04ac2698e1d02e1074621a8aea833f055c0cf835f01fe061483981bd8266058a0d4c60515d5067e0918195031e27b20abc19302ae048c0ca901d12dd055e0918125831e11d2091c1950246055c7218124808f02440de8046833b18141f64125824a042400c84d30012110c0b1c04901cd055e09181951c86058c0c9815682c7025c0c9895703d20d644c88605085e1f6c39a843b131a3e84052823b03860c04846415b85d635ca0abc99708822642091c157032a056c0b1818f0bbe10bc3ec86e5033a03fc1a3851d0246423c2f0904b0c963ebc4fe83ef1ae61a5416f85a901ca0e4c31b419d8882285a0b1c15b032a063c27e85df14320cf421787d70e0e392415e86ab0d52284c2e1864b0876283407f851120860e6c82084f107ca127a0adc195031e177c5084157832a055c07f815b031e44741be824a82b703fc27e8193085e1f5c724818f12a2250c19e86ab06be170c15e894b08762514826904082af064c0c78948829f02542f2913304cd04de0d88266825f0d9c1798480808f0aa402341278972042600c8109041d048e1a3866521421d8208cc5bb046102a68a4809987aa0f7c1f08cda8097010c1d64007800e14d4025405b80b6056c0b18ca680b7359c0ab8cf88097016c025813f000e02a404c90b48153001c02d80a90232012c0c682db168902a6003805b03621b642f1824120b2405c0f74099869206c417e82b9055602440548273013102a617e871d063a391204cc1112132199415c86ff005609d415081d11901016e003847109123ebc04c8ab300b62bb458b8335000e178c135835500960b8c33d8b4d0a36181436387d70e8608641bc90de80b7012c04c8aed1f5e2acc07d8b59162e) (ReplayFast.packedGroup 6 0x34146bc8e3704a605440e689d482cb10dc21787d70fb6392439a832314fe0af45424055807e039a028cfa3091206840288055002205940f68faf086e2a820f6c1ed0a36147a0b2c05500a200440d08489159e13040b2405180aa122411f805104e2093407e89e084e308fc0288055091203f47d789d8849b08fc0d0821b1cad08fe2868489159e0b6421e8abc80a334e425c81a100aa122402889e102cb0af432987cb1f5e1b940ad8aa280a3068402a848900a20af43e28faf1c8e395c4ec40518bf6068419e85011a7212e40bd8dd9014a457c08d82bd0ca61f143e587cf0ef21c0c3c386e908f642240be84e709c610c421e823f05d6043c0b280511f5508fe28684891f5e0b6454f41a182f6090c8af811b00aa122430c8ad913d22b5407e86130bf613047d78aa905d610dc72b867b159a1f642868d390e061b9416c84ab0952059434d8ac307a6384a0bdc055091205ec7d781a1002227642868d3905b212e44ee85ab05d219ec34d87b71c8e395c4f041a1831a05ee7d780550912276c30c8a9d155e10dc72b8aad0fb234e437281a109722aac175867b02f5003e175800e83cf40740d0405580aa14343b8405580aa122480e81e71559015672e848900aa10dc5514055891208fc21b901d155e13440848a9705c209ac3e08ad50a1e0c9455d85ab00a908fe24481a9159e12240d484d11a7207b621b8ac683cf12240f381ed159a143c11f843d157108fe19280d483db3ebc2448aa1031a004426881a902122b1c16b8a9483d7194c28087ba801f19ec1ab865302b603bc00787b6839b19543298a54838b3ab40f640a19a9205446634087810e02841748217077102860208087014206440e240a1810e028413882df06da3e943229055014a070c1da823504e502860c8808787fe0b7404383e501420e340f5824704fe3e6404440a187fe43ec16e4087871a03441ff82dd0142015e1b081cd0252436404382791c62093402b40a187fe0b741c6823f05720344012824706b20e3413f81cf010a07a405087331e96022211fc1eb1f4a008c82a827f014a19cc12381cf03d208fc044440d8d760e321ffc13f07f73ebc1e443f58ade15d431e414382861bd47bf43ef8122451a1f6c509054d0ade31486230c56388a11bc3d907d9049651086c90521041e15b8107161a04941218aee824b0adc0c689f9020e3da45864107820e27e415b8faf15c62c0c7d1851b0a3e2c1a083c10712f640740924107846e041c58342378a0240745778331056e122454d84d1160634e428d8afd085e0fec3eb87071c921d4c83182371cbd00de01b8fc880e700dc0394007806e001a008c03700210a4e01b829287db00dc7d443eb806e43421f2c037215d0f2601b9066878300dc4e843b9806e261a1dac03712d50ece01b8a48874f00dc4f243a1806e2b721cdc03713790e4e01b8b8a871f00dc5be438d806e26521c5c03716e10d0601b89a8867f00dc5524333806e2b82196c03716510ca601b8b22864f00dc58b4317806e2cca183c03716c90bfe01b89b685df00dc5bb42ed806e2d4a172c037170d0b7601b8a1485b700dc5ad42d5806e2d12169c03716750b4601b8b58859300dc52b42c5806e2bea161c03712f10afe01b89f6857300dc57642b7806e2c22155c03716150aa601b8a06854300dc51e4295806e28fa148c037143d0a3601b895e850b00dc5484283806e2a1a140c037150109fe01b8a6c84ef00dc5c24275806e2cb2139c037136109b601b894c84a300dc4df424b806e2b6a124c03715a1091e01b8ab2848300dc5bd423b806e2cc211cc037146108c601b8b00845b00dc5b64229806e2daa112c03716c1088601b899e837700dc57a41b5806e2afa0a7c03714ed04960c88aee820f00dc7d18b0881af25f41b58d7c81ab00dc0c68010807700dc01d8b5b01ae134450c84c916ae03f428184630116122455b842f16a100ee01b8b5b01ae134450c8faf16360bac2448ab7099212e406a8b3f020e2d740a7803a820f19ec2d590f681af00dc06a8b3f16b634e401dc03b1691035601b80d505b22d6a06ac03716a22d6c2868b4907f613ac2448ab7099e3ebc28d8605085e1f6c37380d51f424464052822481ab00dc5a88ab7085e1f643728b5b0a1a2d241fd851b09f21f5c3a98605163619ec2858b57143203f4260815b08da03547ae83971ace37f40218f1881ab06ec6ff8efb1ad500ee2198b5080431a843518020804b00dc40981eb03663ebc10b90fb004a170c2f18207066a142432a86ad0f8a391c10580f915a100967d0803b21f60884012801321de0e2a012c81300763e840f590fb04423ebc0608069003a018c06b8349020e3c2c73980d5042606d401286410cda119425b4107820e035e10b867b03661b5410381250caa0e5c79a80d71b95088606090d6842f00dc0c88b16836700dc880403b806e06cc0f588131f3a04ac189831d0422084c01d81710bc6133436a90d10bea063c06bc0d71a1107ae40981ea840f00dc87f41f1806e43e20f5c037068a3e7418d8229063a03047d087ad048240e473641e789122b12054c0a90792375c6ee868b1c5502a6325878f1bae386c3488dde813302a404c83e307b237e20e3c1c7039f00dc12841c7806e26544af824f12d5071601b897905de26520ccc0372079065601b90c483272cdc21c8b34831f)))) (q (q (ReplayFast.packedGroup 6 0x94418b80df052a0aac0ca832b04d643ec1d081a905ca09dc1bc851b031e08143a041f1810e048e06f901d0529021e06f8037010e001c871826c810f001c1dc80df04da00dc1c6834f010e0a4c197814f1bc21f7c3af836f024643ec0e34123800e0e341dc8293065e021c1a7814f1bc21f5c3a185e302460b0c135809f0432144c17f41238bc6001c1c683b90526021c1a7911b000e44e417f814f0c96396c25e83690441037e06f8123000e04fc020414f8a3609ca05cc42f011100f607385b701ca18ec31e80b9016a00f41c34139816a417a091c0df027e048a06fc03701be1b2c18b83570cf609dc28d86c30fb21d3c2ef822b0555037e8728317027e37041558211216a0944142827701be12241d04037806e04e478f813c82733ebc11d8037054204e4171826b029e03ec39f4139806e0a8411e810703e204f4003813883e33c7c01bc037027a07c40684037a1f6092c01b82410602041a120c14f1f5e0fb411d41f1860600de01b90fb049500de10e803703e2090410e8613000e093416886d707f9093600387d0848304f412a901d05a107c680e8241043a095c00381f08483087401b41f183e204f211ec18d05a1073e190823c814f0d947ce840c812f022412380a7004a09fc0e78096837f09040df824d19cd0ad60a48ca4828f044c0a28146853f195432c8b8882af136c0ab425f8a1e001a08ec11d04bd0a0e64c815f1a8d047608e80431c9509ee07d810684f306340c589991326003c4bf427193462604007899c84df16bc1e242618bea044c06b421183160a52098c971133a124c4d14121866a07a404287010e0a059a06dc61901a101ce090848900e6001c30c86d7006e184c06d407380e614d409881210c3212241308011031a091c16a82b9066e0842130c0070dae06a401b861307d617d471c40738a6a0984008807309a60422130c1210a6a1224098818d048e0b5419e8211a216146c04440cf868a0854067821084af1b5c85e4253831a0aa2098c121000e0b6c30c86db09120f9c1d04121800e094c12b831706ae09dc1af861902620aac72b87d90e9e1b44090867b052a08ae115829e84af186412b42538c32094c12bc35f04f5094e24486190d4a1b4485a86190c2600dc1298283076610bc3eb8e490d6618a46e4425384a6399c3e28e47085e395c19f425384a63ebc13a4253891209240f48253067a186401b82bb21f9093612083cd19e909060df83df079633a20dfc3e307c206fa114c071045108fe6508ca30d0e32aa11acfa305b20eba112c0711441030e11283d70185089611283d9078633a2112ccdb079e37b20f6c4ed0a51079e2768524839b0c643b841ad8982003a0d3c1a7035a177c5a341a7820e06b45a38241039a1b345bf8655034e004417880fb0a121e847d78b2a839b041c0d68b47034e004412080fb04862dfc0e6813d091214a45b986131596142c3028b790226196c2fa8d76839b069c0dec18b002106b606a81a7848213440f380ec8343136c3a5414f800e0e4a09ec39b027a27040a78243132d053e0d3839b027a3da44e0413d834204f44cb81ad13723d843e28e47037a253c72e814f131106f609e8ed4835b0e6c79681a7831a253a0d0c13d0d4a1b4a09ec13d020e195480e894f05e203ec2848faf0f42262209ec13d137240744a7915f02363f7c260800f1311053e10589b2827b3e8c1cd413986be04c6368837682470b6c0c6829481b7372406d83b3070609fa06dc25304ba091a039c619203a01cc87d861280e702f406d848900e5036e05e8619000e1b5c0388d0701b60f6470340db817a186400386d71a0e01c406d83e31c51036e05e8619000e1b5c6e480db0ea235ec09181791a59048e3aa86291c5d036e30c8071017a001c80e90fb02563e8413786d700e6184c05a80b108ce387c00e8d0706e20f6c70340bd89a203b2038c13101b6014405e835100e204ac09c812313fd04e60c680bc826302f406d8e5d00b61c8c06d8363030e029472e80510a360a64098818d139102f603880db00b62cdc09e8139037901c60a7807101b6060c052818506c60d3402881a7086e427428d87df1ca61d7c184836f017a0ba458e40bd81b601440c2834d06c6053c0d3807103060c7430c80bd1d92016c37e81a10da5069e0918b1e8343029484e851b046a1f7c14c8e530ebe0c241b78d81034e0ad452d414f80e2036c0c180a5030a0c7430c80bd00b6014459b851b086e06b459a814f14c901c606d8185063a016c028861904ae01c459b8437166a053e37e81a70da504f621b8b3481db107413740db8c32036c0da813d029e098414880ed02cb0634169413d81b606d409e8867065104f6003822d044a04f473340db800e08b430c80db044a10bc3eb8e491cce11dc0a740db85a6095c00386190dae17f410e90bc81770d44091407184ae094c532405ba03a122430c861300b616ac2d4835f1c8a3764058824300a201c406d8fa302d202ea06dc4cf206a039a05dc5f5022617f40568d7680b7376405a915f026611a480e835f1c8a3e8c0898dd909121864309805106b217f47d780a50486457c05d867309561b0469c87d90fb600440b286e50e6a016c34b8323039a2a2a05dc5fd022617d40d0867b03da094c19181ad1b8a1ccc26f851b01b6392405d41ed938a297c5268a6305e2043a0d0c5f51b8e) (q (ReplayFast.packedGroup 6 0x26604c83f9001d036e224800e80c3097c2878060816f02dc1d040cf8402033c68981fd1a41033e0fd81ff1b31030e3528046817f06344ab40ad99a2333c1e78dce81430d6c1ae408f87ee06fc007408187ea0eba03fc3f30186003a030c6a5010e018402386190bbe0342030c0611fbe0102030c3470d3e020417b836320463e94094807f00c2073c05f40818d4a011c72180db010d01c61c8800e80b30204080404d898e003a013cffd21a500861ab8102801f003c04782d30042263402684d11a72064a010cfaf00420304047800f05a602847a18fa3167e2ce415e87c51c8e082c59b400f801e4074148818b0442001c1168509091206d47d7835f00420a9c72281ba801f0d7c0c2811b1f5e4074121802707a234e402c84b9001e01c45108945088a286a038c18b04e1003e1af818502363ebc010901d00e2003c112402784860d7c0c2811b1f5e008480e801103163e8c07684b904e201c4013800f96ce003c5b7402786be06140998dd9203a00440c5824302363ebc07684b91f4612ac138814d004e12a4367837706f617d4056811302d2033c6b08ca903b23d9c6a240ed832e3e8c80e801104863ebc01080ed00e212245b38b6f158203f432984c106aa040a076cfa3203a00440c5824306be061408d8faf01de09c2047c0ed022239740108f69011d04460c680ed06ce013400880710dfa0494047813a81db0444076813b9f5e0082076c007011f023c076811183220882076c08f06ce01341978191134603b41cc899c81db0b2c3e28e470221023e174808f091203b40c6813b04d614243e082a7157a06a44ee413b865612245118ac3073203e41348b68811f023c0c68290811f08b4174813b037606a4183808f03e504ee33d82e9035208b41838127824e07aa076c67b05d2063409d89ef15ee0e6457981eb097203b209dc0bd065e12241748011144627742848a1b04161f5c3ef8e490ebe1aac10685c3033e2722088c20b1335040e175867b02b6396c3dc84df0f09033e0568d7d1afe1a046b740a1967a01c44c6408f8376040c1834065823606b2010c02109122a7c032842f163d01960328b0f011e2c9c19487d71c923d845908399031a27fa047c021065201c47a18b2480cb0ca40328243164d019619480a10faa1b3c2958065163a0d7c73790b520a20ddc2858a5b0c0e02b404740a1804201c4592406580420ca402d83d1164900864c08021161e062c80e89fe80b3132469c40218322260200cc12b03b200641fc811100b200841d182cd00ca05ca02cc2cd03b2006408880651d52028481a8058814300640ec83f907ee12b4166813b029e01940888ea9095e075408d80a1002212241fc82d90a5601647d1850f0086033c367827902aa057c11f40cf9922004409e85f1019e0dac141823f02be18ac6b240a1803207641fc83f7095a0b3409d814f002201940888ea90912075410a818100860b6430e8c910a1e07dc31b813d04ca0adc0504181859a0194088817380b23aa20b2c4c11325053e1cf850d082e0c2c7cd804e827704ec04381d90032044416680651d52016481a8c9082770444166806509123aa200cc1d900323aac0df4131875a458c1d540199d56044416680651d5204c4148818b09120062098c131083a12c2098c2cd00ca044475484890386046c16f867302760b1c3a6874f1c921f640a7818b009a3f547d182430261053e1ab905b143504ee166806502223aa424489ff03162602088c1d9059a0ef42d385a50b4206fc09984b109d6044409d8dd9083a00640a680e7000e08a404880930fa504ee20e818b052104462928165052103be4ce84c1128902de73887c51c8e3ebc124820b067d028e199842b04e9021e7d780198772021c05b838d065e0a4c0a78de100821f7c3af80a300320a3c87d83b481470e340a782931bc21f5c7248e711ec20b0c17f810d025605ca043c0ef077202dc1c68293029e378402087d70fbe0c04724875f058639c40518251010e097430c828d0db210540c7827281df02dc17d8040816f177c16181110a123a443e28e47029e08241dc80ef076a053c09d80b6822306040888e2d04a106062ef82c302220d7c74f82510a123a4432a87cb0e8a0be41dc81b9060609b2088c1111f5e0ee2088c14f006e0d7c33d83570d861f5c3ec87431c921b9480e827304da17ec17581a30442065417f80fd098207c46b981890c26196416182fd1baa378c6a884ab213604447ac8180832b407413681950c9606e472f82c30cca09420f8c2eb09823f546b98659058506561399097031f10dc1a0415986060f1a077c42f04e5037e14f8106803f00dc02380410d4a1b5406f801f0362099c008818d0112048c1238dcd1eba18146e440df806e011c0ac86a50daa0f240c7867301be0d5c0ca82dd04fe0224077820b05da1f5c3ec8e490dca397c35986e10c96170c16a909705a6131c186869a832b1424339836f0f561d6c2e18e470d8217dc31c418f84a60c9a0acc0470d4a1b546e681230cf6094a091c67b064d037e198833b04fd011e01b80df0032011c043801106fa064416e410983220bb2043c047003200dc0c88159042e19ec87d8096808f006409182068033021c0f886d5010e07c412880df052a063c87d81a9074209dc28d82db1f42042400c80a509a60a641428535008d063e04381f105b6) (ReplayFast.packedGroup 6 0xd0c7638086808300ac4ae8faf203a457c4aa8065127500ae7d18086804b063449d400d801a058a011c0410046021c0848087032206cc012827f010a059c38287310056085c1ab826b014e0484123402b8322009413f802b00ae02240dc82468047021c020819100560c0404b83630046415409490750ce6091c04481c320c1025e02090fb0082021c0c88096819b26944d6837512d1019e00385b880c3060400781a680bb01340c4894a805f013432a80ea805b037c04840278a72121a003c56f0ad616cc2da8539000e00b40d3800f027a00bc2038026805f001c2d985b50ae215bc2b5856d005e024402e80330096033403381691b2e36e40308dce819b0c0408380cd196a335c145815b193a05b466c40cd82e605a46cb8deb051605b46ab405d8b6a15ac2b780070b6600b40d3800f027a00bc0008571019a0764025811701ca039c02e816902a205246ab80051b0901760d3800f031e00dc65a8cd7198632fc0fe815b00ba1c7c66c8cdf0a420d2c27b8cd702b6336402e8593094a128c65683bb013e1dd43948016819b16d42b6856b0ade001c2d9802f012215c4025806702d205746e74067996a330c667806186da07f414480f300c2041a017c5b50a7216cc003802d034e003c243813c805b15bc0178067000e16cc016813d01b2330a033c0070b6600b406e813c805f16cc003802d027a03742da815502fe16cc003802d027a14e4662817f055e033464a402d8b66001c20285710b6a14e40608067090e00b40aa802e807307f431285ee805f00bc2ab8cc5196e07f401c85ef04c61c6410e87a91e420b3c676402d8b6a16cc2b78571000e10142b580c122a2019c29c84870aae05ac0b48db91b2e07f4016826307ba087438c8f210f520b3c6f8416b806e143429c8cc3196a335c0fe8a890852071466f40678ad615bc2da8539004f121c02540078b6a009c003401b8036299a003c5b50326036c0c089a50b6a060404380070d4a16cc286816b0b6a06040c9856f000e15c42b6853902e202440338eb082e319544ba82fd00c344f472240078b6a064c0c0856d000e061c04383951369009e2b7856b0b6605c2003c5b5032606040138087000e09da013c5b50326036c0c080010ade15ac2b68539030e26440cb837f1da2108420089b51ce601848a1802712ea3ac44d786590121065e4d6850f0ee203520c3c56f0ad616cc2da81718a723a0c24380f9809618a430d8dbb02fe3322025c04b02aa05a466e404b9bde05fc67540138096125429c80f900263ac20abcca302c2327a093ccf702d2382a08bc11702aa05a4672411799e605fc6fb410d82fe33ea081c17f02e637ea048c0911be605a4670409182fe024207cc53b074a100a071c0e302a2050465940e3856a34f2070c599090d02de0ef84dd040502560038086806700cc09e8ed7012a3ebc5044095806e090c5208fa314720af43e28e47041628ca019c03700663e8c51c4033812a00cc01b4095802203844e98095016d038650b848913ce0cbc07c835303d228cc217860501c21f5c3ed87df014a0c4439a875f030e08cc76e83630566282205bc48913ce00dc00886fd01f2038c0528a3301c202da07cc03700221bf424489e70346107a05bc1a313a502ae022912c813f338c0aa8cf081230554677402b805643ec0608091013e0c047ce812b1f420c7c0b8909521ae016408b409f89a200aa048c02b09a23a5202cc50b08c21bec02c84f6805743ec01588130122066401b8259048d0246012802a80eb02dc0e9402ba1f6030480e81c6802b06340088075073206340088e5d032200544c189a71ec21f14723820b134900560c6801100ea006c055834503620c0400a81571d720fbc01540758036027c7d7832d01f20e2c03a819f05dd01d60c88087031a00448278075012205340724075831a0044086807481f30b1413582e9058a06440c687c1010e00440d482ee813f006c1c7808d032d006e00d819112b1006e06a82810912291c00d8a53036e397452e80f90e82027c7d18a7e803706fc140801b034e0ba433d810307322a140938a7e803706ec0c680110fbe1d7c00d82e9037f397452e401b86ce0cbc80a801a8377427453e40e18c0a03820dcc1e91e9506d6039804683470234369419f845e3d8204bc123012d065e0c88086801f112c0074195887e003a0c9c43d001d063e219800e831312f4007418188ae003a0bfc3d9001d05ee1eb800e82e70f840074169879e003a0b0c3cd001d056e1e5800e82ab0f0c007414f87c6003a09dc3df001d049626881cc81d303a488b402f805e08da00dc17b00e5005600a801a822300ec4cc405b80b601ca028c05100e5040e7a1800680c3018489f410187aa003a07fcf4f08c20e1207ac4bf001d03ce083831514dd030e36c86d50c32030a077cf19046903b60028160813b01fc04e863a81d3096c898406f8b56003a015c02b00dd031e7d38eb0811b097c0468525000d023604680e4815b02b4007408d800e132404680ff000e097c1a4869f016202d407385290056031c074831b02fe03b435e85db05cd03b612f83490d5e084c2bd80ed0c8606c433640ed89e2100c07b82a3076d03a621280f30309031e18e842701e90236074808d091a039c12f8349012a031a074c00704be1492046c25f06921af435c8e7301ce0234063848301d1))) (q (q (ReplayFast.packedGroup 6 0x4e0098003009600a47628051225a00fc21184f50a2e002c00b81691a42034c01240298016000c0b980a3024d009610a80cf0049005e01580e700aa120c20b8fb28017000c025801319d6056c0938751174a005c005803f0155005e001804b002633ac0ad812701463b12009c003002633ac0b08cfa8027053c0b48e0c8017324c0bc8ca48007002c001817b0219002e2cc9007055e060a004c0a3038217d40ee821f0609000e005803100d601cc00980091d5636b4029809d0952129c6c580030582005c39087251d6e0efc25080a31efe105c28b8d6d1a4a366c1ce80290aae14e40d78eb104fa0452029c1731c2d00260098eb50012008c8964013806201cc70080131ab216641578d37200e361c7558dab0206032c25381430582000a009c0311c023ad40398103013a028c84d400b806201ac039800b1c02401c03c81028017004c08e800b00123ac4029853907523b04084406b98e6313c2b7806a80f3027408f801080e700c466e8cfb0ade16640399011075901ce02885990ade2e9475a8eab055e00246608c97075e028c75e841100e6324c06283e900f202bc67e4031829e3374018813b19ed00c625480311f72038c09840318146145c65c855f095232cc253800309422e9420b8c931d5600c466080170e423adc0d7827d0d0233fc7b180c68027004c36f411f9b0e052466e409f813e05fc0b48df481e70bcc1758b1281d70224042404d809a039c03a809500a201f2026c04d013204cc032404d813203ac0428635023e03cc008804d01c204a2079c0f3050d04ce2cc8066804306340104131813a0042032c065025304a466c815519cd04a60b4817f1bd503be2b780ee824b064c0ca813c824704f421b899082431ac40f0400d834a003208fced100190476098800c821304740064107828e0032082c24300190406092800c81df03bc00640fb83da0032079c41d001903ae0f3800c81d319c400640dd8e96003206dc6dd001903661c4800c81a30f4400640cd9a720032064c2d90019030e204800c817f3cb400640bd8ee2003205dcebb001902e608f800c816f3cf400640b58faa0032053cf430019028e264800c813b13440064097899e003204ac50b0019023626d800c81171b2400640898d9e0032043c6cd00190216295800c810714a400640758a4a0032039c523001901a6290800c80c3143c00640518a1a003201bc0370065013e22e808d070100f600e841b009e449201bc00d0022143416c819300b628440288faf0176280a010c00d1f46003401080330342003401080bd006500860068b5509122ad45a78021034a0b640d384f90a1e2d74217833d01fa1f5c3838e49081605f2010cfaf16322d3c28d8489033a04fc5aa8ab506b200845ae808d14de0ce433d850301fa022c36340218066008c5aa80f51f5e2c6407e86530041008e7d1800c803f01840448014801b008c043807309123ebc01b8069001a030c1fd8085097200f400f809d05ba01342db83bd061d00f6182803d02e63352006c023010e04e40348faf036a122404a835f1c8a457c6ec807502660cf428480a3029a003407380110106025c0f480a701f6433c382854c814f025c0118087027237648af8133029a00347d781b506be3914244809500ea028c11884b50589025e01180871bb2457c099814d089a3ebc0da835f1c8a122404a80750146142415382c8810b01a47d78023010e01cc0428305003e02740918096813b01a4011808700e600dc244818d074e004412781370781025e03483fb00463ebc061808700e600dc0da82ad012d021603483fb004602547d780c3010e01cc01b8ddb010a02dc2db81d101c9021603483fb0046021c03980371f5e030c09c84cb010a374475a8f7b0c7502160b48cd48103106c0c280550952045a034c023010e06a47d78073006e01a480e80e5018600f40428055010101a607280b501621224180810502de01a485d908b0191025e0118087091202e4123404782aa32ba011c0230316407404e40238d76025c0608023008e43740e4404783220ae406080970c323ebc02383270d4a142405382a700e9027635d835f1c8a0afc11c80971f5e186402390a90551025e0c580970472111401b409781a205641af80d08113036c030813c810b045c7fa809c80cb05cc0ad810119ad01660038e8880af021c020813d0d9e1e64020813d010e1b3c1af811f06ee0982017c2f1005d010600a8437010e457c08d901d1f5e00444c281ad1f4626ba00ac0151f5e260a00ac05712e6010400882e304d600544c780fb010e090c39f89ac80af00544c780871fbe260c0208011048626b48af811b035a3e8c4d34041802a40744c74015802a25cc0438faf13060b8402089ad031a00447ce8fa10256134487d805706260c7418f909521ae016422d89a680833ebc4c1801512e601044b490fb01a90056043818d002239744c1801509a243ec3ac806512d100564d6818d002239744c182e9002a07d402bd0fb01d20332020c087017607e409e853112b100ae02a912c804b01044ab802500ae24ec015895d010e397487d895b12aa254c05d842f027a1f5c3648e491ec2258a032c0bb0279015e02080be804b021c012811f12b900960208957004a258c88882cb0f8a391c7d789550416256a012c04112ae0094043850f0db90106020896306be) (ReplayFast.packedGroup 6 0x21c0028009136900160008003000e0014020813c8017021404b80010006001400f4009800a005421b813c800f000c0008007000a048c00a4007800e000c1b3809d01b9001e06a8005819a0014051809d012e3ebc0c6800300020d9c050813d1292250484e8245001100167d780050002000c1af8105203a04f4003898b12821424006806f005e39144b6400780a20324082915f02364074011800b0002001a005c00300020492003c9b5000e2522004c003000204f4037867b00ba1a6a002c0030002014409e897f001a002406d89911cae146c3ed87350256167c0c1800512ce029416f83230da6255c03782a51ce50026001800112fe00344a18023132603d409e89911cae1f643728003000225fc09e80a100de088a003c1ad135d001604e817480073ebc004800700060064002818b13f900260c880078002000c7d7800712fe00640c68940800f00040018faf014e022402b8082800700040018089016a029c041809508aa006406182fd01f6041c06b801900060016044808300a206f2001c0050322000a002c00100060ba40538019000a00444a880cd097219ec0f580a3129500160c6800380020ac405380190006250c0508111004605944c986530cf63992001c0a70032062c50c80231426086c105800e80030014004805b22be001c030804b0022000407480e70136000c075801308aa0bf403580df0086002a004c001012e3ebc06e800709d6122400081e500124232009c0e501da039a004c00100960c142db80e72062039481a8076800f03240004005801a0002001c09700030004026804b01ce039403d8063000612a475580a3094207840f1806d003a0014089803c800b0a5c14e80f680070384000c0170012006c6e980670002013c07c80030176012c010803680070134004801b00ce00040278dd3002e000c07c80270da6019c2a282fd214e00b2001c04b001200dc00b802b01cd000607380310012006c033859b03ba009400b800100ca014a000c017009a00c4004801b008a066c02c809f01ca374c0098001080a019c2a28581000e012c01b80c1000a3e0c0148091029218fc2b3803501f2000c0fe80390232337a01ac09300a201340258413028a122a009c0170025009600b801300620004028801b0012019c2cd8dd3009600dc00b80c101ca01140a88141006a00a402f804908ce13dc20980f9000600e41318025044e337a018c01b0096002401b801703b600ae01880e48037005c03f4009802e01fc01380890c6a005c00980e701ca000c03d8073007600ac05681db001200fc00d81fd008b01d40b48155196900fe80b844d0835002600b804d004e039c072803b005602b40ed80550c6a000c0098089011618cc03480070c32012c06085351c7a024c007826f001209f401f81fd0ac618940d5403b80aa013401380e501ce01ec31a8003002e004c0518089011618cc03480070096004429a837f1c7a024c007803b04de146c004807106da02b40ed82f5008a12e44e789c5008e2752038c04d0146005c02580c10222284c16586530f8a024472381cb041212dc09a89fc80ab009c31a800301ca039c00b8013011218cc02581d903ae02b41b6802b002214d400789c7008b07f401fc07100e900c6056802b82ba052c0a98029000a014a013c117002f005c0268fb900aa047200bc00101ce105c01580e70eaa012c01380370c6e039402a804d0906119c00b80b3217d009e0738001004e00ac02a804d0096011420b803101e200fa013c04d0146009c00b402b809a028c015407182d201c203accb702fe365a039c18f001d015e0288057131501c6214815519bd00ee19e832f007501ae13d803280cb05fc0b48d568097027480e8019016e018405e400f80d601d4032804b00d60344007406b809601cc03c806b009602340388b4b012e37641af80b1010101c6046807d00f201d4035809700e20b7c17580b503dd01c607e806b0972012c00c84c5011e2d445ba80b500e23574089829b1e2d023e07e8653057a043c3e5878702f6042a046c18d00e901f60258061010501e602580b880eb0064025801100e70144041406b80960212032c18d03162642025c04b011200640328011142201440118075145e12e43298f610f961b947d7812f1ae6280a032c04b011206340118faf067a2d2c58980f32065012e0458089003228d40c68b508087057c6b44019813a033402180190046027436f820e8087012c00c809d0086019475a9007013a04b40ba83012219012e04e809508c2126400c8faf00860dcc07f4043813a026200cc08d0046003400c817702ea012c25785b70132010c8a280a88097023c1f8804301dd00660068023011a00640808e5d0b6e0e5c04c8371076100660468019001a008c2db81210131003e035804b00e62d0400780d9037901ce1af837b010a41440de404b93220414025406b81aa064472e80bf130a021404189af0cf60ba425c806103d626d2025c0571369011e33d81ea807f00fc0a0804b008d014e64f81551939011e0238cae809705a40a78d88805300a40b4817f1b0900b6051802c808f0584658403f82ae00fc0b48d5e807f053c0ab4031894a01f400084168053011c6564025997e05a46d4401780aa0eba009c01302aa05fc6624013998605a46dc400b8bea037c65440038026002c0018173024d)) (q (ReplayFast.packedGroup 1 0x1404e800100050026002901d0006002404b80008013001480e80cd0021000e001803280030604000400780060372002c18b0003000c00080070016) (ReplayFast.packedGroup 0 0x40048006800302740008005002100060068009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25143 : (runProg 6 (evenMask 217) (s25143,get4 s25143 0) p25143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h68 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s25143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4024,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,Z4993,Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z6380,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2802 63),Z7754,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4384,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1310,Z5476,Z1310,Z1310⟩,⟨Z2162,Z6684,Z2162,Z2162⟩,(R u60 Z3054 60)⟩,⟨⟨(R u14 Z476 14),Z4604,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u84 Z1453 84),(R Z5627 u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2335 45),(R Z6876 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3427⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4839,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5821 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R Z7339 u88 88),Z2575,Z2575⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1152,Z5017,Z1152,Z1152⟩,⟨(R Z1973 u104 104),(R Z6448 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2847,Z7830,Z2847,Z2847⟩⟩,⟨⟨(R Z298 u78 78),Z4454,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1349,Z5523,Z1349,Z1349⟩,⟨(R u107 Z2217 107),(R Z6757 u68 68),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z536 u43 43),Z4656,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u93 Z1493 93),Z5665,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2473,Z7004,Z2473,Z2473⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4864,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,(R Z6004 u68 68),Z1753,Z1753⟩,⟨(R u113 Z2614 113),(R Z7563 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4103,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,Z5052,Z1192,Z1192⟩,⟨(R u40 Z2038 40),Z6520,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u113 Z2921 113)⟩,⟨⟨Z353,Z4519,Z353,Z353⟩,⟨Z1380,Z5547,Z1380,Z1380⟩,⟨(R u60 Z2258 60),(R Z6813 u68 68),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u16 Z566 16),Z4739,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1528 93),(R Z5717 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2510 113),Z7212,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3563⟩,⟨⟨Z934,Z4899,Z934,Z934⟩,⟨Z1818,Z6096,Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R Z7680 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4338 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1221,Z5449,Z1221,Z1221⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6592,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,Z2989⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4556,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1414,Z5593,Z1414,Z1414⟩,⟨(R u45 Z2298 45),(R Z6845 u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3320⟩,⟨⟨(R u16 Z584 16),Z4809,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1590 93),(R Z5763 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z7262,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z4971 u103 103),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R u40 Z1836 40),Z6228,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2774,Z7725,Z2774,Z2774⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,Z4998,Z1127,Z1127⟩,⟨(R u40 Z1937 40),Z6396,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2817,Z7776,Z2817,Z2817⟩⟩,⟨⟨(R u14 Z264 14),Z4403,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1322,(R Z5484 u103 103),Z1322,Z1322⟩,⟨Z2171,(R Z6700 u64 64),Z2171,Z2171⟩,(R u60 Z3061 60)⟩,⟨⟨Z499,Z4614,Z499,Z499⟩,⟨(R u29 Z1470 29),Z5643,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6882 u64 64) u68 68),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3454⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4845,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5848,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z7364,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4083,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,Z5024,Z1158,Z1158⟩,⟨(R u40 Z1983 40),(R Z6468 u88 88),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u40 Z2856 40),(R Z7839 u64 64),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z316,Z4475,Z316,Z316⟩,⟨Z1356,Z5530,Z1356,Z1356⟩,⟨(R u107 Z2224 107),(R Z6761 u68 68),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u79 Z544 79),Z4668,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1500,Z5675,Z1500,Z1500⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z7029,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3506⟩,⟨⟨Z883,Z4871,Z883,Z883⟩,⟨Z1759,(R Z6020 u68 68),Z1759,Z1759⟩,⟨Z2628,Z7588,Z2628,Z2628⟩,Z3813⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,⟨(R Z1196 u88 88),Z5426,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2042 40),Z6536,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z2942⟩,⟨⟨Z359,Z4526,Z359,Z359⟩,⟨Z1385,Z5554,Z1385,Z1385⟩,⟨(R u107 Z2269 107),(R (R Z6825 u68 68) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3304⟩,⟨⟨(R u16 Z570 16),(R Z4743 u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1535 93),Z5723,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R Z7233 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3570⟩,⟨⟨(R Z959 u20 20),Z4956,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1822,Z6148,Z1822,Z1822⟩,⟨Z2748,(R (R Z7684 u64 64) u88 88),Z2748,Z2748⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4350,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R Z5456 u103 103),Z1254,Z1254⟩,⟨Z2136,Z6636,Z2136,Z2136⟩,(R Z2994 u124 124)⟩,⟨⟨Z406,Z4563,Z406,Z406⟩,⟨(R u60 Z1420 60),Z5599,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6850 u68 68),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3337⟩,⟨⟨Z595,Z4817,Z595,Z595⟩,⟨(R u16 Z1614 16),Z5772,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u49 Z2532 49),Z7275,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3639⟩,⟨⟨(R u29 Z1044 29),Z4977,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,(R Z6248 u88 88),Z1847,Z1847⟩,⟨Z2780,(R Z7732 u64 64),Z2780,Z2780⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4062,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1142 u88 88),(R Z5004 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1957,Z6412,Z1957,Z1957⟩,⟨(R Z2836 u103 103),(R Z7790 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z285,Z4415,Z285,Z285⟩,⟨Z1330,Z5501,Z1330,Z1330⟩,⟨Z2178,(R (R Z6719 u68 68) u88 88),Z2178,Z2178⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z507 u78 78),(R Z4631 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5654,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2360 109),(R Z6916 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3471⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4851 u103 103),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1723,(R Z5964 u68 68),Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R Z7503 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4088,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R Z5031 u103 103),Z1167,Z1167⟩,⟨Z2003,(R Z6484 u88 88),Z2003,Z2003⟩,⟨Z2868,Z7846,Z2868,Z2868⟩⟩,⟨⟨(R u79 Z328 79),Z4487,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1360,Z5535,Z1360,Z1360⟩,⟨(R (R u107 Z2236 107) u111 111),(R Z6773 u68 68),(R (R u107 Z2236 107) u111 111),(R (R u107 Z2236 107) u111 111)⟩,Z3196⟩,⟨⟨(R u79 Z550 79),Z4703,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1504 29),Z5698,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2494 49),(R Z7036 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3536⟩,⟨⟨(R u84 Z920 84),(R Z4878 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1763,Z6052,Z1763,Z1763⟩,⟨(R u84 Z2664 84),(R Z7626 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4318,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1204,Z5433,Z1204,Z1204⟩,⟨(R u40 Z2046 40),Z6556,(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2953⟩,⟨⟨Z365,Z4535,Z365,Z365⟩,⟨Z1396,(R Z5561 u103 103),Z1396,Z1396⟩,⟨(R u107 Z2275 107),(R Z6830 u68 68),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R u16 Z576 16),Z4749,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1555 29),(R Z5730 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),Z7244,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3589⟩,⟨⟨(R u84 Z972 84),Z4961,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1827,(R Z6188 u88 88),Z1827,Z1827⟩,⟨Z2754,(R Z7704 u64 64),Z2754,Z2754⟩,Z3879⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4356,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1281 93),Z5462,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,(R Z6652 u64 64),Z2150,Z2150⟩,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z441 65),Z4576,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1429 60),Z5608,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2322 109),(R Z6854 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3352⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4828,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1645,(R Z5791 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2552 113),Z7284,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3645⟩,⟨⟨(R u93 Z1077 93),Z4982,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6276,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2784,Z7737,Z2784,Z2784⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4070,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,Z5010,Z1146,Z1146⟩,⟨Z1969,Z6432,Z1969,Z1969⟩,⟨Z2840,Z7820,Z2840,Z2840⟩⟩,⟨⟨(R Z294 u78 78),Z4442,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1342,Z5516,Z1342,Z1342⟩,⟨Z2183,(R (R Z6752 u68 68) u88 88),Z2183,Z2183⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z511 u78 78),(R Z4642 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1488 93),Z5659,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6977 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3491⟩,⟨⟨(R u16 (R Z802 u15 15) 16),Z4857,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨Z1736,(R (R Z5984 u68 68) u88 88),Z1736,Z1736⟩,⟨(R u113 Z2604 113),Z7534,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1173,Z5038,Z1173,Z1173⟩,⟨(R u40 Z2034 40),Z6500,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7850 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z334 79),Z4507,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1374,Z5542,Z1374,Z1374⟩,⟨Z2242,(R Z6801 u68 68),Z2242,Z2242⟩,Z3207⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4716,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5710,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2506 113),Z7165,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3546⟩,⟨⟨(R u84 Z924 84),Z4885,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1789 u43 43),Z6080,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2675 u124 124),(R Z7643 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4331,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1211,Z5443,Z1211,Z1211⟩,⟨(R u40 Z2050 40),Z6576,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z4546,(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1409,Z5570,Z1409,Z1409⟩,⟨Z2283,(R Z6841 u68 68),Z2283,Z2283⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z580,Z4804,Z580,Z580⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5743,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2523 49),Z7252,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3613⟩,⟨⟨(R u84 Z1024 84),Z4967,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u40 Z1831 40),Z6212,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2763,Z7716,Z2763,Z2763⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4376,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),Z5469,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2158,Z6668,Z2158,Z2158⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z459,(R Z4592 u103 103),Z459,Z459⟩,⟨(R u84 Z1444 84),Z5618,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2329,(R Z6865 u68 68),Z2329,Z2329⟩,Z3359⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4833,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5798,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z7288,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3680⟩,⟨⟨Z1101,Z4987,Z1101,Z1101⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z6356 u88 88),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u63 Z2792 63),Z7748,(R u63 Z2792 63),(R u63 Z2792 63)⟩,(R Z4018 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4030,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1116,(R Z4994 u103 103),Z1116,Z1116⟩,⟨(R Z1920 u103 103),Z6384,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2805 63),Z7761,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z247,(R Z4390 u103 103),Z247,Z247⟩,⟨Z1311,Z5477,Z1311,Z1311⟩,⟨Z2164,(R Z6688 u64 64),Z2164,Z2164⟩,(R u60 Z3055 60)⟩,⟨⟨(R u14 Z478 14),Z4606,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u84 Z1456 84),(R Z5628 u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6878 u68 68),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3434⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4840,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5828 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7342 u64 64) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1153,Z5019,Z1153,Z1153⟩,⟨(R Z1974 u104 104),(R Z6452 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u40 Z2850 40),Z7833,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R Z299 u78 78),Z4462,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1353,(R Z5524 u103 103),Z1353,Z1353⟩,⟨(R u107 Z2218 107),(R Z6758 u68 68),(R u107 Z2218 107),(R u107 Z2218 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u79 Z539 79),Z4659,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1495 93),Z5667,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2482 u104 104) u111 111),Z7007,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4866,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R Z6008 u68 68),Z1754,Z1754⟩,⟨(R u113 Z2615 113),(R Z7565 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z5420,Z1193,Z1193⟩,⟨(R u40 Z2039 40),Z6524,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u113 Z2927 113)⟩,⟨⟨Z354,(R Z4522 u103 103),Z354,Z354⟩,⟨Z1382,Z5549,Z1382,Z1382⟩,⟨(R u60 Z2259 60),(R (R Z6819 u68 68) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z567,Z4740,Z567,Z567⟩,⟨(R u93 Z1530 93),Z5718,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2511 113),(R Z7214 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3564⟩,⟨⟨Z936,Z4952,Z936,Z936⟩,⟨(R u40 Z1819 40),Z6116,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2734,(R (R Z7681 u64 64) u88 88),Z2734,Z2734⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4340 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1224 u20 20),Z5452,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 Z2116 109),Z6596,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2990⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4558 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1416,Z5594,Z1416,Z1416⟩,⟨(R u45 Z2302 45),(R Z6846 u68 68),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3328⟩,⟨⟨Z585,Z4811,Z585,Z585⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5764 u103 103),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2529 49),(R Z7264 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3632⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z4972,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R u40 Z1837 40),(R Z6232 u64 64),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2775,Z7728,Z2775,Z2775⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1138,Z5000,Z1138,Z1138⟩,⟨(R u40 Z1940 40),(R Z6400 u64 64),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2820,Z7777,Z2820,Z2820⟩⟩,⟨⟨(R u14 Z267 14),Z4404,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1327,(R Z5486 u103 103),Z1327,Z1327⟩,⟨Z2175,Z6704,Z2175,Z2175⟩,(R u60 Z3062 60)⟩,⟨⟨Z500,Z4615,Z500,Z500⟩,⟨(R u29 Z1473 29),Z5645,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R (R Z6883 u64 64) u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3456⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4847,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5864,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z7383,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4084,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1160,Z5025,Z1160,Z1160⟩,⟨(R u40 Z1984 40),(R Z6472 u88 88),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u40 Z2859 40),Z7840,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R Z321 u15 15),Z4476,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1357,Z5532,Z1357,Z1357⟩,⟨(R u107 Z2225 107),(R Z6762 u68 68),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4694,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u29 Z1501 29),Z5676,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z7030 u64 64),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,Z3527⟩,⟨⟨(R Z905 u20 20),Z4872,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1760,(R Z6024 u68 68),Z1760,Z1760⟩,⟨(R u60 Z2645 60),Z7592,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4115,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1198 u88 88),Z5427,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2043 40),Z6544,(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z2946⟩,⟨⟨(R u40 Z360 40),Z4527,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1391,Z5555,Z1391,Z1391⟩,⟨(R u107 Z2270 107),(R (R Z6826 u68 68) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3305⟩,⟨⟨(R u16 Z571 16),Z4744,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R Z1552 u78 78),(R Z5725 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2515 113),(R Z7235 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨(R Z960 u20 20),Z4957,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u40 Z1823 40),Z6172,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2749,(R (R Z7686 u64 64) u88 88),Z2749,Z2749⟩,Z3876⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4351,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1255 29),Z5457,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2140,Z6640,Z2140,Z2140⟩,(R Z2995 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4564,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1423 60),(R Z5600 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2314 109),(R Z6851 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3339⟩,⟨⟨Z601,Z4821,Z601,Z601⟩,⟨(R u16 Z1620 16),Z5779,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2549 113),Z7276,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3641⟩,⟨⟨(R u29 Z1057 29),Z4979,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1852,Z6256,Z1852,Z1852⟩,⟨Z2781,Z7734,Z2781,Z2781⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4064,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),Z5005,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1960,Z6416,Z1960,Z1960⟩,⟨(R (R Z2837 u103 103) u127 127),Z7792,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z286,Z4422,Z286,Z286⟩,⟨Z1332,Z5510,Z1332,Z1332⟩,⟨Z2179,(R Z6726 u68 68),Z2179,Z2179⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z508 u78 78),(R Z4632 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1484 93),(R Z5655 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),Z6950,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3472⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4852,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1733,(R Z5968 u68 68),Z1733,Z1733⟩,⟨(R u49 Z2591 49),(R Z7509 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4090 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1170,(R Z5032 u103 103),Z1170,Z1170⟩,⟨(R u40 Z2031 40),(R Z6488 u88 88),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2871,(R Z7847 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z329,Z4494,Z329,Z329⟩,⟨Z1362,Z5537,Z1362,Z1362⟩,⟨(R (R u107 Z2237 107) u111 111),(R Z6774 u68 68),(R (R u107 Z2237 107) u111 111),(R (R u107 Z2237 107) u111 111)⟩,Z3197⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4704,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u29 Z1505 29),Z5700,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),(R Z7106 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3538⟩,⟨⟨(R u84 Z921 84),(R Z4879 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1765,Z6060,Z1765,Z1765⟩,⟨(R u84 Z2667 84),Z7628,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4322,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1205,Z5434,Z1205,Z1205⟩,⟨(R u40 Z2047 40),Z6560,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u40 Z366 40),Z4536,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1406,(R Z5562 u103 103),Z1406,Z1406⟩,⟨(R u107 Z2277 107),(R Z6832 u68 68),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R u16 Z577 16),Z4799,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5733,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2519 113),Z7245,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩,⟨⟨Z988,Z4962,Z988,Z988⟩,⟨Z1828,Z6196,Z1828,Z1828⟩,⟨Z2755,Z7712,Z2755,Z2755⟩,Z3880⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4362,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1286 93),Z5464,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z6656,Z2151,Z2151⟩,Z2999⟩,⟨⟨(R u65 Z446 65),Z4583,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1432 60),Z5610,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2323 109),(R (R Z6855 u64 64) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3353⟩,⟨⟨(R Z614 u80 80),Z4829,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5792 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z7285,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3649⟩,⟨⟨Z1091,(R Z4983 u103 103),Z1091,Z1091⟩,⟨(R (R Z1867 u68 68) u104 104),Z6284,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2785,Z7738,Z2785,Z2785⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4072,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),(R Z5013 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1970,Z6436,Z1970,Z1970⟩,⟨(R u40 Z2843 40),Z7821,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z295 u78 78),Z4444,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1345,Z5517,Z1345,Z1345⟩,⟨Z2184,(R Z6753 u68 68),Z2184,Z2184⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z512,(R Z4643 u103 103),Z512,Z512⟩,⟨(R u93 Z1489 93),Z5661,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6981 u64 64) u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4860 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,(R Z5988 u68 68),Z1749,Z1749⟩,⟨(R u113 Z2605 113),Z7552,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4095,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1174,Z5040,Z1174,Z1174⟩,⟨(R u40 Z2035 40),Z6508,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7851 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),Z4515,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,(R Z5543 u103 103),Z1375,Z1375⟩,⟨(R u60 Z2254 60),(R Z6802 u68 68),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3208⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4736,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u29 Z1509 29),Z5712,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),(R Z7169 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3547⟩,⟨⟨(R u84 Z925 84),Z4887,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1791 u43 43),Z6084,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u49 Z2682 49),(R Z7648 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4332,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1215,Z5444,Z1215,Z1215⟩,⟨(R u40 Z2053 40),Z6580,(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z2965⟩,⟨⟨(R u40 Z372 40),Z4547,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1410,Z5577,Z1410,Z1410⟩,⟨Z2286,(R Z6842 u68 68),Z2286,Z2286⟩,(R Z3316 u124 124)⟩,⟨⟨Z581,(R Z4805 u103 103),Z581,Z581⟩,⟨(R u93 Z1580 93),Z5745,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z7254,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩,⟨⟨(R u84 Z1030 84),Z4968,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1833,Z6216,Z1833,Z1833⟩,⟨Z2769,(R Z7717 u64 64),Z2769,Z2769⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4378,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,Z5471,Z1304,Z1304⟩,⟨Z2159,(R Z6672 u64 64),Z2159,Z2159⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u14 Z471 14),Z4595,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u84 Z1447 84),Z5620,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2332 45),(R Z6869 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3382⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4834,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5807,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z7289 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3682⟩,⟨⟨Z1107,Z4989,Z1107,Z1107⟩,⟨(R u45 Z1873 45),Z6364,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2795 63),Z7749,(R u63 Z2795 63),(R u63 Z2795 63)⟩,(R Z4019 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4031,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1117,Z4995,Z1117,Z1117⟩,⟨Z1924,Z6388,Z1924,Z1924⟩,⟨(R u63 Z2807 63),(R Z7762 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u14 Z261 14),Z4395,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1315,Z5479,Z1315,Z1315⟩,⟨Z2166,Z6692,Z2166,Z2166⟩,(R u60 Z3056 60)⟩,⟨⟨Z488,Z4607,Z488,Z488⟩,⟨(R Z1462 u124 124),Z5633,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2337 45),(R Z6879 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3451⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R Z4841 u103 103),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5830 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z7353,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4079,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,(R Z5021 u103 103),Z1154,Z1154⟩,⟨Z1975,(R Z6456 u88 88),Z1975,Z1975⟩,⟨(R u40 Z2852 40),Z7834,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z300,Z4464,Z300,Z300⟩,⟨Z1354,Z5527,Z1354,Z1354⟩,⟨(R u107 Z2219 107),(R Z6759 u68 68),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3158⟩,⟨⟨(R u107 Z542 107),Z4666,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1497 93),Z5668,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z7022,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4868 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R Z6012 u68 68),Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R Z7575 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4106,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1194,Z5421,Z1194,Z1194⟩,⟨(R u40 Z2040 40),Z6528,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u40 Z357 40),(R Z4523 u103 103),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1383,(R Z5551 u103 103),Z1383,Z1383⟩,⟨(R u60 Z2261 60),(R (R Z6820 u68 68) u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z568,Z4741,Z568,Z568⟩,⟨(R u93 Z1531 93),Z5720,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z7224,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3566⟩,⟨⟨Z954,Z4954,Z954,Z954⟩,⟨Z1820,Z6128,Z1820,Z1820⟩,⟨Z2742,(R Z7682 u88 88),Z2742,Z2742⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4343,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1226 u20 20),Z5454,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z6600 u64 64),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,Z2991⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R Z4559 u103 103),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1417 60),Z5596,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),(R (R Z6847 u64 64) u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3333⟩,⟨⟨Z589,Z4813,Z589,Z589⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5769,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2530 49),Z7272,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3633⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z4974,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1838,Z6240,Z1838,Z1838⟩,⟨Z2776,(R Z7729 u64 64),Z2776,Z2776⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,Z5002,Z1140,Z1140⟩,⟨Z1949,(R Z6404 u88 88),Z1949,Z1949⟩,⟨(R (R Z2834 u103 103) u127 127),Z7782,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z276,Z4406,Z276,Z276⟩,⟨Z1328,Z5489,Z1328,Z1328⟩,⟨Z2176,(R Z6708 u64 64),Z2176,Z2176⟩,(R u60 Z3066 60)⟩,⟨⟨Z501,Z4616,Z501,Z501⟩,⟨(R u29 Z1474 29),Z5648,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),(R Z6889 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3458⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4849,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5956 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),Z7390,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4086,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1161,Z5027,Z1161,Z1161⟩,⟨(R u40 Z1987 40),(R Z6476 u88 88),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R Z2862 u64 64),Z7844,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z322 u15 15),(R Z4482 u103 103),(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1358,Z5533,Z1358,Z1358⟩,⟨(R u107 Z2230 107),(R Z6769 u68 68),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u107 Z547 107),Z4696,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1502 29),(R Z5682 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),(R Z7033 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3528⟩,⟨⟨(R Z906 u20 20),Z4874,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1761,(R (R Z6028 u64 64) u68 68),Z1761,Z1761⟩,⟨(R Z2651 u20 20),Z7618,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4116,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1200,Z5431,Z1200,Z1200⟩,⟨(R u40 Z2044 40),Z6548,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u60 Z2949 60)⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4528,(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1394,Z5557,Z1394,Z1394⟩,⟨(R u107 Z2272 107),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3306⟩,⟨⟨Z573,Z4746,Z573,Z573⟩,⟨Z1553,(R Z5727 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3574⟩,⟨⟨(R u84 Z967 84),(R Z4958 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u40 Z1824 40),Z6180,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2750,(R (R Z7687 u64 64) u88 88),Z2750,Z2750⟩,Z3877⟩⟩,⟨⟨⟨Z163,Z4352,Z163,Z163⟩,⟨(R u29 Z1260 29),Z5459,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2144,Z6644,Z2144,Z2144⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z434 65),Z4572,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,Z5603,Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R Z6852 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3341⟩,⟨⟨Z607,Z4826,Z607,Z607⟩,⟨(R u16 Z1623 16),Z5781,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2550 113),Z7278,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3642⟩,⟨⟨(R u93 Z1070 93),Z4980,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z6260,Z1858,Z1858⟩,⟨Z2782,Z7735,Z2782,Z2782⟩,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1144 u88 88),Z5007,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,Z6424,Z1967,Z1967⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7795 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z289,Z4426,Z289,Z289⟩,⟨Z1333,Z5512,Z1333,Z1333⟩,⟨Z2180,(R (R Z6736 u68 68) u88 88),Z2180,Z2180⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z509,(R Z4634 u103 103),Z509,Z509⟩,⟨(R u93 Z1485 93),Z5656,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z6954,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3488⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4854,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1734,(R Z5976 u68 68),Z1734,Z1734⟩,⟨(R u113 Z2602 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4091 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1171,(R Z5034 u103 103),Z1171,Z1171⟩,⟨(R u40 Z2032 40),(R (R Z6492 u64 64) u88 88),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2877,(R Z7848 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u79 Z331 79),Z4495,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1368,Z5538,Z1368,Z1368⟩,⟨(R (R u107 Z2238 107) u111 111),(R Z6796 u68 68),(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,Z3198⟩,⟨⟨(R u107 Z554 107),Z4714,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5708,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2497 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3540⟩,⟨⟨(R u84 Z922 84),(R Z4881 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1787 u43 43),Z6064,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u84 Z2670 84),(R Z7629 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4326,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1209,Z5436,Z1209,Z1209⟩,⟨(R u40 Z2048 40),Z6564,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z4538,(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1407,(R Z5564 u103 103),Z1407,Z1407⟩,⟨Z2279,(R (R Z6838 u64 64) u68 68),Z2279,Z2279⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u16 Z578 16),Z4801,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1564 29),Z5734,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),(R Z7247 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3595⟩,⟨⟨(R u84 Z1017 84),Z4964,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 Z1829 40),Z6200,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2757,Z7714,Z2757,Z2757⟩,Z3881⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4364,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1287 93),(R Z5465 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z6660,Z2156,Z2156⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u65 Z447 65),Z4584,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1441 84),Z5612,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2325 109),(R Z6863 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3355⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4830 u103 103),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R Z1654 u88 88),(R Z5794 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2554 113),(R Z7286 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3651⟩,⟨⟨Z1095,Z4984,Z1095,Z1095⟩,⟨(R Z1868 u68 68),(R Z6292 u64 64),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2786,Z7739,Z2786,Z2786⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4074,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z5014,Z1148,Z1148⟩,⟨(R Z1971 u104 104),Z6440,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2844,Z7825,Z2844,Z2844⟩⟩,⟨⟨Z296,Z4450,Z296,Z296⟩,⟨Z1347,Z5521,Z1347,Z1347⟩,⟨Z2185,(R Z6754 u68 68),Z2185,Z2185⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z533 u15 15),(R Z4644 u103 103),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1490 93),Z5663,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6997,Z2435,Z2435⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4861,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,(R Z5992 u68 68),Z1750,Z1750⟩,⟨(R u113 Z2612 113),Z7559,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4096,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,Z5047,Z1186,Z1186⟩,⟨(R u40 Z2036 40),Z6512,(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u79 Z343 79),Z4516,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1377,Z5544,Z1377,Z1377⟩,⟨(R u60 Z2256 60),(R (R Z6805 u64 64) u68 68),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3209⟩,⟨⟨(R u107 Z558 107),Z4737,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5713,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2508 113),Z7183,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3548⟩,⟨⟨Z926,Z4894,Z926,Z926⟩,⟨(R u107 Z1799 107),Z6088,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2705 u61 61),(R Z7655 u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4334,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1216,Z5445,Z1216,Z1216⟩,⟨(R u40 Z2055 40),Z6584,(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z2978⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4554,(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨Z1411,Z5579,Z1411,Z1411⟩,⟨(R Z2294 u124 124),(R Z6843 u68 68),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3318⟩,⟨⟨(R u16 Z582 16),Z4806,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1581 93),Z5748,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R Z7256 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3615⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z4969,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1834,Z6220,Z1834,Z1834⟩,⟨Z2772,Z7720,Z2772,Z2772⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4379,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R Z5473 u103 103),Z1307,Z1307⟩,⟨Z2160,Z6676,Z2160,Z2160⟩,(R u107 Z3041 107)⟩,⟨⟨(R u14 Z472 14),Z4596,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u84 Z1450 84),Z5621,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6874 u68 68),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3385⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4836,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5809,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R Z7291 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3684⟩,⟨⟨Z1108,Z4991,Z1108,Z1108⟩,⟨(R u45 Z1879 45),Z6368,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u63 Z2796 63),Z7750,(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R Z4020 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4032,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,Z4997,Z1119,Z1119⟩,⟨(R u40 Z1936 40),Z6392,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2810,(R Z7765 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u14 Z262 14),Z4402,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1321,(R Z5483 u103 103),Z1321,Z1321⟩,⟨Z2170,Z6696,Z2170,Z2170⟩,(R u60 Z3060 60)⟩,⟨⟨Z489,Z4608,Z489,Z489⟩,⟨(R u29 Z1469 29),Z5634,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6880 u64 64) u68 68),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3452⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4844,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5845,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z7357,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3710⟩⟩,⟨⟨⟨Z35,Z4080,Z35,Z35⟩,⟨Z1155,Z5022,Z1155,Z1155⟩,⟨(R Z1976 u104 104),(R Z6460 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2853,Z7835,Z2853,Z2853⟩⟩,⟨⟨Z310,Z4470,Z310,Z310⟩,⟨Z1355,Z5528,Z1355,Z1355⟩,⟨(R u107 Z2223 107),(R Z6760 u68 68),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u79 Z543 79),Z4667,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5670,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7028,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4869,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R Z6016 u68 68),Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3803⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4107,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1195 u88 88),Z5422,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2041 40),(R Z6532 u64 64),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u16 Z358 16),(R Z4524 u103 103),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1384,Z5552,Z1384,Z1384⟩,⟨(R u60 Z2262 60),(R (R Z6824 u68 68) u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z569,Z4742,Z569,Z569⟩,⟨(R u93 Z1533 93),Z5721,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2513 113),(R Z7231 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3569⟩,⟨⟨(R Z957 u20 20),Z4955,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1821,Z6136,Z1821,Z1821⟩,⟨Z2743,(R Z7683 u88 88),Z2743,Z2743⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4344,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1227 u20 20),Z5455,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6632,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R Z4560 u103 103),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1419,Z5598,Z1419,Z1419⟩,⟨(R u45 Z2306 45),(R Z6849 u68 68),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3335⟩,⟨⟨Z594,Z4815,Z594,Z594⟩,⟨Z1606,Z5770,Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z7274,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3635⟩,⟨⟨Z1042,Z4975,Z1042,Z1042⟩,⟨Z1846,Z6244,Z1846,Z1846⟩,⟨Z2778,Z7730,Z2778,Z2778⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,Z5003,Z1141,Z1141⟩,⟨Z1956,Z6408,Z1956,Z1956⟩,⟨(R Z2835 u127 127),Z7789,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z277,Z4408,Z277,Z277⟩,⟨Z1329,Z5499,Z1329,Z1329⟩,⟨Z2177,(R Z6712 u64 64),Z2177,Z2177⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z506 u78 78),(R Z4623 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1477 29),Z5653,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),Z6912,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3470⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4850,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1712,(R Z5960 u68 68),Z1712,Z1712⟩,⟨(R u49 Z2589 49),(R Z7394 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4087,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1165,(R Z5029 u103 103),Z1165,Z1165⟩,⟨Z1996,(R Z6480 u88 88),Z1996,Z1996⟩,⟨Z2867,(R Z7845 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z323,(R Z4483 u103 103),Z323,Z323⟩,⟨Z1359,(R Z5534 u103 103),Z1359,Z1359⟩,⟨(R u107 Z2235 107),(R Z6770 u68 68),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3195⟩,⟨⟨(R u107 Z548 107),Z4702,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5688,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2491 49),(R Z7035 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3531⟩,⟨⟨(R Z907 u20 20),(R Z4876 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1762,Z6048,Z1762,Z1762⟩,⟨(R u84 Z2661 84),Z7625,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4314,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1203,Z5432,Z1203,Z1203⟩,⟨(R u40 Z2045 40),Z6552,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u16 Z364 16),Z4534,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1395,(R Z5559 u103 103),Z1395,Z1395⟩,⟨(R u107 Z2273 107),(R Z6829 u68 68),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3310⟩,⟨⟨Z574,Z4747,Z574,Z574⟩,⟨(R u29 Z1554 29),(R Z5728 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),Z7241,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩,⟨⟨(R u84 Z969 84),Z4959,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u40 Z1825 40),Z6184,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2753,Z7688,Z2753,Z2753⟩,Z3878⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4354,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1267 29),Z5460,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2146,Z6648,Z2146,Z2146⟩,Z2997⟩,⟨⟨(R u65 Z440 65),Z4575,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1426 60),Z5604,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),(R Z6853 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3351⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4827,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R Z1628 u64 64),Z5784,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2551 113),(R Z7282 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3644⟩,⟨⟨(R u93 Z1076 93),Z4981,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1865 u104 104),Z6272,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2783,Z7736,Z2783,Z2783⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4068,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1145 u88 88),Z5008,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1968,Z6428,Z1968,Z1968⟩,⟨(R (R Z2839 u103 103) u127 127),Z7818,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z292,Z4434,Z292,Z292⟩,⟨Z1335,(R Z5513 u103 103),Z1335,Z1335⟩,⟨Z2182,(R Z6743 u68 68),Z2182,Z2182⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z510 u78 78),(R Z4636 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1486 93),Z5658,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2381 u78 78),(R Z6973 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3489⟩,⟨⟨(R u16 Z797 16),Z4855,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1735,(R Z5980 u68 68),Z1735,Z1735⟩,⟨(R u113 Z2603 113),Z7522,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4092 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1172,Z5037,Z1172,Z1172⟩,⟨(R u40 Z2033 40),Z6496,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7849,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z332,Z4496,Z332,Z332⟩,⟨Z1369,Z5540,Z1369,Z1369⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6797 u68 68),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3206⟩,⟨⟨(R u79 Z555 79),Z4715,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1507 29),(R Z5709 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2505 49),Z7132,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3545⟩,⟨⟨(R u84 Z923 84),Z4884,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1788,Z6068,Z1788,Z1788⟩,⟨(R u84 Z2673 84),(R Z7631 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4330,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1210,Z5438,Z1210,Z1210⟩,⟨(R u40 Z2049 40),(R Z6568 u64 64),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u60 Z2961 60)⟩,⟨⟨(R u16 Z370 16),Z4539,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1408,Z5567,Z1408,Z1408⟩,⟨Z2281,(R Z6839 u68 68),Z2281,Z2281⟩,(R Z3314 u127 127)⟩,⟨⟨Z579,Z4802,Z579,Z579⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5736,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2522,Z7248,Z2522,Z2522⟩,Z3596⟩,⟨⟨(R u84 Z1019 84),Z4966,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 Z1830 40),Z6208,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2762,Z7715,Z2762,Z2762⟩,Z3882⟩⟩,⟨⟨⟨Z194,Z4375,Z194,Z194⟩,⟨(R u93 Z1292 93),Z5468,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2157,Z6664,Z2157,Z2157⟩,(R u60 Z3003 60)⟩,⟨⟨(R Z455 u77 77),(R Z4591 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1442,Z5615,Z1442,Z1442⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z6864 u68 68),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3357⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4831,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R Z1655 u80 80),Z5797,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),Z7287,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3675⟩,⟨⟨Z1096,Z4986,Z1096,Z1096⟩,⟨(R (R Z1869 u68 68) u104 104),Z6352,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2787,(R Z7740 u64 64),Z2787,Z2787⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4075,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1149,Z5016,Z1149,Z1149⟩,⟨(R Z1972 u104 104),Z6444,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u40 Z2846 40),(R Z7829 u64 64),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z297 u78 78),Z4452,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1348,Z5522,Z1348,Z1348⟩,⟨Z2187,(R Z6755 u68 68),Z2187,Z2187⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z534 u15 15) u43 43),Z4655,(R (R Z534 u15 15) u43 43),(R (R Z534 u15 15) u43 43)⟩,⟨(R u93 Z1492 93),(R Z5664 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),(R Z7000 u64 64),(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4863,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1751,(R Z5996 u68 68),Z1751,Z1751⟩,⟨(R u113 Z2613 113),(R Z7560 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,Z5049,Z1187,Z1187⟩,⟨(R u40 Z2037 40),Z6516,(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z349 u103 103),Z4518,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1378,Z5546,Z1378,Z1378⟩,⟨Z2257,(R Z6808 u68 68),Z2257,Z2257⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z565,Z4738,Z565,Z565⟩,⟨(R u93 Z1527 93),Z5715,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2509 113),Z7210,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3550⟩,⟨⟨Z927,Z4896,Z927,Z927⟩,⟨(R Z1814 u103 103),Z6092,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2708 113),(R Z7679 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4336,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1217,Z5447,Z1217,Z1217⟩,⟨(R u40 Z2056 40),Z6588,(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z2979⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4555,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1413,Z5588,Z1413,Z1413⟩,⟨(R u45 Z2297 45),(R Z6844 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3319⟩,⟨⟨(R u16 Z583 16),Z4808,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5757,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2526 49),Z7259,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3619⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4970,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u40 Z1835 40),Z6224,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2773,Z7721,Z2773,Z2773⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4382,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,Z5474,Z1309,Z1309⟩,⟨Z2161,Z6680,Z2161,Z2161⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z475,Z4603,Z475,Z475⟩,⟨Z1451,(R Z5625 u103 103),Z1451,Z1451⟩,⟨(R u45 Z2334 45),(R Z6875 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3422⟩,⟨⟨(R u79 Z767 79),Z4838,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5812,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R Z7292 u64 64),Z2574,Z2574⟩,Z3689⟩,⟨⟨Z1111,Z4992,Z1111,Z1111⟩,⟨(R u109 Z1905 109),Z6376,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2797,Z7752,Z2797,Z2797⟩,Z4023⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25143 ok25143)
