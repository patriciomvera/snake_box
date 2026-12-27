import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37322 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 8781623039076013375510) (lf 57349)) (node (lf 88255274414894044026257412) (lf 918844288233209928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 14227767374) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 9298240000213807661152) (lf 16443547845) (lf 16443547845))) (node (node (lf 40133852274697) (lf 3514795) (lf 1108016358136594480) (lf 40133852274697)) (node (lf 61026049777679) (lf 112159850332176) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 1080958476085805100) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091621) (lf 16846258284) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222791) (lf 954842291477438480) (lf 17181638744) (lf 11745222791)) (node (lf 103916265447573) (lf 138548666662936) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587207) (lf 8264961099116549947444) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329169461) (lf 1153051256106614792) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 16913031292) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 8855392002071987912728) (lf 1564861) (lf 1564861)) (node (lf 761941) (lf 7822320312737077985344) (lf 761941) (lf 761941)) (node (lf 141304224686305) (lf 17181032462) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1335435) (lf 3391803) (lf 118758262374436) (lf 1335435)) (node (lf 819750800901554310) (lf 112155958018115) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 43435608825863) (lf 7084333445201925619756) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638257863) (lf 1130493676490096662) (lf 15638257863) (lf 15638257863))) (node (node (lf 900799099506311300) (lf 3342703) (lf 8560262128882793775160) (lf 900799099506311300)) (node (lf 35737416622125) (lf 6641611572038928285712) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062962225558880396) (lf 7527091332868290822190) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211023) (lf 140754334695542) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731948680) (lf 878296495538143256) (lf 9003056061838852423768) (lf 9731948680)) (node (lf 65424633258023) (lf 7527055291976643887128) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603545) (lf 8855355988668131672116) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986667575) (lf 747674507178983436) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893705) (lf 954858784151855150) (lf 5972893705) (lf 5972893705)) (node (lf 4094074925) (lf 131952938975276) (lf 4094074925) (lf 4094074925)) (node (lf 778319) (lf 8265096213702441074752) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 101165002326036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 118758396592166) (lf 10000343173)) (node (lf 1417261) (lf 116561319477332) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 9297969755648862617644) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957033582820) (lf 1130504672680280102) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3020038157) (lf 3416479) (lf 118760409858116) (lf 3020038157)) (node (lf 1466419) (lf 819734302253563920) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 900815588220796974) (lf 7718232147) (lf 7718232147)) (node (lf 1974385) (lf 90169080578056) (lf 1974385) (lf 1974385))) (node (node (lf 5704425477) (lf 89620398915608) (lf 5704425477) (lf 5704425477)) (node (lf 7010591510958326464662) (lf 7084369463003828371480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493337) (lf 7527136373262611120182) (lf 123709622493337) (lf 123709622493337)) (node (lf 7852597337) (lf 1153029266142167052) (lf 7852597337) (lf 7852597337))) (node (node (lf 972878684850667656) (lf 864791194952532022) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309039) (lf 12080234548) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 1008916274136924232) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 134150351650836) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 972886377069330480) (lf 4764852231)) (node (lf 130304812884133) (lf 6641512492847125954576) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 8855337969871575646252) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1130533261190987832) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 13087408144) (lf 135253218738246) (lf 7527046280383705464964)) (node (lf 29140480991253) (lf 8855391997673941401616) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530437) (lf 1135002771931119662) (lf 119311307530437) (lf 119311307530437)) (node (lf 140753663525096) (lf 108860778528776) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 900803494129762328) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 9298077847537477845046) (lf 1810635) (lf 1810635)) (node (lf 1711436585126035516) (lf 1153051256375050252) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 794641) (lf 107215269249088) (lf 794641) (lf 794641)) (node (lf 106115624304824) (lf 12885606464) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 1080980466318344270) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 891795194289455126) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 9076545771971115532324) (lf 286739)) (node (lf 1026919682631049378) (lf 954873085252239432) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747322053) (lf 14227783764) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 1130493675819008012) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205143286557491204) (lf 3309923) (lf 140753998102576) (lf 9740205143286557491204)) (node (lf 91277957943850287122137102) (lf 123154966773776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551661581) (lf 9298239971626505338924) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 2097403) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175854093) (lf 107212048089104) (lf 135255500439656) (lf 26939175854093)) (node (lf 134702859460773) (lf 7084324427007554584600) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003847) (lf 864790089736650804) (lf 65426781003847) (lf 65426781003847)) (node (lf 134706483601589) (lf 1153056753664835592) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 48929945346069) (lf 918841537910636588) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 1134990677303279640) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 918839882334961728) (lf 15101305045) (lf 15101305045)) (node (lf 141304157569248) (lf 1153056754067488782) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 134151425392676) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1135019264605519939) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 783720898934194220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 1130494776941264932) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3482023) (lf 9003056044246666379320) (lf 1138699)) (node (lf 62126769446959) (lf 8264925050528321617936) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028197556295) (lf 8264961095818015064110) (lf 61028197556295) (lf 61028197556295)) (node (lf 61030076637231) (lf 9076428662987640897544) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10134659219) (lf 819744752580083736) (lf 9076897081329353392216) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 8264925054926368129048) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401673) (lf 1080962874132250676) (lf 5973401673) (lf 5973401673)) (node (lf 16577872102) (lf 9395634188) (lf 16577872102) (lf 16577872102))) (node (node (lf 101715094462613) (lf 1080959575597277230) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107757) (lf 105564793733166) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490649) (lf 1080969471202082880) (lf 141302345490649) (lf 141302345490649)) (node (lf 3514795) (lf 9002839851673342902292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3375437) (lf 134151559610406) (lf 11074117765)) (node (lf 59926403964941) (lf 1135023665269669972) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933166948361) (lf 7822239236948668891180) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033566408) (lf 1130537658029604902) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 5167489029) (lf 3539325) (lf 134153572876356) (lf 5167489029)) (node (lf 3691405331) (lf 864770298527350800) (lf 3691405331) (lf 3691405331)) (node (lf 1089987672217763986) (lf 8855337970971087274030) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 62129722695729) (lf 1098953083654111240) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108257235091) (lf 1008895936929988632) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 8264961083723387158552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866671256) (lf 8265006136212335362102) (lf 123159866671256) (lf 123159866671256)) (node (lf 1693418338862825560) (lf 118756651761676) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 761869) (lf 100060793167926) (lf 761869) (lf 761869)) (node (lf 12953575599) (lf 131953475846196) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 954875276826361932) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 8781695095570539806740) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 15570108464) (lf 9597689991)) (node (lf 1062952877763674276) (lf 684626313432203280) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 918828887755554860) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722662989) (lf 140754334187576) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1171471) (lf 878300893047848976) (lf 9076770970644182138950) (lf 1171471)) (node (lf 64325255864357) (lf 94568200896536) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 9298113871936450363438) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662547) (lf 118756383326216) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777027746147745798) (lf 13691805772) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105565532897460) (lf 918817892102406168) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056415) (lf 1080963973643878454) (lf 2056415) (lf 2056415)) (node (lf 141304224653533) (lf 1153055654421626892) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1297089473536000016) (lf 105564055715904) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 140750441922744) (lf 112163608428616) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 138546787303502) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 101165136543766) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1098968476816900132) (lf 1204357)) (node (lf 1368103) (lf 1080973869248479299) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 15033172054) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986864231) (lf 1130537656284774412) (lf 7986864231) (lf 7986864231))) (node (node (lf 110510650499207) (lf 3228009) (lf 9002902921859335503928) (lf 110510650499207)) (node (lf 105015105872015) (lf 6641602564839673528336) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 810743595673223214) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 140754334449752) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1140957193) (lf 1134986279256350736) (lf 135255768875116) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 7822194189957278826520) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 9298023803242437673012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980628) (lf 9076464693983683182604) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31337759301641) (lf 1008913530458210348) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056371) (lf 98967589650476) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 8855355995265201438784) (lf 16980353237) (lf 16980353237)) (node (lf 141303352131776) (lf 7969669061156398088212) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 9076870031144286797860) (lf 2483101701)) (node (lf 3154468875) (lf 5772001347) (lf 3154468875) (lf 3154468875)) (node (lf 109964519030918) (lf 7084360466799689891884) (lf 109964519030918) (lf 109964519030918)) (node (lf 9076870068535266164902) (lf 1130512369127571492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3408249) (lf 9076870042139403075640) (lf 11476770955)) (node (lf 62125695672337) (lf 7084360451406527102992) (lf 62125695672337) (lf 62125695672337)) (node (lf 12322920480632667160590) (lf 7527136368864564609070) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507192090799) (lf 6789068426640514777096) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161436819) (lf 900803493190197272) (lf 1153056760107286632) (lf 14161436819)) (node (lf 101717107957911) (lf 7084360455804573614104) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 8855392017465150701620) (lf 6510288981) (lf 6510288981)) (node (lf 16577773750) (lf 1098955282677366796) (lf 16577773750) (lf 16577773750))) (node (node (lf 119309428007063) (lf 864790095440904244) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980123837) (lf 116559910174766) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668572) (lf 9298239982621621616704) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211529) (lf 1153029266679037972) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 9076870032243798425638) (lf 13221798021)) (node (lf 59926403915789) (lf 138549404860502) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 7527136367765052981292) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742763) (lf 138003205521456) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787531) (lf 3441023) (lf 9076770969544670511172) (lf 112709673787531)) (node (lf 16308936883) (lf 9298023783451228373008) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 918829987267182638) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107241) (lf 8560117987306438590472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136316053) (lf 1135014318682636312) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 7527136356769936703512) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 900819986267308086) (lf 761939) (lf 761939)) (node (lf 1693417238545760312) (lf 135249326424076) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14899396750) (lf 1135007172595253302) (lf 14899396750) (lf 14899396750)) (node (lf 1564847) (lf 116560447045686) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 954875276960628812) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 9003083046053221351444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3473755) (lf 16509747248) (lf 10134610055)) (node (lf 1062952877763625100) (lf 8855121781696298680336) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 94563771990060) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 140754334285892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81605370723237347941498886) (lf 864780748316999696) (lf 9076870049835984470086) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 105563317338136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206549) (lf 8855446057362144362542) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 134149546344456) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 1335382) (lf 10268893331) (lf 10268893331)) (node (lf 105565532881048) (lf 9298077831044803428376) (lf 105565532881048) (lf 105565532881048)) (node (lf 1126021967398977738) (lf 8855392018564662329398) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9445872513900345000124) (lf 1153012773601722382) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 417827) (lf 1008911880586788928) (lf 417827) (lf 417827)) (node (lf 614467) (lf 123158724870216) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1008922871206690900) (lf 6778560549) (lf 6778560549)) (node (lf 3260711) (lf 107762206408726) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 107763145932836) (lf 1204359)) (node (lf 10847144912192639614982) (lf 112155421147203) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 138553498501216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 1130504671472320532) (lf 7986798631) (lf 7986798631))) (node (node (lf 110511187370117) (lf 3244397) (lf 130854232637496) (lf 110511187370117)) (node (lf 1071961176664260774) (lf 774698305979777040) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886822541) (lf 8855247898978539700270) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368015970476) (lf 1130534364192292972) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 79724190736521) (lf 10939990040) (lf 17181818990) (lf 79724190736521)) (node (lf 1499191) (lf 9297933715856727310360) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 8855337974269622157364) (lf 1777753) (lf 1777753)) (node (lf 1135041811574325428) (lf 7305649320498383061004) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5972893717) (lf 864786796906020910) (lf 5972893717) (lf 5972893717)) (node (lf 4362575925) (lf 112161729380396) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 1008911876090347584) (lf 6510338127) (lf 6510338127)) (node (lf 3219847) (lf 8781397857995132813332) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 101166210285606) (lf 2483200005)) (node (lf 11745452171) (lf 138549404860494) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 7822230229749414133804) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 1130534359360454692) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624500363) (lf 3187075) (lf 108864805060676) (lf 13624500363)) (node (lf 11216124826914795126800) (lf 8855247882485865283600) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 8265006131814288850990) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796782) (lf 675614714117668872) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3556974613) (lf 107212584894488) (lf 3556974613) (lf 3556974613)) (node (lf 135802102669479) (lf 7822230218754297856024) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 1135006070466068532) (lf 6510288969) (lf 6510288969)) (node (lf 7986913337) (lf 9002839847275296391180) (lf 7986913337) (lf 7986913337))) (node (node (lf 119309428007049) (lf 107214464008244) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564735) (lf 138550143057966) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 1135017065582280776) (lf 827459) (lf 827459)) (node (lf 3391755) (lf 118757188632596) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1098979471933243440) (lf 1543577607)) (node (lf 90673421238057828838834188) (lf 1135039058432458864) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502125705) (lf 8265006130714777223212) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 1130511270958104632) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552868493) (lf 116561319460899) (lf 127556637229126) (lf 112711552868493)) (node (lf 8929043885775664726162) (lf 9298077826646756917264) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 954858784151945262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011731837160) (lf 107761266884616) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 954862087250813074) (lf 13087653934) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543157) (lf 8265006119719660945432) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 918834384776822838) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 9002983962463372509196) (lf 2072701) (lf 2072701))) (node (node (lf 204817) (lf 918839882200670272) (lf 204817) (lf 204817)) (node (lf 4362543153) (lf 109964048269376) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 1135019264605601868) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 1153055654958497812) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 1108004263508508720) (lf 13355901063)) (node (lf 61026184060967) (lf 98965710602256) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302214667) (lf 8265096202707324796972) (lf 5302214667) (lf 5302214667)) (node (lf 132507057873101) (lf 1130538759688732742) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956871) (lf 918841536031588368) (lf 129756868477016) (lf 9731956871)) (node (lf 101716973740181) (lf 116558433779736) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 7379517383576880857140) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 64329148440629) (lf 9076770936559321677832) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 100615582834823) (lf 15033983072) (lf 100615582834823) (lf 100615582834823)) (node (lf 516147) (lf 1080947480969461784) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 1135007169977696310) (lf 8389402717) (lf 8389402717)) (node (lf 210014640652350) (lf 9076689875064563744782) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1466531) (lf 1135012670153392192) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 13690912844) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 9298167936022699835476) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 129752439291926) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 9076870023447705403414) (lf 90117)) (node (lf 99517413499013) (lf 109956397858883) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 704590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1130504670667014152) (lf 16443547813) (lf 16443547813))) (node (node (lf 9739988966106397196292) (lf 3162467) (lf 140753461166128) (lf 9739988966106397196292)) (node (lf 91277957943850287122169894) (lf 9664315408) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 1135001672419557420) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 16846274670) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 783705509597364358) (lf 954870333050617872) (lf 129757942218856) (lf 783705509597364358)) (node (lf 101716973625493) (lf 6420241640352802766872) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 8855256909476329340980) (lf 65426915254343) (lf 65426915254343)) (node (lf 64328208916533) (lf 9076870015751124008968) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1677910037) (lf 783720904101576748) (lf 1677910037) (lf 1677910037)) (node (lf 1548467) (lf 9298113859841822457880) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 900825484362317888) (lf 8389369933) (lf 8389369933)) (node (lf 141304224686273) (lf 1153049057485979662) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1597579) (lf 3473723) (lf 127554355527716) (lf 1597579)) (node (lf 1035927981531652258) (lf 1008918479804039244) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 56630687948871) (lf 7379481350381815316524) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257831) (lf 16845553686) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803497552822404) (lf 3375473) (lf 8781623057767711047736) (lf 900803497552822404)) (node (lf 26941189365777) (lf 6715398548333900709904) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062970472097464460) (lf 819750794927980590) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584210991) (lf 76974940848136) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731932296) (lf 783715955561054232) (lf 9076843038133824847960) (lf 9731932296)) (node (lf 65424633159703) (lf 783709903281045528) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 9298077846437966217268) (lf 53332287348809) (lf 53332287348809)) (node (lf 65428660084791) (lf 828739301008605196) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5973155865) (lf 95663283527726) (lf 5973155865) (lf 5973155865)) (node (lf 499765) (lf 138550008840236) (lf 499765) (lf 499765)) (node (lf 1843423) (lf 8855392024062220468288) (lf 1843423) (lf 1843423)) (node (lf 3416479) (lf 7969822183543728963604) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 127554489745446) (lf 11074084997)) (node (lf 26941055131685) (lf 1008922877850550356) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964745) (lf 7084369473998944649260) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461640) (lf 1130512369261789222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5167521805) (lf 3441021) (lf 127556503011396) (lf 5167521805)) (node (lf 3691421747) (lf 8855256889685120040976) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 7822320302841473335342) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 9076536749378697986056) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704687637) (lf 83568655622168) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925158) (lf 7379517368183718068248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307448473) (lf 864791189248278582) (lf 119311307448473) (lf 119311307448473)) (node (lf 7852597305) (lf 108861046964236) (lf 7852597305) (lf 7852597305))) (node (node (lf 972878684850651272) (lf 864791188510081078) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516151) (lf 116560312827956) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1080973869248593992) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 135249863294996) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 1062958370958917680) (lf 2617434119)) (node (lf 130303739076749) (lf 6715299469142098378768) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 9298059827641410191404) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722712141) (lf 1130534360702631992) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918828891648401546) (lf 774708755769425936) (lf 17181491270) (lf 918828891648401546)) (node (lf 64324987412517) (lf 9298113855443775946768) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771155) (lf 954858784286212142) (lf 134704738771155) (lf 134704738771155)) (node (lf 1990771) (lf 7969885227341442498568) (lf 1990771) (lf 1990771))) (node (node (lf 47832447000599) (lf 13422362659) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 8265042148516679974936) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 954863182198456374) (lf 2056413) (lf 2056413)) (node (lf 14020088509751603462204) (lf 9076870017950147264524) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 794689) (lf 954868685058244672) (lf 794689) (lf 794689)) (node (lf 1153027620231151800) (lf 123158187999296) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1135023662652096590) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 10066722838) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 891802890870849572) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 109956934729795) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 123159530176596) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 137998104920076) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205143287027277830) (lf 3342691) (lf 107764488110136) (lf 9740205143287027277830)) (node (lf 91277957943849737030778894) (lf 131951059927056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12249124504285601153092) (lf 6715425586424339398702) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507057627309) (lf 1130533263338471512) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1140973577) (lf 1008895936393117712) (lf 17181769832) (lf 1140973577)) (node (lf 134702322458773) (lf 7379472332187444281368) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 7822284277342989189172) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461525) (lf 78074720927756) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677910025) (lf 107213927071788) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 9298167903037351002136) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 7822338327135587500096) (lf 15101305037) (lf 15101305037)) (node (lf 141304157569216) (lf 675621311187435540) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1089541) (lf 3408193) (lf 135250937036836) (lf 1089541)) (node (lf 1400875) (lf 1135019269370642508) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 8264925065921484406828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 137999715532836) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 3277173) (lf 9076843020541638803512) (lf 1006739467)) (node (lf 62125695688721) (lf 8855220860888101011472) (lf 62125695688721) (lf 62125695688721)) (node (lf 61028197523471) (lf 8855256906177794457646) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449927759) (lf 78074452492296) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 864780748853870616) (lf 1153056759033544792) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 8855220865286147522584) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106505241) (lf 1135006070466002996) (lf 48934106505241) (lf 48934106505241)) (node (lf 135805928259766) (lf 972854491231944716) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119307280507029) (lf 1135002774548742190) (lf 119307280507029) (lf 119307280507029)) (node (lf 1024061) (lf 109962840309806) (lf 1024061) (lf 1024061)) (node (lf 141302345474265) (lf 1135012667535835200) (lf 141302345474265) (lf 141302345474265)) (node (lf 3547567) (lf 9076626827968315326484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 135251071254566) (lf 13221601413)) (node (lf 26941055082509) (lf 1135023662652096579) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 819749695953223724) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 138001057775664) (lf 1925227) (lf 1925227))) (node (node (lf 5167751181) (lf 3359103) (lf 135253084520516) (lf 5167751181)) (node (lf 7717969971) (lf 7822284257551779889168) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 9298059828740921819182) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171752) (lf 1107960283043069960) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 117110136283283) (lf 1008913529116033048) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 8855256894083166552088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311240331416) (lf 8855301946572114755638) (lf 119311240331416) (lf 119311240331416)) (node (lf 1693418338862825528) (lf 127552744914956) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1279072875734794252) (lf 100066497577014) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1581247) (lf 138550545711156) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 112155958034508) (lf 1990887) (lf 1990887)) (node (lf 3162391) (lf 9076843000750429503508) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 15838576688) (lf 10134560903)) (node (lf 1062944631225090188) (lf 7822104113566684741648) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262138234951729288) (lf 8265060173910305767468) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722662957) (lf 16845930564) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 43433863553039) (lf 819744752043212816) (lf 8781695123058330501190) (lf 43433863553039)) (node (lf 64325255864341) (lf 95667712540696) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 1008901980485763118) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 127552476479496) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546404981246148614) (lf 1335374) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 864792845495992472) (lf 7822338305145354944536) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 1135007169977630774) (lf 1728715) (lf 1728715)) (node (lf 141304224653501) (lf 1153056753933271052) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 303139) (lf 105558888177728) (lf 303139) (lf 303139)) (node (lf 140750441906360) (lf 13422411848) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 1080987063388209230) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 7969822184643240591382) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1107975676205858852) (lf 1335429)) (node (lf 56628540203047) (lf 1080973874818842696) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 16107044950) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 1130512367651176462) (lf 7449927751) (lf 7449927751))) (node (node (lf 110511187370119) (lf 3309929) (lf 118759604551736) (lf 110511187370119)) (node (lf 131404458746023) (lf 6715389541134645952528) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 7822230230848925761582) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 1130533264412213352) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 26939175837705) (lf 1134996725959720976) (lf 17181802604) (lf 26939175837705)) (node (lf 9002839869819446395028) (lf 774702704563159064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 900818886755680308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1135041812513980596) (lf 1153002877862707212) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48929945346057) (lf 1080958479508570156) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056363) (lf 100067101294636) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 9298077853035035983936) (lf 16980353229) (lf 16980353229)) (node (lf 1157563658807279808) (lf 90169885884436) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 1153055656032239652) (lf 4630585349)) (node (lf 11745468587) (lf 13086933070) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 7379508371979579588652) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 16845668388) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3424633) (lf 1153052358839484472) (lf 13624254603)) (node (lf 62126769446929) (lf 7527082309176361648144) (lf 62126769446929) (lf 62126769446929)) (node (lf 12322920488879339945998) (lf 864786791201767470) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192058031) (lf 81372987424776) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 945853788350218387) (lf 900827138058944536) (lf 1153052362329145452) (lf 945853788350218387)) (node (lf 105015777091751) (lf 7379508360984463310872) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 9298113875234985246772) (lf 53332287332377) (lf 53332287332377)) (node (lf 135805928259766) (lf 1107962482066325516) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 101715094446217) (lf 900827139937992756) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 11677646894) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668568) (lf 9298077857433082495048) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293449) (lf 108861583835156) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3408207) (lf 1153052357631524902) (lf 7231862348606289805445)) (node (lf 90671650296583557193433100) (lf 138546787303491) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 864785691690139692) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 138004547862576) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 3473791) (lf 8781695121958818873412) (lf 112711552835723)) (node (lf 12282388627) (lf 8265042144118633463824) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 8265060175009817395246) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419363565) (lf 8707691939896383438856) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117110136283269) (lf 11544059948) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655861) (lf 864774696573861912) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 7822320307239519846454) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 17181016076) (lf 2072827) (lf 2072827))) (node (node (lf 14899724438) (lf 1135007169977540662) (lf 14899724438) (lf 14899724438)) (node (lf 1581121) (lf 12214517814) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 8265096220299510841420) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 9076870022348193775636) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 2097200) (lf 11208351879)) (node (lf 1433647) (lf 9297843639466133225488) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 1008900880974069804) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 16845946950) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105863934074886) (lf 864770297789153296) (lf 9076897071433748742214) (lf 9961593105863934074886)) (node (lf 93091568025198314593337364) (lf 109961363914776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 9298167915131978907694) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566579) (lf 135249057988616) (lf 8389566579) (lf 8389566579))) (node (node (lf 100615582834835) (lf 15033172003) (lf 100615582834835) (lf 100615582834835)) (node (lf 516157) (lf 954846689524039704) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 9298113876334496874550) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 9529851918) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 131954818023496) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1080980466318360660) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 108861718052886) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 108862657576996) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 112163272900684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 138554572243056) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 16845537300) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187435657) (lf 3309933) (lf 134152767569976) (lf 110511187435657)) (node (lf 1071952929991475342) (lf 8264916043329066860560) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629901) (lf 9297969756748374245422) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298226494919463764140) (lf 1130537662727225452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79724123619464) (lf 10201096216) (lf 135256305746036) (lf 79724123619464)) (node (lf 31339772796967) (lf 6715398552731947221016) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 9298059832039456702516) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 90169349013516) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 864786790463569966) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575917) (lf 11543363628) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 1080969471202017344) (lf 794719) (lf 794719)) (node (lf 3260675) (lf 9932505108) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 9002839861568947552294) (lf 4630683653)) (node (lf 15772016811) (lf 138546787237955) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 810742496698466348) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789404873) (lf 1130537657895387172) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 909820592747806859) (lf 3219847) (lf 7969885260326791331908) (lf 909820592747806859)) (node (lf 91882494649641645491191824) (lf 9297969740255699828752) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 8855301942174068244526) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268718) (lf 6789077433839769534472) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5704458261) (lf 954852741401444376) (lf 5704458261) (lf 5704458261)) (node (lf 135802102669463) (lf 810731501582188568) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288921) (lf 9298167918430513791028) (lf 6510288921) (lf 6510288921)) (node (lf 7986815065) (lf 9076626823570268815372) (lf 7986815065) (lf 7986815065))) (node (node (lf 828746454143238280) (lf 1008905283517022260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592311) (lf 100067638165556) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 8265096218100487585864) (lf 876647) (lf 876647)) (node (lf 3522827) (lf 127553281785876) (lf 3522827) (lf 3522827)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 1107986671322202160) (lf 2617319431)) (node (lf 95119232770189) (lf 1135039060579942512) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 8855301941074556616748) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 1130512370469748792) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 734170311808974864) (lf 129755660517446) (lf 112711552835717)) (node (lf 1482805) (lf 954842291477528592) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 95663283617838) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124990184) (lf 7969876220142187741192) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7822230218758660702340) (lf 12080930868) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639449) (lf 8855301930079440338968) (lf 3825639449) (lf 3825639449)) (node (lf 1558297154291384394) (lf 918834385313693750) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 1711436585663037532) (lf 9003056020057410568204) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 532505) (lf 918841539252813888) (lf 532505) (lf 532505)) (node (lf 11806208975238779568176) (lf 112163071557696) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 8855446073854818779212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178785) (lf 1153056754470141972) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 1071984262045827120) (lf 13356032135)) (node (lf 61026184060943) (lf 100065222246416) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 8855392013067104190508) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 140754334302278) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96216999387271) (lf 89619861979152) (lf 130856380121176) (lf 96216999387271)) (node (lf 134702591025331) (lf 10201251864) (lf 134702591025331) (lf 134702591025331)) (node (lf 9002984002601856041108) (lf 819754093462863924) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566549) (lf 8781695088973470040072) (lf 8389566549) (lf 8389566549))) (node (node (lf 12282159251) (lf 16107462768) (lf 12282159251) (lf 12282159251)) (node (lf 516139) (lf 1134990677303214104) (lf 516139) (lf 516139)) (node (lf 794717) (lf 8855446061760190873654) (lf 794717) (lf 794717)) (node (lf 210014640521278) (lf 118756785979406) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1351717) (lf 1135012667535679552) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 123158993305676) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 9298239993616737894484) (lf 16443613413) (lf 16443613413)) (node (lf 3506477) (lf 130851950936086) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 9076897045045469675542) (lf 155653)) (node (lf 125906229502117) (lf 109964249645128) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 15033172046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 16845438984) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760533807327459983364) (lf 3195235) (lf 1108019656671526960) (lf 79791760533807327459983364)) (node (lf 91277957880799342247591950) (lf 116557896908816) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 42336231399437) (lf 8855446056262632734764) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 16846323828) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1187857) (lf 89619862044688) (lf 130857453863016) (lf 1187857)) (node (lf 134702591025317) (lf 6641602569237720039448) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 9297978767246163886132) (lf 48934106488855) (lf 48934106488855)) (node (lf 112434676543674628493180980) (lf 1153052355618258952) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13745439023113) (lf 864785697394393132) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 1008889885857857560) (lf 1548459) (lf 1548459)) (node (lf 761933) (lf 8265042170506912530496) (lf 761933) (lf 761933)) (node (lf 141304224555201) (lf 9076870019049658892302) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335443) (lf 3522875) (lf 129753378816036) (lf 1335443)) (node (lf 1035923583015338118) (lf 1080976068271767619) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834057990151) (lf 783720898397323308) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577847527) (lf 1130533258909286422) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803498022609030) (lf 3408241) (lf 9002983986652628320312) (lf 900803498022609030)) (node (lf 62125695688749) (lf 7084333429808762830864) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854107422429315212) (lf 7822239238048180518958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856700463) (lf 7969624018563054534664) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1204243) (lf 878297595049787416) (lf 1153049062452035672) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 7822203197156533583896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288983) (lf 98961818501172) (lf 6510288983) (lf 6510288983)) (node (lf 7986798679) (lf 882782497342357516) (lf 7986798679) (lf 7986798679))) (node (node (lf 48932092846089) (lf 1008901984982138926) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107765) (lf 98967723868206) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 9298113881832055013440) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 8707691946493453205524) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 129753513033766) (lf 13221568645)) (node (lf 26941055131661) (lf 1080980466318344259) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 7527091331768779194412) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542600) (lf 16845684774) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42334217707533) (lf 3473789) (lf 129755526299716) (lf 42334217707533)) (node (lf 3557187603) (lf 9297978747454954586128) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 900815588757667886) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 91268592222216) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 83418980840614172431630340) (lf 107212584960024) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 819738700300075032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622395033) (lf 7822284278442500816950) (lf 123709622395033) (lf 123709622395033)) (node (lf 7852466233) (lf 8707754992490189996044) (lf 7852466233) (lf 7852466233))) (node (node (lf 172045) (lf 878307492667850806) (lf 172045) (lf 172045)) (node (lf 516143) (lf 12080300084) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 9298167929425630068808) (lf 1876163) (lf 1876163)) (node (lf 3326223) (lf 17181081620) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 1107994367903711280) (lf 4764917767)) (node (lf 130304812884109) (lf 7084234350616960499728) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044953874296258756) (lf 918828887218683948) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722712109) (lf 1130537659237564472) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 918828891447050372) (lf 878296495001272336) (lf 8560262136579375169606) (lf 918828891447050372)) (node (lf 64324987412501) (lf 8855446040869469945872) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530389) (lf 8265096203806836424750) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986913395) (lf 8560181037701221892104) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832446984199) (lf 13423370312) (lf 47832446984199) (lf 47832446984199)) (node (lf 106115288719513) (lf 8855337958876459368472) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 100061330128950) (lf 1827027) (lf 1827027)) (node (lf 141304224719085) (lf 1153052355886694412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362280977) (lf 954868679756505152) (lf 4362280977) (lf 4362280977)) (node (lf 1153027620231151800) (lf 131954281152576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 123151745466446) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 972859988790083606) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 11006246948) (lf 1106053)) (node (lf 1026919682161262724) (lf 109964249710664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111478853765) (lf 131955623329876) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 16845471756) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205143287027277828) (lf 3178857) (lf 9076680890955053170744) (lf 9740205143287027277828)) (node (lf 96218744414351) (lf 138548129792016) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052438445024641036) (lf 7084360467899201519662) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127590605) (lf 1130537661385048152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175854089) (lf 1080953530431176720) (lf 130857722298476) (lf 26939175854089)) (node (lf 6936804533563976614036) (lf 7527046284777389129752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 864790090273521716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461493) (lf 666609713886167052) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825410071) (lf 954870334929666092) (lf 3825410071) (lf 3825410071)) (node (lf 2056383) (lf 9298239960631389061144) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 918839882871832640) (lf 16980386013) (lf 16980386013)) (node (lf 141304157438144) (lf 6789077440436839301140) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 872488965) (lf 3522881) (lf 17181212708) (lf 872488965)) (node (lf 3154485291) (lf 116553870327875) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821735768159698950) (lf 8855220876281263800364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 1130504672546062372) (lf 16577781927) (lf 16577781927))) (node (node (lf 9814001136676590682123) (lf 3252619) (lf 9003074058645175894072) (lf 9814001136676590682123)) (node (lf 35737416605713) (lf 9297942718657935556624) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322920488879339946054) (lf 9297978763947629002798) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 5534689829625983565832) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 864774695835664408) (lf 9076870068527682142312) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 9297942723055982067736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973401625) (lf 954862082821095476) (lf 5973401625) (lf 5973401625)) (node (lf 16577872054) (lf 1062926485121531916) (lf 16577872054) (lf 16577872054))) (node (node (lf 101715094462601) (lf 1135002771931029550) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 112161863598126) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095064) (lf 8855446067257749012544) (lf 123709958095064) (lf 123709958095064)) (node (lf 3383707) (lf 107762072190996) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 17181229094) (lf 11074183301)) (node (lf 59926672416805) (lf 1135023667417153620) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745161) (lf 8264961094718503436332) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 138001997414448) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 17181474884) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 8265006115321614434320) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 918829986730311726) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792662171696) (lf 101164197019656) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 99516071190661) (lf 1134996726496591896) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 9297978751853001097240) (lf 1515577) (lf 1515577)) (node (lf 123159866572952) (lf 9298023804341949300790) (lf 123159866572952) (lf 123159866572952)) (node (lf 1693418338862694456) (lf 129751768203276) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12819030159) (lf 100061330038838) (lf 12819030159) (lf 12819030159)) (node (lf 12819292335) (lf 105565330604086) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 1008918473160114252) (lf 1892547) (lf 1892547)) (node (lf 3277079) (lf 1153049057888632852) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 15972810800) (lf 11208302727)) (node (lf 1062952877763674252) (lf 684626313969074192) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296258696) (lf 9298077842039919706156) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930637) (lf 1130537660042870852) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43433863536651) (lf 878301992559493136) (lf 1153049061244076102) (lf 43433863536651)) (node (lf 64324987297813) (lf 98966247473176) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 1080959575597432878) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 129751499767816) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044238889312262) (lf 14228414548) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717040857240) (lf 918817892639277080) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056403) (lf 954863182332723254) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131228) (lf 90169483231246) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 107215269314624) (lf 319523) (lf 319523)) (node (lf 565315) (lf 116561655005256) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1135030259721961550) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 8781478923887937257494) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 101166076067876) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1135017065582231619) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412634141899923931268) (lf 16912449622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 16845488142) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432581) (lf 3342697) (lf 127555697705016) (lf 84122371432581)) (node (lf 131403384938639) (lf 7084324422609508073488) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 810743596210094126) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167084) (lf 1130537662458789992) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3288473613) (lf 1134986279256612880) (lf 134156391448686) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 8264916047727113371672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 7822320306140008218676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513849524) (lf 675616913140924428) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1677893641) (lf 1080971124496269356) (lf 1677893641) (lf 1677893641)) (node (lf 1126004373065187498) (lf 105564659515436) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1826911) (lf 954868679756595264) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 1153011674492731412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 11140464678) (lf 2483134469)) (node (lf 11611234443) (lf 131948912164931) (lf 11611234443) (lf 11611234443)) (node (lf 1035937878814244998) (lf 7527082324569524437036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161893) (lf 1130522264732368932) (lf 7584161893) (lf 7584161893))) (node (node (lf 11476787339) (lf 3449251) (lf 9076897063737167347768) (lf 11476787339)) (node (lf 11215908654132681342992) (lf 810727102998806544) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12322920488879339913230) (lf 7822284274044454305838) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 131957436268774) (lf 7969660047360073564168) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1220629) (lf 918841536568459288) (lf 9076897093423981297774) (lf 1220629)) (node (lf 105015777091735) (lf 7527082313574408159256) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 1008905279020646452) (lf 5973385289) (lf 5973385289)) (node (lf 7986913385) (lf 7969822179145682452492) (lf 7986913385) (lf 7986913385))) (node (node (lf 119307280490633) (lf 954862087988478004) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091061) (lf 123156980039726) (lf 16980091061) (lf 16980091061)) (node (lf 140752589652184) (lf 1008916274136858696) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326217) (lf 8560181044298291658772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3457359) (lf 9076897053841562697766) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 138551552344150) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 110514274869385) (lf 7822284272944942678060) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 138004682096688) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 3506559) (lf 9076843027138708570180) (lf 95117487743109)) (node (lf 16308953267) (lf 8265060158517142978576) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 8855355985369596788782) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 9076626821371245559816) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 810731505810817156) (lf 13087637548) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543159) (lf 7822284261949826400280) (lf 4362543159) (lf 4362543159)) (node (lf 778323) (lf 900819986804178998) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 8560262104693537964044) (lf 2056435) (lf 2056435))) (node (node (lf 14899724430) (lf 900825483422752832) (lf 14899724430) (lf 14899724430)) (node (lf 4362592313) (lf 123157516910646) (lf 4362592313) (lf 4362592313)) (node (lf 1925283) (lf 1008918473160179788) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 1153052356423565332) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 1062968266563715120) (lf 13355835527)) (node (lf 26941189349415) (lf 94567664025616) (lf 26941189349415) (lf 26941189349415)) (node (lf 5167996939) (lf 1135001672419491884) (lf 5167996939) (lf 5167996939)) (node (lf 110016382146554406048989228) (lf 1130533262130511942) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731956875) (lf 878307490117713936) (lf 1153056757825585222) (lf 9731956875)) (node (lf 93091568025198314593222676) (lf 112160387203096) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 9298239972726016966702) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679221) (lf 17180983304) (lf 7852679221) (lf 7852679221))) (node (node (lf 10268893319) (lf 15033720928) (lf 10268893319) (lf 10268893319)) (node (lf 499763) (lf 83568655712280) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 1008906378532274230) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 140747018207246) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368227) (lf 1080969474624847936) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 138551887888456) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1135023662652112980) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 118757322850326) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3309881) (lf 8707755005684329529380) (lf 1597575)) (node (lf 100617059360903) (lf 954875276826345539) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 6641611587432091074604) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 1130537656821645332) (lf 16040927463) (lf 16040927463))) (node (node (lf 684626317392527492) (lf 3342701) (lf 135252279214136) (lf 684626317392527492)) (node (lf 1071961176664260750) (lf 8855211853688846254096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464516) (lf 7084369475098456277038) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007367613317292) (lf 1130538762373087342) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 79724123619464) (lf 13087473688) (lf 17181868148) (lf 79724123619464)) (node (lf 31339772698647) (lf 7084333434206809341976) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 7822338320538517733428) (lf 48934106603593) (lf 48934106603593)) (node (lf 974935) (lf 7969732107153134878732) (lf 974935) (lf 974935))) (node (node (lf 48929945329673) (lf 900827139535339566) (lf 48929945329673) (lf 48929945329673)) (node (lf 532541) (lf 11543429164) (lf 532541) (lf 532541)) (node (lf 6376054863) (lf 1135012667535769664) (lf 6376054863) (lf 6376054863)) (node (lf 3293443) (lf 1071938082557001748) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 107763280150566) (lf 4630814725)) (node (lf 15771984011) (lf 138551552344142) (lf 15771984011) (lf 15771984011)) (node (lf 57729259987013) (lf 8264952087519248678956) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 1130538757407031332) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3375485) (lf 8560181070686570725444) (lf 1155085)) (node (lf 11216124835161333678096) (lf 7084369458605781860368) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7718215763) (lf 9298023799943902789678) (lf 7718215763) (lf 7718215763)) (node (lf 131957436235950) (lf 82472499068936) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 46732801155093) (lf 954846689523949592) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418983) (lf 8264952076524132401176) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973286937) (lf 9298239976024551850036) (lf 5973286937) (lf 5973286937)) (node (lf 7986815033) (lf 107761535320076) (lf 7986815033) (lf 7986815033))) (node (node (lf 972861642219094152) (lf 1135006073083625524) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592303) (lf 105565196386356) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 8855392028460266979400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 129752305074196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 13153894448) (lf 4764803079)) (node (lf 130303739125925) (lf 83572547584016) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 7822320301741961707564) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 16845832248) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 878285499884830736) (lf 130855172161606) (lf 774698310208405636)) (node (lf 31339638579237) (lf 1080943082922950672) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974708232082422267924) (lf 1008901980485697582) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140753663541484) (lf 8560172030501967134728) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 954862087049461892) (lf 12215148598) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543129) (lf 9298023787849274884120) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 8265060179407863906358) (lf 1827037) (lf 1827037)) (node (lf 1711436585663037500) (lf 1153049057351761932) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 794649) (lf 105564055650368) (lf 794649) (lf 794649)) (node (lf 141300197744825) (lf 12885540928) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 9298167931624653324364) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 90170020102166) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 1108013059601662000) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 105562780467216) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 9298113870836938735660) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 16846094424) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745239183) (lf 79170072240144) (lf 134154915053656) (lf 11745239183)) (node (lf 134702322573477) (lf 123155503644696) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 7822239241346715402292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566517) (lf 9076842994153359736840) (lf 8389566517) (lf 8389566517))) (node (node (lf 12282159239) (lf 16107724912) (lf 12282159239) (lf 12282159239)) (node (lf 417835) (lf 954846689658306584) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 9298167919530025418806) (lf 6241820749) (lf 6241820749)) (node (lf 210014103650366) (lf 130851414065166) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10773348923200854310916) (lf 1135014321366990912) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 131955086458956) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1080987063388209238) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 135249997512726) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155659) (lf 3260721) (lf 91270471270436) (lf 155659)) (node (lf 810742502000967812) (lf 954873077803057219) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943859833552900) (lf 16107044942) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 140754333794312) (lf 1892455) (lf 1892455))) (node (node (lf 9740205138888510980100) (lf 3228003) (lf 140753863868464) (lf 9740205138888510980100)) (node (lf 91277957943850287122169870) (lf 9664380944) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132458639373) (lf 9298167914032467279916) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091597) (lf 16846340214) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1140973581) (lf 79170609111056) (lf 134155988795496) (lf 1140973581)) (node (lf 134702591025301) (lf 6715389545532692463640) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 7379562419573154644020) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 9076897037348888281096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301653) (lf 900827139401121836) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 1080947480969527320) (lf 2056381) (lf 2056381)) (node (lf 1024093) (lf 9298059838636526469184) (lf 1024093) (lf 1024093)) (node (lf 141303419248833) (lf 1153052356020912142) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1597587) (lf 3350935) (lf 130852890460196) (lf 1597587)) (node (lf 1035927981061849222) (lf 1080976073842098252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98530627489893313900199942) (lf 7822203208151649861676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 1130534358420930582) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803498022609028) (lf 3457393) (lf 9076770962947600744504) (lf 900803498022609028)) (node (lf 35737416622097) (lf 783705505234534416) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062970472097415308) (lf 819750795464851502) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449960527) (lf 9002641686692668473352) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 810737553325326360) (lf 9076870059731589120088) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 783709903817916440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 1008905279020580916) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986667575) (lf 891789696731316236) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122774184073) (lf 1080959579020197934) (lf 84122774184073) (lf 84122774184073)) (node (lf 499757) (lf 100067235512366) (lf 499757) (lf 499757)) (node (lf 1585320401457348696) (lf 1008911876090413120) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3482023) (lf 8781478922788425629716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 130853024677926) (lf 10000375941)) (node (lf 59926403964965) (lf 1080980471888609364) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745221) (lf 819749695416352812) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033582792) (lf 1130533259983028262) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 3020005381) (lf 3506557) (lf 130855037943876) (lf 3020005381)) (node (lf 7717953587) (lf 7527136352371890192400) (lf 7717953587) (lf 7717953587)) (node (lf 16309182611) (lf 8265042160611307880494) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913457) (lf 9127198728) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516071190675) (lf 1008889885857439768) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 819738700836945944) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866671304) (lf 864791189785149494) (lf 123159866671304) (lf 123159866671304)) (node (lf 7047159865) (lf 9076689873965052117004) (lf 7047159865) (lf 7047159865))) (node (node (lf 761877) (lf 900819985864613942) (lf 761877) (lf 761877)) (node (lf 12953575607) (lf 123157382692916) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 9298239987019668127816) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 9002983966861419020308) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4765048839) (lf 3473751) (lf 14496235568) (lf 4765048839)) (node (lf 846771849111306380) (lf 7526956208386795044880) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 972888033719779464) (lf 7822338316140471222316) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792478797) (lf 1130538758749208632) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891648401540) (lf 783715955024183312) (lf 8781623065464292442182) (lf 918828891648401540)) (node (lf 31339638464533) (lf 9298239956233342550032) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007239381) (lf 8855392014166615818286) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577896691) (lf 9076689871766028861448) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256632912558071889926) (lf 13691543628) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115288703129) (lf 9298059816646293913624) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 1008906378532208694) (lf 1827019) (lf 1827019)) (node (lf 141304224719069) (lf 9076897039547911536652) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6510092305) (lf 954870336271843392) (lf 6510092305) (lf 6510092305)) (node (lf 140750441922748) (lf 138551351017536) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 131948912230478) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 1107967979624464406) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 972867685371478052) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1008916280780783688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 138552693194836) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1130533258238197772) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432583) (lf 3211625) (lf 108863999754296) (lf 84122371432583)) (node (lf 131403384971431) (lf 6420241635954756255760) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153036) (lf 7379508373079091216430) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127590573) (lf 1130538760896692312) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3288473615) (lf 1080943082922860560) (lf 134156257230956) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 774702704026288152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 8265006135112823734324) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664330421) (lf 81373255860236) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5972893719) (lf 94563771899948) (lf 5972893719) (lf 5972893719)) (node (lf 1466539) (lf 95669054717996) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 8265060184905422045248) (lf 14832804045) (lf 14832804045)) (node (lf 1157563658807279808) (lf 82473304375316) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 8707836070477622345764) (lf 1409359877)) (node (lf 3020251147) (lf 10939449422) (lf 3020251147) (lf 3020251147)) (node (lf 126457260597442) (lf 9297942734051098345516) (lf 126457260597442) (lf 126457260597442)) (node (lf 15503777959) (lf 1130511269615927332) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3375481) (lf 9003083065844430651448) (lf 9597722763)) (node (lf 62126769446957) (lf 6715425569931664982032) (lf 62126769446957) (lf 62126769446957)) (node (lf 12322848423038629232654) (lf 7379562416274619760686) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 110620845065368920025317422) (lf 666607514862911496) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161207443) (lf 878307490654584856) (lf 9076897090125446414440) (lf 14161207443)) (node (lf 101717107957927) (lf 6715425574329711493144) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 8265096207105371308084) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805928259766) (lf 1071933684510490636) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119307280507017) (lf 1135014320159031342) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559213) (lf 11677581358) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 9298167925027583557696) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178761) (lf 9076680871163843870740) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 8781623047872106397734) (lf 13221666949)) (node (lf 59926672416781) (lf 131948912230467) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101460469257547055112) (lf 7379562415175108132908) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315742795) (lf 2056240) (lf 7315742795) (lf 7315742795))) (node (node (lf 95117487743115) (lf 3408255) (lf 8560262135479863541828) (lf 95117487743115)) (node (lf 12148170899) (lf 8855301925681393827856) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 7822338317239982850094) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657386792662138928) (lf 7969822176946659196936) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117108257235077) (lf 1134990677303123992) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558581) (lf 7379562404179991855128) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 7527172402059630149686) (lf 778333) (lf 778333)) (node (lf 1693418338057388088) (lf 134149814779916) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 12751913102) (lf 107214598225974) (lf 12751913102) (lf 12751913102)) (node (lf 1564855) (lf 109963377180726) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 1135019264605536332) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 1153051256911921172) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 16375513136) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 8264825971336519286800) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874296242312) (lf 954857684640317484) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930605) (lf 1130538759554515012) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961448974183116652550) (lf 864770297587589136) (lf 1153051260267364422) (lf 9961448974183116652550)) (node (lf 93089501971846011145191444) (lf 100065759117336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771093) (lf 1135002771931185198) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 130851011411976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777044238822162438) (lf 14228676692) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105565532897432) (lf 8855355973274968883224) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056395) (lf 8265096208204882935862) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 91268994875406) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 352291) (lf 1008911876090232867) (lf 352291) (lf 352291)) (node (lf 581699) (lf 13422477384) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1135039055815114830) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 9076626829067826954262) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 9002839860469435924516) (lf 1138823)) (node (lf 10847144907794593103878) (lf 1135017070347386952) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 131956428636256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 1130493676355878932) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499205) (lf 3195245) (lf 129754720993336) (lf 110510650499205)) (node (lf 855780147877691534) (lf 7527046280379342618640) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121509793800333) (lf 8264952088618760306734) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 1130538761970434152) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288473609) (lf 1135014318145765392) (lf 135255903092846) (lf 3288473609)) (node (lf 9002857885867424645268) (lf 8855211858086892765208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 8265042163909842763828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1103514964915290292) (lf 82472767504396) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3825410069) (lf 1135014320024813612) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 109962706092076) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 105558888267840) (lf 6510338135) (lf 6510338135)) (node (lf 3195139) (lf 91269397528596) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 140748628820006) (lf 4630618117)) (node (lf 15772000427) (lf 131954482479182) (lf 15772000427) (lf 15772000427)) (node (lf 126457193447558) (lf 810742496161595436) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584161865) (lf 1130533259848810532) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624270987) (lf 3539321) (lf 1153056756886061112) (lf 13624270987)) (node (lf 11216124835161333678124) (lf 7822230214356251344912) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 100949364644899552838074382) (lf 864786791738638382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080995317913796782) (lf 8707529810309797806088) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3556941843) (lf 83568118751256) (lf 1153056760509939822) (lf 3556941843)) (node (lf 101717107859607) (lf 810731501045317656) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 1080962874132316212) (lf 5973385241) (lf 5973385241)) (node (lf 7986913369) (lf 8560117989505461846028) (lf 7986913369) (lf 7986913369))) (node (node (lf 119309428007061) (lf 954870335466537012) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091053) (lf 131953073193006) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 1080973869248528456) (lf 843877) (lf 843877)) (node (lf 3358987) (lf 9002902902068126203924) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 12348489776) (lf 1006706695)) (node (lf 90673421238059478307651596) (lf 1135030264486920288) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107668906183) (lf 864785692227010604) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 138005084799024) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 3539327) (lf 118760544075846) (lf 112709673787525)) (node (lf 16308920467) (lf 8855355968876922372112) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 9298077843139431333934) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 7305793433487435923464) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 954846693886673028) (lf 11678277678) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825655833) (lf 864774697110732824) (lf 3825655833) (lf 3825655833)) (node (lf 778315) (lf 8265042165009354391606) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 8707836057283482812428) (lf 2056427) (lf 2056427))) (node (node (lf 122058542596238) (lf 900827140743299136) (lf 122058542596238) (lf 122058542596238)) (node (lf 4362575921) (lf 131953610063926) (lf 4362575921) (lf 4362575921)) (node (lf 1990851) (lf 1080976068271849548) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 9076897043945958047764) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 1071975465952673840) (lf 11208417415)) (node (lf 26941189316623) (lf 95667175669776) (lf 26941189316623) (lf 26941189316623)) (node (lf 7181295691) (lf 954857684774584364) (lf 7181295691) (lf 7181295691)) (node (lf 139104396091627) (lf 1130534361642156102) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96216999387275) (lf 900827137522073616) (lf 127557845188696) (lf 96216999387275)) (node (lf 101716973740197) (lf 10201186328) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 7084369478396991160372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329415253) (lf 8560262102494514708488) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282175639) (lf 15033172035) (lf 12282175639) (lf 12282175639)) (node (lf 499755) (lf 1008889885857792024) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 1080963973643943990) (lf 6510321741) (lf 6510321741)) (node (lf 210014640652382) (lf 101164599672846) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1400995) (lf 1080969471201927232) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 116561923440716) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 8855446078252865290324) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 127553416003606) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 8781541981979301953572) (lf 1204363)) (node (lf 127005875364007) (lf 954875284275494988) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630151028807) (lf 6715398563727063498796) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577798375) (lf 140754333892628) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 17181376568) (lf 7379382255801213173892)) (node (lf 1071961176664227982) (lf 9297933711458680799248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990904631520952460) (lf 7379517380278345973806) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999))) (node (node (lf 9731948684) (lf 774708756306296856) (lf 17181884534) (lf 9731948684)) (node (lf 65424767508519) (lf 7379481339386699038744) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401685) (lf 8265060178308352278580) (lf 5973401685) (lf 5973401685)) (node (lf 974903) (lf 9002749775282748817420) (lf 974903) (lf 974903))) (node (node (lf 3825410057) (lf 95662746656814) (lf 3825410057) (lf 3825410057)) (node (lf 8389140541) (lf 123156845821996) (lf 8389140541) (lf 8389140541)) (node (lf 778327) (lf 954868679890862144) (lf 778327) (lf 778327)) (node (lf 3326211) (lf 7305739396888977145876) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 108862791794726) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 116554004594755) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 8855247897879028072492) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 140754334023716) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5167489035) (lf 3391869) (lf 9076689904751377694788) (lf 5167489035)) (node (lf 11216124835161333661712) (lf 7527091316375616405520) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704933395) (lf 7527172397661583638574) (lf 5704933395) (lf 5704933395)) (node (lf 131407344877742) (lf 7969669054559328321544) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3556941829) (lf 954870333587488792) (lf 3556941829) (lf 3556941829)) (node (lf 135801968320663) (lf 9297969744653746339864) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493385) (lf 7379562420672666271798) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986683961) (lf 9076680866765797359628) (lf 7986683961) (lf 7986683961))) (node (node (lf 972878684850667668) (lf 1135014320561684532) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532543) (lf 109963242962996) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 9298113886230101524552) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 130851816718356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 13288128560) (lf 2617368583)) (node (lf 130303739125901) (lf 6420151563962208682000) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 8265042159511796252716) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 1130522266074546232) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918813498284261508) (lf 10939924496) (lf 134153707094086) (lf 918813498284261508)) (node (lf 31339638579221) (lf 1134986279256702992) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400518164) (lf 1080959575597367342) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753663541480) (lf 9076680864566774104072) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 954862087250813060) (lf 12886237248) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11511056563710617616408) (lf 7527172385566955733016) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1810643) (lf 8855355989767643299894) (lf 1810643) (lf 1810643)) (node (lf 1711436585662906428) (lf 9003074034455920082956) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 532497) (lf 105558351306816) (lf 532497) (lf 532497)) (node (lf 141300197728441) (lf 116561118134336) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 116554004594766) (lf 7315726437) (lf 7315726437)) (node (lf 3277089) (lf 91269531746326) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3490145) (lf 140753326932016) (lf 1122313)) (node (lf 61026049810471) (lf 109960827043856) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772246155) (lf 1008900880974135340) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 16846225512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222795) (lf 954852740864573456) (lf 135254426697816) (lf 11745222795)) (node (lf 103916265447589) (lf 131951596797976) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 819754093999734836) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852433461) (lf 1153049057083326472) (lf 7852433461) (lf 7852433461))) (node (node (lf 819738705199775878) (lf 16912769148) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1414164371881738282) (lf 8265096191712208519192) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8389369941) (lf 900825483825446976) (lf 8389369941) (lf 8389369941)) (node (lf 1720439936224313406) (lf 135249460641806) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10773348927598900822020) (lf 918844280247222339) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 138552156323916) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1135030259721961558) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 17181098006) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p37322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ce61e783d104513cde1e683409e6b3d5479a8f391e6d4a3642588c110a53d6e0d181991f413d6641388949eab3d6c7ac87431ea93d6e3a387451eb53ce63a08f38a4eb49d488390f70e8a425281fc60d0c1e40fa93ad27521fa1d0c84952758e8e1d0484d4f0ba4ea3c2c08a8f72a51702bc0815289815e0382943c7530f194a1637387168e5b1cb42e58730a50741ac83686c320d14a063488788a2eb45d42b8527f820608d4057826e8b6b0fd42c4858b083116ce2da855d0b65209646b837f105e209293ec32724f7234440cc8b5103149e62df86b68ee707843b952778b4616b293ac10f020e3ca2939c0af01bd49c626186eea46748cc834526f83ee08d4014526da482022a922c05d248949ae18f8218a4d30f241f052678036176a932c61b24c70fbc2145129a2521d0c3a090a6a25342d43a39128a4c30fbc033842a9157227c4555205835e4812850c7390e6e428292fc30f062a06dc0ab525d83ea18a42ed525b83da062c191808324b3086492bc6bd0f5d495609784c8a4a718a4036822495c72b8c55d86fb156d2b8e37e86ff15c549462709230a49f021c3f1c7e3249b22ec3d84805915a2012925c639042e492635e888ca48f22e4400523fa42648fc043524587de10a4921c087248320ec91fc8b90f5d232e46588cd10b148f674287351d0d48ee1198296a47339941738e1ca46f135c91ac8c310bb22d442e5233a0de1cd4838523187ea117c917c045082d48b62ed87550dd615c2909c3ef03da1fac41d82190e4210aa8a7c5fb0da61d94349914f0932484c34a522b8c3a1902914c3bd07b522ce461874d0f4b1e9445952278af21d6a912c3ed0805488e45c883aa4430c7c5e741fd83d607f290fc1df03b22d6a90ec06b013d486e52e835d14f9486608881171e513e360ca818b033e3e3290bc2970d71485630e863ea29f485c36985fb0eca1a5434987650da61e242d585a90f160ebc2fd9219093e15bc35d919d229e461c1199214a4330ebc2fd80d90926097c37487110e26138c2b8838d24320f82374c7550dd1486617d9185072a1d54388853f014a191c73f8e4f1cd6381408b844b14fd485e36985fb0eca1a54349878b0f120ebc2c592130b5a097c2b486bb233a453c8c392158e260bec1ca52138f160ebc35d919d229e461c1198713060a099a374c6e90ae148463878770a41f04a40ab520d83a60f4435d40e788e615dc24640e381c6003c073515f879e457a905c58f0812127a904c71d0eed481e1d486730ec114be2ba852f0b4d45262c1866d22911dce0ec81df16b10fae2c9877282bf1a8488c415982b200440af43e983e6010c30183050419029e1f5838107d10296053800d0149481603580a4a407013c209479980161e643cb52018cb212028e2c079238947fe8a28878a3fb17dc20846438bf2190a8fdc1f5066e089a8fcc5e503f947de3118226a3eb17d432051f38c561b9c19d872e85ab0b541ca51f18b1e128a8f7c2cd068547b64198404a3d704a40bf44958bfa125420c51e991761f1a8f3d1e1111d479630280510829478e43b8836a3c322ec3f151df8dce1cba3f4c62123b51e863d087e8a3bb0fdc21851db87ee10ca8ecc6270c5e0a628e8c3f723a1475e1c2829ca2ab0a341ca4855a2aa21528eac6530d69474e42888bca3a318bc21951cf8c5a089a8e6c1f50451472e0a4814f00514726119829ca38f163c27b51c58c56470e1fb8436a3830fdc3178436a37f0ec41f34851919a214241ac8350f93227c3e44899915a22628dec6e70e21204e2c5849e8f571eac40951bb8ea61dca8dcc8bb106546de317822690c3233443047a78f4e21523fbc8c10fed46d68a3887aa367218446688bc90d3220443451b18f4a21928d7c83710ee1f9a8d6c3af230146ae40888b50fa546a641988bb111d469e37e83a50ebd469632986949147228c36651a384660a628d0c61f0c7d467e2fa87130b9618fa324c5bf0e55191e32385bf0c9146762e585d10d69466e2df85c10d6945462d09150a3331ea446351978c4a1caa8cac6a123121b3e36788a39196233445151938c3a191a8c8c153081e13fa453c7a7114d45a61d39168a31f0f0c8b2c35322c946362cf877b2317451445e51898b421a843bb5187875e0f828bdc3a322f546161b3913ea30707dc0fc8394a30308cc136517f88fa15c28bec753076e1a443ba47ad8f5a2054193517b8b0e1bf43af5179877645923e8c8c10fa1154e2a983daa2ef04040ea5175825e074a407c8c1101d45ce1fc83fb0ae145c628f84bb09b545be25d8510a2db01e4219516b8cde095a8b4c5870cde1d8245fc2cd0f4708cc1d983948aa7451c415454f875219bc36688a3114a1eb43d18851117e1d842a78552a2cf0ecc136516585860c9a8b1c5870ebd45860a881c2a2bf05dc0e9515d8c02105a8adc7e10d7b22e43f546bb8d76172435e515991ae0f6c416c7ab1059455e351871f0ef1220e35085a10e3e1dda3cac795110616f28aac8a911a5454e3be828711a61ffe45487fea2a31a843be514f87921e2a8a6c28711461ff646687fca29704a401451498d9a1d844529147918222fa8a2c8cd1195450e1c18342a283232c46987ad0f4e22f442a87610aa7154c259513f875a0f8289ec3b304d144ee2de888d1172220a3ebc8cb119a20a23d4c7a90fad44e615486a50d9d) (ReplayFast.packedGroup 6 0x194c81346198c4217cc999408d8c3249aa045c73f20550006045800101194cf6229863ea6770ce4113533987da00cc20253378a0a3f7499ac1a923d51ee636891d48d53408c35482288d730fd43dc46a9a036017499a90070c364cdc14883190d524c7439692ee8d53186c0f6805d266e085c13983ef010e49143d887af117622e444292132056187c98f85d10dc616f435490270da21ae299bc05d07de1fd43f58827117221143d7842b0116021c296931d20414cd62f9862326674cb43205331a5d21a4a997c6e70eca1c42996c6d720594cae397833f1fb908a6811876704514a1613c900c903b0fb4019840525ca134440e9029060e3e4a926c453086549069268832903b00cc20292e5099640a42fa92848ecf18848e144f189e21d9c388472383da186419182188deb18841fb8457086508a6812902320360fbc02e9241263a021c3da87b3104e21dc42287f304520c6414890070dea405419c833720564b447ee46f5a046017498e80870f6621dc3f9822906320a4480386230dea184c813902d0daa466c32046f580ba408c98e80870f6a209c42283ef0e463f7496881910f6621dc3f9822906320a448038809103a1ec445d8833110a40ac811862303ea0c641f7822504e64034936902907b20d7c15e82b50cca1bd298dd02924db1b9c39448d987b20d7a37ac6ff05d61bd42028f930b7a406499488d90bee1ee6027926c8e47017498e80870f6621dc3f9822906320a4480387b5104e21141f793212056185c38e842a8ca316f436a931a852307b430d82188453017498e80870f6a209c42283ef00fe08a47ee92d1262508a63d9887710121ec445d88330f5e22e4114901503620a4439190070c9f188c8fd42918f6621dc3f987b5104e21143d888bb0f2e22141f7861f2642401c397817f03da186c93286e3003e04942de842b042e4034005864d0c9e19442ce827304ee3db4259810310a6048c46080bd0f7202b2114c3ef0e5a40ac30b92130e72401c81485f5201a0f6431181f5201a08a413982bd056a1b04338863f0522100c80c5329899613b42029018a6430cfc396531d805600cc017931c8e4740ac30d81ed07de1ec43da87b31176209c43b8885108a1fcc2158219042e1c8c13985bd0c961934813861d0d7d4c767c9901909da0fd42fb926d88ba105a92cc1ed03220c7492c808aa483406c02e902520424c8480a926d200e07d431191fb044e3f7419c81932056022c9209318a4db408480d805d07de186c977926d201a4c8480a833b0c3e186c0f6805d0342022c3d9931d10ee1fcc10b8279264f409c992c6d520594c8e13b8216a64301741f781a50e7e1d14045902d205640a43da87b30c3e17d4373882710ee21143f9931f200e1cbc19f8fdd0a0a10ac30990270daa190298fc1ed0c36086418c872ea4db3f74282819324da10aa98ec61b03da0fbc3d887b3117621dc44287f3042e09cc98e52efa036408402e902b263220ec45c87af25dd4c7639785d10dc61ae42de931b8c9a409a97bc27309564bdc813531987de185c281842aa62f07b47ee87eb25764b6498ac31926271cb48154f55879e3d52988c00d003a18042758416a61f46e441e530d904e2112985c4ef26130c1c0ad530790ee1fca982c181037206cc8108f930a0a049c96a53038ace1272980c1ed087a0fb431c86c10d86409c97f87ed0fea22ec41388851066211420192d10cc640ac2de86250dc61ca297fc1ed04324b6410b8319205609cc97ec625232e174435b52fb8066100a97cc1ed0c36110c1f78f6d0342042c04587b50f66209c43b88450fe6498c21582170956140c139902720564bde31287330ba21afa97ad22311194bce03b900700f2406c30d80711eda000c00092c0a5e30cec81552ef8342022a976c11720194bae13c8216a5d3174438852e587da17b42678404852340347608273087238cc229845d203640841f7805d034a4b94813861307b2045c04587b50f66209c43b8845101210ac93182bd056a140c25586c5048240ac7b69025205a1cbc148828d0ba21bb434a876b07294b9e1758144a5cb3b0481081a500ba403414a8f6d021a022c3da8827108a3b0402e83ef20424b9c215861725c94b9e810850325cb40ac39586e70e8a40a2917c3f708aa48ba971c07b23a14b8602b8f6ca5bf0fb4032843d0a164b7696892b302d54b6e30084eb246145761fa915ca5b30c8c96152d78e8e1d0480a830720514b561f7842b02d24ace9598840a5a7064c2828b60a5a3185c285842aa59f21dc3d952cd835e4b2e03580a2a59318ac1a4c06f08690d1e1a3838906914a2601f811925114b1e2fa8644a58b1c44168869ca58707b495d52c183da09dc10b80ef0fde4afe45687c2a57b07b410b925701114aee307806304314ae61fb842ea56f07b40938187063a086495ac16b0fe24ace44f87cca563118c052431780ea10ca189c31707060c4a8dbc07b236d4abe9578d11075230c2957c39f07320e6c62052ad83e6012410347198252055238ac5890a7e16b234ec7190b861c5234cc69d0b821a62955c58d25531e042d852a7918a1fe645487f8a54b1bf437f8da4a5471e2c2d952a18c0a083a94fc6a10562153a94ec6530d6d4a6e05780dca5331b9c38952978dce180438952958d7e1b6a949c3812523168c0ea528f8b1a1e2a7aac31506d5)) (q (ReplayFast.packedGroup 6 0x5dc8ef52dd8142116e01f8f1b022a4032004c2291d82408c004843387ee188422d8432a3ef069c0514b33a00e13fe0fa91f689f713ec2af84fe8f2f019c9ad465181ee00a215dcf93202a40a418982eb1665002680d82291d82408c15d800903024b747ee864f200e19442318461204240643cb809d008206647c947978c36019c0c083ef012e06647c981290f2e10ac41e88bb10664c3478d803725ca40a41838718a61b019c08c900d1eda09dc986817e8ca3060432852f186761c7481552dda5ba118c0c79020a5bb06040518041110b060c7c94009a04608a476082bb203600242318461204240644428401035a02740088a6d0f2f140c978817e880340841148ec120360fbc7ee80650a0a4b740f6861b085620f445d88330f2e4e0c04e802b008200fc7c98f1b024e134400580bf08014e0e0329304a5bb406c8108fdd0a0a019481182291d820fbc803938303ea188c11381b306320ce47c9902b024e4b72442d02304523b0480d82bb0012118480c84632042026c4429387201a193c803861b00ce3c6c01b83ef27160db499e8307266e40a4215930f25c94e2e033833b261a40ac13c9319204e20f445d883325ca40a481693898bea1b549155387a04608a4760901b0576002404d84632707406c8108fdd0a0a2bea442d01b0576002404d84612032118c8108119201a3db40308885200e186c13b93811fba4e0c986836d05b64e1c8f58f92a70f01841f7803b09a24b948149387085620f441f88bb115a1f1c3e18145000e03ba9c3c5032056187c8ef530d8c3607b418c833b043640ac3fa930d26314e0e30d81ed1eda018441b883110ee22e43f9883b04364c6498a538180c20fbc282842b25aa20fc00388ad0f8603ba442c1f50c4647ec1138333039d00260048fdd035a19460518041007e4cf2004c009200e186c03386511e3622140518041267b4d347c9488583664cf2420c3f5082d194601f93050145002632383ef03ea188c8fd82270c8a4b1c7ee8319067217742f9902900ca40ac81286e50c2e142c968883d108222ec44f88850f9a05ac004865120590aee80a82bb27024e0a9c2c6d120494e0e0c080a30082065c7c9538188c6068c810537fa60e10aa9bec2910c970c640bf42bba02a0aec2ee864b08c611848109019101717a44059024a6db03c49b1d2bf107d202e39f902d20561b5c9bb464ba02a1914311861f200e40ac18f936d10110aee80a901b07de202c15d8fdd26da118c23090212032403478d93630c954dee2fa93778c3e1902325c91d12321d1439f902d205240ac2fa86e70c3e4ddc32085db106e1b0436b864b10ee409444d824f091219d29bac1f50c464dd4113536da6da29fc04a8af2a6f31ce48145377806e100c202848909964cbc8125363834e4cf60e28f928577405480d83ef02c2019415d90070c360c7440484632042141479bd33d0855022e30f808a9013405480683d9179e4da45ec44f19e6e0f341c782968577406c032880b1e3640541f781f50c464d9c113822520320c6415d8463204214149b18f9308c640849b390190c463c6c3a2873f205240ac81685f50dce13c432086d7201a4094253824f09122e64119826a85774d9c80c80370c4607d4112827307de191c32286c10be640942448403106e21dc404900d049e0f6415d480b9016406a9bac33f011505b6282806507de1d14814902d0bea190436a90270c2610ac420889f0f9a05b29b8c7392055202e01f90151016401c0f680670c364dc47ee936d08c6408439f8745205640b4814861f0bea190436086d5201a409c1ec827926e7085c15e9247a48e1faa9b6d2cd26da408481587450c3e4b1c8145197a32e409a9b8d0070c36019c80a83ef269e0c7481582910c3e1fd4413884508561414810846326df19142e18728a6d30f1c1a0838307c1202e01f81f50c46089c4058fdd067e40ac9b6846326d14db696693698e7e4082405c62303ea089c11283cd04e601949b48463204214143a290290bea190480683d907de1b0415e880b104e2114215936b8c264c9a9b4c16114fe04640e753678c464d962309344a6c700ec2688127080a05ac41888b90f9508a69768228a6c30c7410c532d87ea012c996523f89da13bc91f9018a6bf0c1c1b8535d86020be41ca535ba6324c1c046c1ed01194d663268674a6af0c1c0ac53558c824d4e32385f708cd4d461988394a69f0fbc19192d1267b0a44983d30710854cce0858f6ca65b126420a4497892e12442b8532b8bee4cf298fc61b07de0c6419d82911fba1fd42828827108a10aa2dcc4d5205108a681185b9045149369969024a47f17b4814461980ba4c622dcc5b90c3216dc80d805d247e4932977d1d5204d49362dc85dd266516e681285e920320fd42dc8621249916e62db901b00ba16e491fc6230c3e401c81592ef263a48fa2dcc05d204a17a480c85e7205217749a79021263e1ed44138845263240ac37385b8a63f068400045b98b7216dc3da87b3104e21dc42287f308564c7c282932b200d4d3e1fa845d09d61ae420b8f9300964d360e28f1aa67f064c30b933ea69722ec44285bca69307d411353478c42114c9a2c5f70c894d0e27983070e2d4cfe02e83ef0a0a10ac41d88411172227c3d787cd267d4d060ca8f92a67f0214002816a8d53007c0724229a04608a430c86a8a4d7) (q (ReplayFast.packedGroup 6 0x8a43f588b91002000c21c90230c3e18fc20b8f6d04ee043c2dcc6c107b20af220bc0030872408c30f863f00fa401c0339015201a3f7411487eb1172206c400831d00123b042db816d1f26061c20b901925b640a417588d8882f3f7480a807d00123b0400184392046401c806806704521fac45c88010c3e18fc2db816d082d16de360810502323c6c1ec82bd057e09e41279385204d105e811861f00fa401c03390151fba08a43f688bb0f8e3e4c0c3803b024e105c96e92bc882f3f740939015030e132c0a282eb263500268039015201a019c0018439204610fc80c864707ea17dc36086450c3a187c813902b04f202343f588b91002002420b83d900960af40898f1a88b7000c811844308763b049b3901880fb408c3119015000610e403e90230c46000c21c936e842b13b435c4191919a207c1bf40098012405203ed02b258e4de2004c4eb26f1001609392e68007408c0048003032201d47b6806f1d8201e47ee807b200e015400e900d042a40840c9810d000a000419187b10f6640ac45d887710661fcc17c85b70c2a20748139019264a01f210ac4570c4210ba0c8c07900de01ec760805500ea3db480390151fba064418e8005201901f6310932a800b07b408682770002495c10a40038012408c80d800500fa01b480380691eda403413b861b00d63f7402a810f000640840c79380800740347b6810f1fba09dc30d930503da118c22d81831f26000c10d8319064640ac30f86450b861caa001c3ef0fda1fbc45d88ad10661f0c077800325ee152a22dc45b163d1006093818909a200ec0a24169a47e48c480c407da04600247608169200e406c30d807d08024032278c3b3062910060388f6d00aa043417c87eb11721ebc979808685f307b4991407d9d823f740c5807c8217045c000407d9d824bb40b4807d021603e452e410b8302406c760800500aa0be403881b102f206a47b690211f26042c01780850f6a209c422931926250be680d8169200e3b0400280551fba0be49768ec12036186c1f790210a0a10ac41d88b90f5e060400042f983024c7404481b71f264c747ee83ef0f621ed43d988bb104e21dc41988450fe64b44815861f05220c648ef872f2052170c322845d25ca4062111c5f70bea16e480c41699d82001402a801b00ee01cc20080771fba1e5c81080731eda0014311901b00aa006c0858505032638cc278816900063e4c404836d06de088c17c8301079209cc1ca828f204e12ac9b6926490130c6419c933f20551e5e03b8fdd0316001498e80731eda01dc7ee86232036015400d810b09e30fbc71980850f6a209c42292d124ca40ac813833906da0dbc11183ad07920a3c1ca82d10e5d10067b68fdd0c463b0480d840126aa042c7ee8ec11eda100481081810c4613c418c822304e64dac9c044f19fba4cfc81583390446116e1e881ce82d300bc0938169010910060c0931d036e3e4c0858127010a05a428581a5a0560ce43964005a036001403690070c3640540358fdd07de015420081a500da01a40358fdd202a118c0c69007202a3f7418e8f6d1686403413b84f1163d0696036806b01260692200d0210a0a116a0d2d007202a3f7418e8808800b405480d80551d8210043cb9021034a0014803880b1fba01c47b6810b00e2406c8108ec100aa00043d988770fe60a4418c92f89017141440540059d8201cc7b6810b20363b042008797204201dc7ee8505202a069402a8f37000a4b543098b329e6f406c76084010f2e40840398f6d202a069402a80850f6a209c42292651667409c311932526a91e5e80a80550f2e01dc03890071eda4c740cf861b16651e5e98e901500aa3f7479b8797200d3cde0c88f368f2f40547ee8191263a0fbc02a800d003201cc7b6810b010a1ec43cb88bb10664bdc0ab530d8be6194c3688696a5ef48fc99452bda05249ae17584d50289499630984ab24c51e5e7c9812700e63db4311901507de015400d801d0f621ed445d882710661f1c42292d120561e5c22e9019261a132c202814505d616dc2ee85e92052498c81286e7095649ac2ed41698f5e22e43e581688f2f188c96382ba8803406c02a840100ee01c40bc9007202a3b047b692bd20421e5c815861b03da060408580010f6a1ecc4138877108a1fcc93292f7042d4af630d8181263a2cce95e827720191006760901b1fba1004599480b87de202a599d01b202a3f7402a8ec11666401c039935ba01a04841ec8a7d26670f2c0e7530d9f264b7481492e58bda135420252dd8bea1b9c38b87110e5e0b341da830c880307040c0901500aa4c7420090071e6f022492b82289667186c92c480b8c36116e9bf8228880301cc9994229863a0a42004d02304523b04219800882db06d4020809e8013002408282291d82116c81182291d8200240b68105030206b40dc880b01421184200480b84523b04811800902da06b40dc8181020a0114200c401203105b6082816d08b7116c04e416da0364b74231846102da069c80a902120323e4c9ba90070c36019c268803b1016140c599861f2055202e1f7842b107a22ec419880b08092cce80a902126ea4b94803416da02a406c96e8fdd1666118c810850500ca06041f7816d200e186c79b416da02a3f7480d90210c4605b4599c319063a2cca405c5dd10154b7608292dca5cb1e5c81587452052) (ReplayFast.packedGroup 6 0x3b040c586f5202a406c760805d000611141f7841725a20692046cec100ba000c2228181082e1efc3da87b30f5e209c43b88b9112a1fcc3e3900705220c64046901503624c5a046c08d26251f1e001860d07de10ac37a901503623f74285902b0f8b18b419c87c38f2e477c31c85e120511f0639e902a8f7f0604001844502151e5e00186c10d921b1c97790248deb000c3a1873d205240ac37386b98c5a1ca2357c04f241d19463578337036201dc32846af87ea10b402e8003088a183419b81b100ee38cc0bf801f00220494094812d025e3e4c01780890f621ed445d88270f8e225435785490b46071478d902d0b5615c424884810b821062357c0031c66132c2758409028a40a40e282db0bc23c6c1b5863901ca0f2c36483af204a097c1ca442d866e01dc21681b10ca305fc0949340885b017400184450c1a0fbc19b81b100ee38cc20b8b43126610ac390842d0a9a152c0bf902b0b12004409785a30c5a1cbc8ef857109fa170c99e8491082916e6019889310ee1ecc08b80868b6f000c22890190bc610e430586390e6a1b0436486c7205a40a4812902708b717ec32987650d2510be3da8f590c7110b60db81890a95105e001844510760d7e45c87af02150d2636486388313000c22283ef099613b491f901900661014920808882d7049c0c4816a801306cc0044229a4ae020a0c3c43923b5061603c86f4821313942b8408b87ee45b202ac621000b0fdc1a440038006408c002862107ee10e42174005800a015480d83ef2046022c760806b00da01a47ee90071eda07b430d81090c3a187c813902b050212ac2858323030d0426806808b1d820614811800320364d9480c843b204206e49588105087219142f990250c8e00140348f6d00da401c02a932704ee186c25581091142209c3e280f2830b406c002808b1d8201b4803861b00d23db40358fdd00aa0fbc811901504521fd44138845030a187430f9027205612ac285842c830b001402a901b01163b040358fdd00da401c80a900d04521fd441388a100d23db413b861b000610e481186470c8a17cc8129327021312ac32686c50d5d022e00280552036000c8118443087e408480c931d000e3e4c08486070c46187430f9007204e40ac0f6900d04f2022c10b8fdd0fd601c445c8f6d0f5e04340c241098212406a15ec8bb112d061e10d93070859001680d80030872408c00281872042110c21d845b1d824064803804526ca07b4033861b0146187430f8181035a06cc813902b1fba3e4c2818127064605ac3e6889f0fe24a1410d421591721f020c3c3ef000610e4811900d030e06e4323807d01461b047c98045007e406478d82150c0e188c30e861f200e409c81581ed04f2019c38f821b0fda22ec44b924d0447093c2f4848926b1085600184392046191c36086450bba17cc812824f0912088c41b8877113619d43269326830f403400190231d82017421f931d2032001c7c981870c0e188c30e9007204e07b413c82170fd622e43d78117030b0654041408b80ba0614093808a830f3b04084d023000610e421f810882df491c15c408b8646142c95a8290800b406c00290152042408c04580030872408c810843b02134d1480c40f183da4dca002c005203501f60da80098082028a003c5f70429001603e90070c36019c0f6901507de000c21c9023201a00247608005035e001c2e285c70be640940b78f6d04ee042410b87ed0fd61fbc45d88b9115a20cc40087c30b72061c1118f930252010401480a901e212ac8cd9026844717dc80c85dd044600ec203418787b20ad433882bc82df408c00385f3204a17dc80c85c70b8a01f40048ec1000a06bc803900d000610e40c38129008205b40b78029020a04643f680a91e3622ec01b824f09121efc0664187a046001c2fa90290b7e170c002807d00123b048039015201a000c21c93711f2606bc033854d0e5e169418c82910fd622e43ed818707b2065c08281e8800f01f40048ec1000a06bc8039015201a186c03381ed000610e481180071eda09dc10b87eb0fde22e445688010f8604242dc863f0c3a409c25580f282130414084809f007e3c6a003c07d00123b0400281af200e405480680030872408c0038129008205b40b787eb117220042db863f0b9a173c18ec0f5005105be033937c800f01f40048ec1000a06bc8039015201a019c001843920463e4c003816f20560c7c04687eb1172200440d8187020a16dc31f83d9032e172c30e835f204e1ce416d8279205a40a438982bd0eca1b148124187813e00fc9a6416f835e187c2a5854d0b121ca437386eb09f9001e7c98045013e04649a6400580fa00247609007202a403430d806707de000c21c90231fba0c7411487ed0fd61fbc3f888bb117222b444f88330f8e206c3e187cd082e17742fb85f50be640648149025000a3e4c0b68105030e3db413b92c101e6001c20e816e830f046478d818d07b200dc244835f0dfe101a002c5f5205217dc80c8187044600ec002441780fa401c0339015201a3f7411487f1113e1f343f588b910021fd4413884500123b0430d83ef000610e4811841720560d1c28592b7085a3e4c0da804102da04143288f6d04ee12ac2dc9215204d194618e80030872408c2db863f0b9a173c30e818d204e05ac13c81250ca22c6a20bc07d200e019c80a900d1fba)))) (q (q (ReplayFast.packedGroup 6 0x409c18c86250e6120de00185e100022bcc961845f0fda406445d803b09aa47b2419c6250e511016202900c9017000c3068797912a1e5a202d34f2056049c001860d00024b6c37390190bc600ec2028319232e1f060f6880a880b000c2f1934f205618341f792c30f821fb498088bb204a20cc2fd902d080a132c99747c7800240840dc8afb0f8e000481081b925e22bba40dc7ef2055202e13c86c724951f2e92486388f8f0c6439093128f83223445c87cb02cd1946022845f2599134e0bf801f020513360858003000201b4216902b10160004085806d2036000c0dc84cd087210f4051804520311336000810b00da10b48158f930006406c30682fb1fba049c28592d485f7000c000806d085a40ac39a9029037207d480d8e33066e0884113836d06de18a41d682fb0792409c1ca828d1eda12ac38f8b4481e709cc000817f0022027408280fd1eda4994255883f257e03ca19fc0b70205042e085805885771d1c810410ba02a000c80d8001057610f480c92db02150aee28c90151f26000c80d860d0002206c7ee81af057640642f1833f200e07b439e902b08521f1c10c442980760fbc3f687f51176209c419884508061014215842909a613342ce84730ab61944288433f8002206c7ee800300d640543e081f5067e473a15dc00125b6117c15d481ba0363e4c80a881b200e1bd480a481f83ea3ce40e7481b800618341f78001269e16dc3a1902b0fda1fd481488bb104e4b6c41988952032178c01d9301080a4094265843520591e5e3cb863890171cec810442d83ea10b23e2c8c110b51f0e361863880b3016481047b38dd249542b8407b80f647022dcc3ed080916de0f6860f26c110de3e392c2811b0cfc046400180024032046c0030e86023221ac5fb265d105e30380028327000c3a0808da3be40a202cc435000500060018ec10002113420b85b700b2064c7ee807906be401c04687eb11721ebc2dc8f93266a0cec303435f83ea202a0c9c059000611340c987b3200e02341af87ea811b000c30783f71036023421b47b3800607d48db83390c0f1cec81545b9805e0674044441780063b04000844d0a3218cc80d846d0c1a01742db8417200e07b45f785050a063f74815833b0b723e4c017819d01121ed43d9882710ee22543f9821704f2409c31287c28b73000c2268bef0a0640ac2828fdd0676105c803805d266e01c497c441780ba000c306844d0b723e4c017819d0112105c3da9319104e40ac44a87c48b73000c22685b925a63f7403b833723d516e602e80030c1a0fbc22681810352105c7ee8505085516de0018001086b1d1c80a408d8c5e189c8039027010707b497540018b6e3b0400180010896406421c90210b723e4c0ca8ec12042000421c8003089640642db85b91f2600bc046805907ee020c7ee80790861020e1fb811701061ecc43b87f3103610d4303862b0c5e40ac92d90069037000c03d8075200e1efc7b645b989da06dc2a545b79d82000c000844b203210e40469021202a0fdc00185b7086a18ac3e045b780064c44085c74320510006760808d0b723e4c40f9015005e0654000405980b6206c0fa9006800302348108ec100022464579881b011201643d887b5205622ec4138833112a16da02cc10b0111000604690211d82000c0d88fdd022e016400087b10f6a1ecc45d882710ee20cc44a87f3021640ac2db92d914fe401c090862f0349042e315810b200e07d419c91b6903f066c40f8fdd022e000441d902b0c5620dc0d292e090771cf400148378c56042c80381f5067e46da40fc0030f82066c017805901120fdc315810b200e01ec21b481d8ab6194643288b510dd16e68108651202a06dc0468ec1000616e40c58fdd00f204a40bf8319066e0cec803902b03da183c02d82190fda1fd445d8827106622542db854b09de1cd481445b7800611442db901909060fb42f192fa8217000c30787b310ee1fcc0d2810a8b7340843289015036e023476089190b72206e02d8059200e3f74405c337236d16e6760808d2042194480a81b700062bcc22890190066178c48d85b901121ec445d88330806120c2db902b0c5606947b6810d024229723dfc60f05f11946328808d07ee3b043df80790252067c08b891914ba048c09080f5008e00a23dfc08d1d82000c39e902b0c5606947b6810d26b5194604690211d8206ac7ee811726b6069402c86070c5e496480341a580ea470a0c4c5e30c121b1c31c408d811a4082085c2f91ed902360d2900720363b04085934103123f743289015034a401c80d808d1d82000c31981290f7e11a4276804f02b60c1c81487ef0e6a40aa3f7c33b0e591efe02e8003088a152c27687bf2032045c01980868217000c222810b0f7f017400184450c1a1ecc3d7887711721fcc9099315052106263289015034a401c80d808d1d82000c31987bf08d2062c001844500ba4d3c81587ef1f26062457c8549101240a437d902d16021e0457f86c70f2e189481348098dce18049a147ef8006111402e934f205600bc04487b310ee1fcc14887c786321cb23dfc003088a062c57946519d82406c04680030c661944234819f00061d0c39e9029205640b4373860109d64cbc3888549204a1e043648afe8ca3000c222819f15e510b6316933a834b1bd480a901b1d82000c31981a51fba10b43288468834b) (q (ReplayFast.packedGroup 6 0x1eca20bc077082d177e30787c08693177c1a4486f8ca6453a436c3a922d5088e362822290d70fbc96848658e6a428242dc1eb23f1213e3a99210909b167c904484b8b1e4642100c1eb040107fe0f581fe880f0fb42034847869e45e210dc1ed043510ae1f7842a842f07b410b482f87a245da213c3ef084d1e6e417879a8fb320bc3ec47cd91021f32421c88110fd209e440884e8f3f209c3cf47b5904e1ed23cec8770f3920fe43b8842907722a442648379152211a408c8b510211eee46087ba8f6f23043db48239182212a3f5c8cd0fd502b646680ac902b233440a47df913e1f7a2dec88b0b79208644485bc9037221c2de455b90ea156a405c86f0ab51fd6438855a8fd721ac2ad47cd90e6156a3ddc86d0ab50dfe411837e8f6f20841bf40ad8f6e02b23cdc7bb0159002e3cd800a8f3b1e74005479f8f3e002a3e3c5d10d291f0e31392b88f2f06e4958429180ce0a4230cc4430c310c5e1fb83168eeb07cc95047718eaa49c23b7c3fb24a91db61fc920087d71d4c1f5473187ea480a37ac3c9230d12561fa84948ddf0fd48fe46438c46190a32fc7550ddd08fe0fb823e844b07d4112448187f21202107c1f3041d08360f9820c841307cc104420b83e6082a110c1f50441104e1fa841288330fd420c464f8eae197a325c7530ee1181e3a9876e89931d4c3b642d983f20b6222dc3fb0991081e0f98206882b1d4c3ba44118756458a15dc3f5082909c61fa841081e718ac045408d80ee193a02cc3f523c9000e2c9917c8003000c80d80f300ce401c0fa80611eda000402c806b04e2023480a83370575023602c8003203603cc033808d200d10c601485cd0449105e0fa82bb81fa0882138c2bb0006406c0798067200e000402c806b013a00440bf833704e10aee001901b01e6019c8038059000206b4138c08d2029064e0b880288007000402c806b07ee000c81084590861000e02c80030e8e1cec3a09015205647cc814418782524c2202cc001032601b47ee805900ca406c31791db0006105c80a80011fba0164032901b08b20aea02cc4170002064c03680f300b218bc0c3426b84d60e141384435826a06fa20bc45b0002105c810819300da3f7403284352035116e00084172042064c03680f3086b18bc22c91da882f00040c98437082d064e7ee900700c603cc001860f03da000422d843908aa40642f18193201a1f0495d90270fea189c413879683273f74803806301e610d48108319064640ac31581928b6f01bc8e1445b80c603cc21a9021000201bc8ed80030c56181a21ac06301e60004214c459043301bc8ee405984320162202c26507290bee00f80dc84330004079800305f6059c815860b080a409c10c90070f824032202c45900de100e31391da8433116403791d082cf1164085c3f7259103ce00080032036059c0798441087a408480c92db20521d0c39a881b202903ce0b380030432405407990210e76206a079d00d02ce086480a84051f260bec001901b0c1a0fbc000842920561cd4816902925b6406401d80f3200e1f049099027117220c44468403069218e424190250d82116a079c16704324054000806b0216060480d81f501e510a610c90150fde059a10cc16702c2042c001901b0c1a00043a387430e7a0d5c810902905f64b6c80c808d200e086414884291f250236046800282cf042c7ee81671109089e1c483811ea9059e806810b0302406c00181670872110421e864b2041059e7ee901b0006089c803934f205610d42ee85e10bc6059c8149019204213cc37392d70e2d10d680d8003269e40ac085860d07de1f0481386251016209c3fa829102c610ac4218877112616da113c001021606040018227202a10dc81587350e7640a481084ef26ad089e001901b0c1a1d1c810822725ea0bec00187430e7a0d24814902b205a40942778434844f1bd41139014852717f4996428f879a22fa0b5c06d03ea494c314828f052605aa113c001086e40ac03681f50216060480d83ef25a23f74079c337044e088431480f3204d0bee00080030bc2178c81492db2031042e80d80010006042c81084410e8e1cec80a902b086e401c98f872c8217042c80d8001000606d417d8439087a192e80c84ed0a9510de036842c85f7042c0b3901b05f6401c10c9015080a3f749a7902b086e22e4446900d0b6f000c30687c10c72409c360862525fe202c266c8270fe910de10c9015080a3f749a7902b0fd610dc0014405800206d4020800300d604a498590290e6a40ac19d93348433059c001860d0e861cf4814902b205a13bc3738435204a08647ee85b70fea209c44a86390d8620cc813421982ce00040da80030c1a01ac0948219106622e4813888d0f850bee000810b036a010480d800300da0bec7ee86f5202a10b403e902b08be1cd480c902909de0c1c1b6815b0632049496f42fb80060bec80a808d8e7a40ac316808c843307b43f5864b043105ae1138169865e0e520b3c001000617742f181688217000c80d8f930216059c39d902b0e5a000c220860d07de0c6419d8fdd0a0a05ac959842a82cf1334803810b2036000c8108405087a4064001800125b640a439a902b1f261fbc7ee81270e5a0c6496187f1113e1f340b344058002042c81081b9099a401c7c98003203618341f787c71fba101481485e10e6a40ac80687c1106e) (ReplayFast.packedGroup 6 0x1c7425d84730afa1f343bd540b8dfa1bfc6df53f58b1a4fd2a04c6030415501e2bc91a6a80b010405051bb876246eaa01c3b10f0a0f9aa00c3ad06ce0f929ffc07304414ff6152822d0ce2032c12b53c9a792230a9fdc5ff04154fe61e49184a7ef0e9c97b87010fb223249ec53f58f0a46ea9f9c5830ec10bbe38f82c3104a1dea121c24305dd4fc61d69308a7df1c749f6c8b308214fae3a693150ef54fa603b8220841317fc10453e7a3164c7a9f2c2e103954f8e9ec91990395123e24785570b4d4f86161835305e14f7e3d481caa7bb0d9c05353db845a0a9412b53d98ce6160c3b153d7a28a45429eac583240d4f4e239848ea7a312ec28f8510a79f0efc9e6c6a10b42228a9e5c69f0ef922de2aa84da8f571eac45b53c990ba136a9e3c3bf07b519ee342867b0bb54f1604a8122a7870efc9c6c59f27194f061df877aa77f17ec349501b878e406a9dec8690a212046161835310214eee2cd92faa7731c7c3a653b78976147c38e84db11961dea9b0c3b726c110d60b08434a76b162c2d653b181aa4ec29d9c6a30ef94ec60678028a75f03643489370a75b159c25153ab90ba11c426b93a987fa127a9d3c49f274b17f442053a38aa61d7a9d0c7ab10bd4e7e3808810a73b15fc3a692ed0ebd4e6e973848aa73349ec3bd539788e6122a408c3a510214d862c69360a72b22f442884b2a7271c7c3bd93150e954c960fd9324a7231314099538f8fb2217a9b0c78126c14e3638e877aa71722f48d3538784ce4e162ff820c90230bcc408938391861d7a9c0c3ab0b0e4dfe3308760a6fb0ebc98453798dfe1d329bac71d0e3e35529b9c47309654dc644684a2a6df160c336936d87561d829b5c15106214d9e0398028a5ab170c96a53658df61bf468a427584ea0c929b0c68923754d6e46388430b4d4d5e38f9355a62e4bea913d2fb0df6233c8a39226a5d701a4975534f8d160364136534d8afe469a9a2c3070d39228e451877c8e67189439953438b46457a985c72705864c2a979c3d125e54d0631592b8a67f2154256533d8b424cee2399328a66f198424753358d5a1df2997c8cf265b451c8d3532b980e1ab45db53298efa21542595327862a0e3c1345325817a09aa991c0bd03954c7e2bf86fb0ebd4c7637d8410a63721a43bf53178e9a4c563d288d0a62712ec3bf87cd8f9a2352988c85d09ad4c2e412877ea6130f241f350e98a5243a2271c4e30ae14c1e2d0841d0e4e147425d850ca60b1c9c3bd5301a28a4bea97fc5a125f70f0c38f877aa5f3159427a52f7874215f406592f58286072a979c0fd25214bc62c485aea5df03f414e52ed8f4a230a975c043014521a643488d4a5cf209c463475191861e943a852e5890215c2970c8c51076123a96fc267046e1a4a96ec4f909ea4b66027887ea5af17ec38992d58ba21a4a969c3c706c244fa968c6731ec14b3e2fc8208a59301e48ee52c3878e0d941f252c18be200d295fc5f9257b010c105514b80e2452a95dc61b042d4ade0578122a56b011c07252b38ae649da958c07508052cce26a8b32a5431b0435d528589661fd63d387f48ddb01cc376527180f205fa932c049041548fe302923e8fe71fcc21c92cf010d484e02692128d531aa40ae525b808e05728fdc07723f5496600c8154a4af0134301830b041949560258412a4a7179401a524d8c0a014420c476d81661db2217c60d088a00c42f2842ea49717442e08716a493179430486c722da00d291fc051108110be2178086a43b13b439844f3809e13ca90ac83b0fe9020e30a8082a42717e4908c3030419482603c87e8a40717c4912520188f6193a8fec2cd068947e63108316a3e70b6c1b451ed866a0dba8f5c2db040147960d7921ca3bf010c05051a9a44a46a431c4035806a092c0fe51d188c6010c96651cf90ba202a8e0c603041946de16683cd0689465e2df91daa3230ecc8c0517d81b212828bcc06b035a028a8bbc5f9041545b68f0888f0c7145ae2b285aca2c720e43d081fea29f10e481648b58c3a22d2850c04304d540b62f881fd235e16e2147c6230bf24d24112820d051e082a815c605041940a61d783e1204f0e2c1365025904a1de2811c6050415100603581ad0139002e01d83ed024e002c2005021a3c207fa219c06f0865129e0228461014112862508561094d1f0634586da863b04a418e46ed852a1f02274c4c70dda04ca084c4e90211406e1b283e08caf097c32b80b087c70f1c1f1437f8ff20dfa80cc62d0449405611d85daa01b04cc01450078e3a2dd27eec71d1b2d3e4e3b586989edb172434940b1816208fa7acc3cb07cd3d568cd922a8f7318743dc4f39842a03ba79bc5f30c811cce8ce873286630cc40bf4f1b8c4e470a760c6eb106538ce2c484f694db14ec2928a6c9687162c24e4b338bda16e248dc04511b317dc15d48cd8ace16c2460c06d014522fe30f8644917702cc06f48b98c3e4dba2a3c4fd0a8d22d636a863e915b01b405048a9956a0d6456448a185a604ca44fc58f09ee225e2b5849e912b162c24f888d8ace16b2445c5a303a113ce279915c910b22142f1803b111e46e42dc48898a4a14ec5b047bf80be1efa443c60f042d22162f1863891034c1c148487f8bfa0aea43bc8710c8d21d636a864690e7467441948718f0e029a3e4c3cf25211f06314822480171f2400547b3a2e6))) (q (ReplayFast.packedGroup 6 0x37c2324c6e70c921c42ab0c8690a19557e2cf8727260a148425d816327794996aad92650619557645e931eaab70c343018310aaaf0f3c1a154ab859a52aaa65d4cb2aae32e2a69c30f0bfe534aaacd4cd072955562c99554aaaf0a9c1518c58aaab1a1c20a4321878a1ff4190550f8782451440a950f0321554e025929a850f0f143518286916f1f3c3e9914510ba22dc3be55518b1e1272a95d52b04a544fe1e5913eaa9f18ac395554d87964612a97d52f0689552e2b6856309ed55262d08d98aa8f18ec36d53298b424ca2a71d4e317c554ae0fd952a85fb0e3c17e8268a9bb53745f154b7a96e2f8a8abc3c122ad54f61d982f72a7955162e685d30d69547e1d982032a3d550e38e8d74a7af0f0c9eb5541887a3b82a9fc2cd068154f612e8394a8fb51f4133553b83a601c40ea5539917a54de8a29304aa6b00fc04e55338e220c3a13ec31b04f954c61c78266aa5f18b40398224aa5b233c982552b826a0c32a94c61f0e554a2e034928aaa4f116c2b85025878a4e326f5c61f0e5e170c320431f8d5a37aa13ec3c1063e09f481255258efe1ab46cc552380d605faa90c8190651547e01f8266aa3b0a7414b86292a3701b49a455198b3e4eca3d1c3d10f4508163428204a2df14848b7551782c2074aa8ac1630e4e0ca2a89c2cf02520c32a88c71f1899543e13f877884df0ecc137830caa1b1a2c13543eb8d0e0faa99ac5a12669542e02584f6aa1306c40e9550782a20b3ca7e550583f2533a9bfd14726fd4eb62ae93acaa071d5c11b839486430c8414155018d3e1b6a0c9c175032553fe03480a0a9fb05c49c854fb888a4252a7cc1c3037e01ac05054f7817a47c213fc37d04fe0c92a7ad1470ec153ce16787a2a9b30404a6c54f184060534189539d8df614dc9ce54efa7aa4b9c06254ed8ff21f52a75c20324e553a60ea80af2979539e3888310a9cb030c41d93d2a9c70d741aa8b48a9c30d545ea54b18b1e52c2a6fc409094153761ae8afc818b160c33980c4a9b711f4a5e5015871e0e1480a54d981fe00a2a6bc147005153560e9917502fd534e1878311009a082aa68c66f18d5533e1678028a33346643b054c78532531c14e54cd88f611f411f5015a30640541ca54cb854e0ab461554c9809245daa62c3bd2989531e0399348a98b0eec65454c385a20e52a60c3f507ee1192a5fc5c30c9152f60e981d500e2040aa5dc04b083152e600f817ea96f0a9c5da54b58dd6176a2dbc46f0b6e1192a59c06d044152c6204849ca95f02d411f54ad85ee0e52062c0c527a5529633994a4a9570f3c1ca54a98ff20a7aa53c56b09394fce33693f284df0e3c13754a5818a095aa51c8270ff508161d98205285708cc13446b18d621acc2ed539387864e4a30cc4430c31489e2cd9226a75f16349d753b3878a4eca921c2a72485507e29e941ea05b1684a154889807a40b2198c12d06610be629c888880bf017c17c530587864c12901c03d240551d63129474a577019c95d4b3380762ccaa50c5f9041921ae032886aa2530f2c94850a5a2521cd439e873b2149408e0289022a7eb0ec49fa491b88c2246a3bac0510ee9527e2d185410b5d527602c829304cd4c162cf9304864345143bc83210321526e1c5838104d152661549228a92f1e0c8df54958b461e1c2d8455b88e615f42ad549382ee0f3c1a0536785320a740579366a9230e7c98f548f8d1609b21bcc69107d50cae28487ba86530cac1bc83288d53011c354488780b6221aa46c5ff04c2082aa45c03d0be216e2a44c06b0252069c0bf53318bf64cc2a43c6a119451f2e00691da842f1f2c10b54858a06300a2efc5e3088e177aa3dc5f128f5520e06c8692a8f700f4a3d54818be6514aa3fc03d0be207f2a3ec68b01bd499e00e9266a8f748948d781fc94c3050c09d8a60a8f304f40ff547784c60392a3ac6530da61adaa39d1b50ec151be024946ea8b717cca2d5471808e0472a37c5ff04c6082aa36c729068951ae54880cb1565493e2f8803d249e07f2a34c077066e0882a33c54525714db62c3936ca8cb494ca31d443057105be13c816f010551863638a12a8bf06642688af8a8bb026c322545b8dae1902a2cca81019629d2a2bc4630c89515613386988453016c1148082a8a7188c3204a8f951e490c54a82a5159d490e15082a915392a3e5478aab055e2a9230cc05d24861862a28c5d10d3510be02e842ea89f019c2ef544d8da618948ea544b809e1c6292ec65324b9512647081df12c1511e1fa83f708d50ce619c872aa88b172434d489b9136478c9125443a3c2200aa20c623044910c60fa8430a2db45b442d543f8efe0c84141484f8b220ed442746798cf21a0c2ed543d8bfa17ec27a543b83ee07d414b54398b3615ec3dd543784720a72a1ac3f507f21272a19c57727a51a0634086770bb550c6383870d0bb550ae11680eb285550be2e585bf0e2d1d9e237876708cd50b61e78177039d50ae1519429878a1ab48a95427879e05f40e7542587961e42a11c1e111e150868618eeb087e4362a0fc5390a522e12a0ec0e9023d506e32a8480a7b312ec29084daa5c3160c97093d8853f0e6c150941a85370a7c1c5829aa40f15dc9ad9206a83708b412b541989761faaa0bc35906aa33e2a0ac77b262a4de2a09c2af0ce24f3a9bcc35926f1504638e93d0a81f218c8a3931ca81b) (q (ReplayFast.packedGroup 6 0xc40005367aaf64d9a9dbc59f276d4c2e1e1930a85df0f0c177431d80e20c72a0ac3bf28295a061e18c9cacff0efc1e28ba8acf759ec072566387ee07d4b31567d87521d7ab3dc01f02ad59e61c08344a9eb0e7ca7a5677802e00340725675a04a2f82b39c601083152ee27583109def005c00680dc9dc718bc2ed464f893252ea11ec23d0c9d3b6e85d8edb1dc63bdab38c3b5082959be3398f4cacdb04ac0ab566783e6599aa75c3b304d253ac136566baade49cab34cfbb038a3d2a384c2d10e11439622590c0a19f1a24ac750bba176433c21f90e4accf07dc1344ee3887a3b8a85dc445089642eab32d23f0941598e3178678acc34ffc80c91fcacbf09341258f4cacbb131ca73473180b209c4398860106254ba62fd92e90d35596e2fa85f9061d4e662fb8840865b0f0c9cc832cacb34c146a242fd87660bf2b2bc5930939549e1679526a8a3170ca28552787220b44a9348e7acae239c15088e2acaf0ab41538982acab14e46c1565381ae00a2b28c5c70baa1a6ab27c5ff257951162df94448e131c243b844e78a4a2bea271c4e709c559360f181e114f9592e1d98310a9af011ca6b564981ca048ab23d0d721ee1114774532787664c9ab22c5fd04e152ee2fe94baac870e241c08314ac830104a6b80a2ac7f010418a563b8a7658eab1ec1b3035a40328efc06f23bd58ee292853116f958e602194fea95b0bfca56563783c22af2b1acaef06aa2bc2b19c5a503c61dcc0ee8a64ac630e3c1c28314ac5f14942988d9eac5b476c2e5845aac570b3c0a38132ac430a8c65b4a7794ee5882a67d183299e0e52b12c06f024158865d49625172929deb108a76ac53172c2df8710aa6707cc0fc85d90b8e54ca807cf2b04a2403ab11c53b2c45589e29c85311b0158961518a7cac4714c45aa561b85422baaa73d55b29cd29deb0d8a76ac430ab41538b8eac3f0d54531561d86ae2af2a5cc01729714b8633983a925c1586e1508a7482bb0064006815ca2b30efc8ac938c8a2314448d35619a046082495684a0ac2f4ecc8c593f2ac2b0b0cb045611872a0cbc14b560b8c061c4aafcd60b2bf234eab05c6fd2c21581e2ff820eabb71dd410785ff093957563a1910aab8f576cb038d0e833b3a8c7a4819d1e1d486690c8ea3022a3b1aab6c1df13e1559e0079566a96b06b40e953cda2e652d42b842e38b4203ac171410783be041a97ac3a325e9041e0838be2a5eb160497a4f59844252cc03b81ba820f041c1d88f58a7174514426533bac164e2a083c1df020e2f8a98ac5a10d424cea083d5df020d153e98a874e820f571c60b83cb2802153c60c8b9f2ada19bc0838d0107865752083d56d020d2296a9c91688a9f571c12bc365014d041e1d2866f180a1a849e6854f0d9a0dec08382571149571e0ec8afc84a7571c12981caac27167c25d855b1b3155e61e19578ac231bec6975037850240dab03c3d32c0d583e1cc82f2908f0584423560d873e1d82b05c3a52bd148b6315922ca9b7159ca6d5609845a0e843db42e38d5a4dca12ac7f70f6e0b8c12a54d1a34a194c93c4ddb9bb6377464386711c01376e6ed866d29a1376e6ed8c8486f30edc1bc5607abb60d7459e5605876e0e52b01c1af03a5130e2618394ac03007c00c8102abff103c02955fda5ce4f4aafdc351064d12462c78571092213f2afcc6ff1bf157de1db86912b4a000a1bfd5f706fe343aafbc35906a6352232fc4c70cbd57d61e885cf0baa1ad4abd55f38b9e175435a55f1803e004406f55ef8b3e16846f255ed8f124df2abcc59f2af157ae6b395e98586543aad4c6bb210533c60a195a8863f0c7c67895e78d42337218fc6a3063d54063199500abcb00fc06f55e382c6570aaf0c2d30689577e1e595dd875e0f9aa87c71f2a1d132634384c8abb70d641ad8b58abb30b0cae18b84abaf1bc417a55d5a79a349aae9c1430dfe0bcaae8c6210bb50a263788288ab9f0e0c1a255cd897613629bcc51f26f10dfe1aa8d0084a70b9c16f837f04a50bee02382fb24b5571e1d095c6ab970f2ca4b42e185c2094a261c4c509860b62ae4c3c10d46167c98555c78f9e1f540c887f906f957161c283e086fb0df416e8252a6d305dc9b455c387861c9c93e93048f3f04dc09f879eaa5f50b40bb952f292557062ff82f0a9cb539446255bf85a60e52adec233230256ee13495b980925282adbc17327210bc6021820c851307ec178428585120dec14255b5a2f656ce8c5938cab6317d432085cb0e254e7e2c38143273d56be2df8712ab5b04b416c502b80a240aaad5c5f50e2556a68d582f2ab4f004400c809cab4b09b413495a380924702ad0d5550f21550e38f9542ab3f0f24a4b559d877e4542acdc39b04a9095e3fb8256ab3300340ab5597876a534c20a5595a41e4a9aac9c72d216d5646011801501b9563e1da870f0b221052ac6c71f2329562e02284a0ab134a9c021830cab0f10e49015585875a49a26edc6731bb514462a88510ab0717e42fa831289ff01b427f55818812471aabfc5fb0d2955f603b829aaaf707dc0fa8298a54f0c34aad820a84b34a9c12c55798e4e1dfaabbc5f30c8255d62e48694aae705f40bd8028aae355ac03b8296a60322f42d09300a9871d54a61556f808e0124189556d973e0ac460b556b853a0a5cab4c6292691559e0068102aacb003ca5e55638a6e) (ReplayFast.packedGroup 6 0x54d2026ce6b069217e437b85e9009a00ec09a96d502de07cc44296cd0996552c2dc960b106220e472e92230f6a0224702804308c64b3445f8e2310d63a1a044c05d0111221609a87570eaa158c3a9856d09fa3a1489d84d523a2303c4b7866d0bb618ec60643498dee013409a96d502de158c3a9856d0692180c27e8e7f0c1a3a1426a8c0f17ee19b444243499cfe183437b804d02de1d543a98e4f0d920d2237bc04d2daa05bc3ab87550ea63a042ff86930d82473c73f860d0693221426584d50e223a12086c71d1805013670d92570ada158c37b84f509960134b6a816f03e63a142f688911cfe17e490994a12dc63a044b184891c1a393c1a48e0500ba00cc99c88390f6a021c082810d2cd638524b1c7570eaa1d4c5f489690a7e176c744863b0f11224670d92570ada158c37b84f52daa393c26596dd1d02183492b8e850bda01340b78569071a1b2431c888f23724ce4b638e051c1a06d4b6f811903a91bde70d92572daa106c0b787531d0a224437b8e0d2dc211a44b156e1a4ae3a143a996e32dc23a02b71c5f90eae1d4c8e786928def495c74285ed2daa05bc3ab83930eaa0e343a981f328de3a0472786f70bf2484c89d96e31302176c311861d1c8a0a64741827917715b8e3ab87551d125afc31d85db0df625ba89dc75312c72fb437d8bf48def106c1f787531cfe11a430686c917da258c5fa8be90c721bdc333913a9123386c4488e4eadc312248e8cbff0df62fda448c891060606cc0ac4891adaa495c7428e5d06921d1473e4349adba495c026816f0ad20e340da83491cfe47440e943499cba3a041c3838d0ea618341a486c911222014b6f810507c20f645f38bdb0ce60afab6fc569071a027403481d4ad8f00dcb6356dda4ae3a143ab87530bfe1a4c9088e5d239e1d0c73f51cf8dae3a22254c4bb239e4f620cdc4a90fd502260cd808886731d543168338aab74d945fa522186864882908c04d242136de35686a31b6d39be13c8baa82df10e40b78e6f00b2556cb5ace05087e39aa737d6b502de39bc21c96d52d6248fc311861d2d7213b47028e1b1c8a3a0c727802f032a045c11456d58ade158c24f946f09395ae67398e05088639f2a47c56f0ac6523c811849ea91f0e4c1c3948ead6b39fc737816f2cc129be3b9963314de076c56656619c0a11147394207ad7a39fa0b7c20702dd556e7378e72840f01a4035838d0ad2075a0b7c0431cde10e4051816f07ea17142e6820d08720e1c1c896e12d7a5b7c9638e7e82df10e402180a3070e0e440b796e32d6a40aa0b7c43900860284b6a801f014639bc1c3839103e65b8403e81b902de4ec4932820682df010c21c80a31cde15bc1c980a12daa5b840dc807d259a5af408287570eaa0e1c1c685630ea60e440f980bb093e03dcb6e96612b12556c120826d0bb61a4c3608e7f1c9e3914b5c861d02de3a0ab6ac04308720e442b681f300525b54b71c439008602847378393070e5b848118059269e191c73e8e73088239fab70ce6b1cfa10ec73956dd87260e1c103820d0bfe09b2b6ad2cd00fa04cab5ad2db2dbd39beb6e96e11cde5ac4b6a873d0e6a5ad4b058e84adab15a41fb81f30ac61d5c2b78605245a3a1a737c7552dc65b5473756e38e7a1cd472c960b1cd95b86b6e844b0872086470256df80fa06e418845bd83da1b9419185bd099a086ab6ece7f1d1b07cc2fc95d09ccb3a3473287411cbd2c2e5b38b5f0ce62c2a771c7570eaa0fdc77156db8d5a32dab6cc7550d715b5e3aa96d4aa9f1d54aa74b33887a2ccab6ac62b0e515b4e39a9110ada3393c3df80831d0639cc9588e14ac171d543a983052c15505e362816e9a7f1c747504d07a82e34fc1a98d06aba31d5c3aa83f72ba15b3e09481ab02fd3a363a387431d195b363aa87530e215b2e3a18e84ad9318143aa87532d895ad63a987352d6a3994275962899931a8466454bba97648fab63c48924495b162758710ad871c746534e079ce210fc70356c18e3a273ab5fc387071a1d4cb56c3e10f1554a63aa9528ad575ab473e4e9f89de1c42455c8ab1cce1d0c74f48ab8e7a5aaa3f8c8ab0fe15ab62238e6a9d1f5ab474756bd9ce610f473556bb9d0e1cf472e4e8f9d1e397ab5cce4500ce39cab5bc5ad250d5ad639e873b1cbd5ace2df8728ad631d5c3aa81f307ea18142ed56af84e61afa1a4c3490e863a6ab56c7470e76399ab55c7351cc93a3e39e8e8ea2b7186c02f915b28fd5a661d8969883fb09340fe4f1d849a3c7256bd6ab15ce19cc56b56ab8ce219bc56c48978b1e225c27e42178c1e085aa38c04128e1568e2d183cb03a5491e18295a2a3ef01ac02091f6856f019c13c8083248e0ada930c069013d226e30d92608447122401b889b04455aa6000909b2d4f0bb47d056a59d9e063c75d56a3807a0802b50c6a116f55a7e0368224ab330064acc569d81b209aa5d1c67117455a6e1d88606ad331e1432556978b0e169c8da8410ad2b0b0caf1536b859a0d8c9b55693875e406ab48c2af07b55a3e1d8878307d55a3638e90fead17188495c520186b2456233ec67d24011a36346870b08295a262d283798f220de29e4c5250e9d2096116882527651c069a6870127915a1e0399440abdf1c7428a536986ca4da2a7ec59b2bdd527e0a494fca66b0f1499a465f8b12527a16bc2d70cbd5a1603c8f1aad07))))) (q (q (q (ReplayFast.packedGroup 6 0x18348d496e3841600028d4c5e3007a46a2b70c55d0ba6173435f94bb81fa52ea9cfc3c922c703f40ea49bf870a0cdc14b493f927e26fa52dc5d30b8a458c34b4a2b8ba6171434a858b2226265e9cf8a5b132e19c451556df836e13f2b6ec8f503b224bab60c1e103c623d2aa8c2b10d99552e38f96c0a8930134134542b87ee0fd49d1d0cd21c610f4885416ba47605ac37a532d86e64fca968c04d07260e1c13451718ba617141fc83f52b22127c25091638b261a527b0c8dd12a224d449c94ef12413d061cf93f29e2727b4aa889d69cf70fdc1fa8e7b284210f4748c4451db139ee1fb83f52172513c86c4e71883a12b2734c09b024138fe2d3932d10f5387e2c784fc9c0f0cec05349458a7614944a24d3f8b021bfc8b84607876e1a243034a578b8a175c38987170b221e0c34491ba949b1a24a154a43854a42021f1c36107c5288e04d8468943f0ed418849f38df626da4dcc791020d26de1cf93a28aa70e942a9934c931b0fd41fd859109ed24fe37d89b682ab055449f85890b22163c2b183f9021226324c8c2cd06c20f1c1a0498d8ba6171400a8023137226340e2894b01ca1a6c7b0899103ba248433989509323295c3398990931b26e400a80231296263407281dd1a7e3c4a4dcca2303ba24d249fc93f02a9252e4dc894b03b6577c4f949b983c60774aef892e927f24fc013801502ae3f124c6c991002a008c51180e501963c4a49fc5d30b8a00540118e07038a26e426a893f131a0774521858d0b161a6c5268a1f01ca4b424dcc1c5002a0fd40118f4101ca162c2c989b903ba387c49f4e079c0e04ecaef892f03c6252c2c68e1f8df62542703c93f03b6577c4f34d3f819624824dcca430276252a0aac15522e526de37e89b682ab0e441c3804d1d2205540ad89b9009a38fc1fa8e7107f6387c27e954a9373013471f81b71cd20ba44dc415b862a06dc187415582aa132c013801507ea39c426a81571c3d055602683870722009c00a815502b626dc0ab831482ab0fd4738804d1c7e00f42f683fb09fa055416d8d3f0872458c2f04d3f8b9a175c70387291a7e2832703c3f71cf60fd400e80150146381a507c93303ba283a0aac027002a05524dcc5cd0bae1ca469f89b882b7013471f8027002a0b6c176815b1c3d3a461fa8e7107f613d474884cf1d2223dc91e8a42a673078446e4a09a28a4622500d1ff0b4d25861fb83f52671156e3ec855a91ef280447b85b30f0e0fdc1fa84671412026c4b081db1239282650085b30f0e512247bd2772c161624504858d142e1bec1d58573140216cc3c3875f11ee22f450292f3228a4cd44ce56b18b1a1d4c1fc83fb2d615b5682384ab1edd280650096cd8b8a17343204e93809a38dc7498e991c1e492472956c9a28a5672500d6c914024a8cb65c58d24ed5b26500960b0b661e04a6089d7142e23dc93b92f30b1228144ce8a092d8f4cd48c5949091ef582c47b81df13ad4e7e9cf8a270ce626529cfc66d0cde2622500d60b0ba617141fb85d707ea11942d987850f0e285c50992770b12162c504871114021a4c37d866d221d4186161939e8ceb19d483050638a7214f44a5500b8ea61e2a793d0632016094479352c187160f8215ac24b056a4b0291dc3c92475101e2418406ac175b2421c960b217a5b1ab64d60b088e10ec21c85cd0b8a0fdc32290d8ad8f0fdc1fa90b90882430ab5bc24d28fd456e126915aad63168c2b8566b84a259aab4cc9db07fe279aa21c4ab146d0ad6a2182b4ac170fdc86b84390b9a171432283f52c153d5e1258f56acd712244c4560ba18210f487b50bd8b9a171432250bba176110c226844921793b7621d84411db9554620e89e0937f293437f89beaa97135417689b6aa831074b6d553581862622772c4471dc952ee1e881d4a91f162ca1a54638b9a171431f544f889655020f8c1ef03e21edaa0bd14526694e6e2c3939b26d94dae1e881d2a673026c23352798b9a175c39452678b5616a48b95257875a0f9a91ec525148148b69338102a44315acaa84fe589aa101a33ad0790a163f92199cf490002092c8334169866605a22ddc5bf0b921a5a02fc05f0b7619d28e8cbc302762bb2004c06d0011473e0d69522a277168c2d74e8d8e1e4daa745c3a90cde15e43b04e79a6861cb2730c5fb0eca4a62630c6db04d63182711c24f282d00d62f7824b28c600d20fec5eb03f9386e02c80d9204525be2c485ac92c7029c1f083b10f1122fe32992790d2521ae60b863717e1178601e85b882df1634b4c404d82de39f402696b1205621ac72e83051d0a1d0439b85e090d71cfc3a385e19d0e187c73f416f82de178473f416f82de013481583870722117400394ba8bc305bc72e96cb2d9201320b7c04d2d6240ac182816f0c5a48f402696b102de188c73f416f809a5ac48118393070e15a41c6816f1cfe187422e829900b2191ca47934f10d505be0b7804d1d0e40ac18287351d0905be026902b060a0134b5886250c3e18ac0b78e4f1ce63a147228e7f1d061784a2748919d161d1c73048858ad2158cb5b486b81a652f23dace5b071a0e4430f86231cf24884721421780b6085a026c04d1ce63a3473f87b5009a39cc7468e7f07ee1d5c2b785690ac607cc301922d2c165aea3dace850def1cd4b6b8e868d6b1d5c1c9838d0d6a1aec3148296869318a435f40898232) (ReplayFast.packedGroup 6 0x83c3098696841f083c11180f107ee0fd486d910d218a440c21e861328c241aa361c6c92505083e36180f10cc2222436c820f0b8a0054105800112424a0c4be46d98f061b62444c6c30c26265a361c2232179083e111861301e244141fa90c320d2265c33085c5002a1b145138a13132a0ffc1268a470002563c10742238b8a0054b718889044603c447286c3220a24bc4ca86a1131524be12690688d87239411180f10d8641b4490c24d0d922652361c8e507ee0fd4444846904461b0c4ca8251049a3ca482f928928863dca472c8890ba617141118697220603c48868439002a008c83580e524923d32444c2232d990a36128824b20d5088e4ed8979002a008c072828d0c2622243c186d7130e005401180e508722584111853b126a2484b378950844703c41fa90c121f2419c87d82231e9122261468613002a276c4bc802301ca261c4b080150b8a082c000802301ca3d4c8399101049614ec490428d851a1e0c00a85c50416000400a802301ca3d4c839824b2a6a2392146c015004603944ed897908720a343098463257e00042e985c50d360fd449790f9218a41ac7a6853104962222146d6e7002a008c0729218844717a41114169851a05a24c3c4630245184e07885d30b8a1b7c36d87830d35038607089db12f228ac4c4960b070e15a41c685630ea60fe41fa849d0cc239cc4c38a17140a0ea42bc8761117a451499a899d22c603c44ed897914562624b05838d070e158c1fa83f9093a39cc3a98a05142e15e4330898707521d8445e9145266a26741c98613053939cea6086d707cd28ae2b187530ba6171434a9435145538d61e286ad01d64ca270ac04d1c6a38bc2678e3a931314642b1875313b625e407883f707f20fd4070849d0cc23a0c73989891c2a12ac51e898b0b3615e41d494730b4d26261fb8e730ea6174c2e2856307ea0fe4070849d0d2a127c30981192d6a2622309c3f71ce603c4741861307ea39ac02680010ea6174c2e2856307f2127434a86c109060e1c2e685d7004648b498486d71cfe081c8d44a1ba3f60f824c4c3f507f2158c24f849d070e0e344ed83e107ce1b5c2b4838d07ee0fd40ea9509023211a450740e18ea6174c2e2869b13123a0400a802301c201341fa80011cd659ac70649898ba61d4c2e2869b1d02286c79f89891ebf0134000824d1c9d3cfe082804d01e20fdc1fa80011d0639ac7398e4f095612241268e151c1a0464b5a8e0500ba493a50dca3d143619cc4c54a2b8ba61d4c2e2869b132e3a024edc5d30b8a23dc4ed87870f0a16ac2d48a2b0d2a523c4cb8e8122e528ae51580f111ee276c2d485ab0f0e17340119173071a5afcad194bd23f6468a515c3af11ee276c2d485ab0f0a1e1c2e985c512d20364349926714470e4ca2449dbabbe23e42c685c501e2162c2e9869b0dba28aa4c0d6b51ce523e62d185b08f2f462c9ea46d1879e074a078c0f112f255141fc83f50da2162ca47849f0d162604ac846d18da2276caa280f112f21e1c2e985cd002a008c3cb88f91446039247cd54501e225e43c385d30b8a3d84aef869a8f2f1b443cb88f90046005406f954501e225e43c388f7014e48640dc81d912691e5eaa280f112f21b443c385d30b9a288c07889791e7e16244ed86d10ba6171400a802301ca1a6c7b0954501e225e43c388f70b8a175c05386e10f2e1c4490c891711ca240c06586730df63d7a7b0d54501e225e43c388f70b9a171409194570dc13cfeaa280f112f252543684a23a6fa1afa4edd54501e225e436887870ba617341d88a228da303c44bc801500461b444ed898101be23d406196dd11ee17342eb83f50a8215144f687292d321c7479f46d18da2260607889790ba6173497986be92d345cc1c3839312ab0134133492f92d2260433989549213427c1ec90728da303c44bc81df2d6223dc28c891703b623742a093431212240c476859f02d71bec1aa935681e305acb6080f102d63d8449795450da2005401180df2dce4df436991acadcf008c00a80df122e23e42e985c511ca1a6cb37c0cb2cdd3d86aa2959f0da124beaa285cd0bae3d8449787290b8a1b441e480f1230a1c4c36a816b002a008c06f8f0b24660a549b4954b022a3d427b0c6d1079224bc0b580f10b8a00542eb83f50046029ca0080df0e2648640d981b909f624fc88e492f8ba6173435f83cb02d603c4aa285d30b8a567c49786d32bba1a6a497c023002a037c8d681dd1ec105ae07885d30b9a005401181e3125e0f2c35f916301fa15a408f812101ca0ebc0b5492fadce077449756e78b9a174c35f80fd0b9a174c35f80f12dce047ab4cd69913ad5ba61b286f4adcf007400a802307a250b4ab5823301c95b9628c896112895b861c491849d3f3a7c18656afa19a438c21f8ef4a8574254845843d211d27161df83c313890cae19584ac87c70eb41f14a23a6121afa368c5d30b9a1afa078d5450da2007400a943501e21b545118439285639ea511d54501e21b541fa81e103ba0fdc470896514462472078c3f721c61b441fa90cd286a03c421c843f1dea007400a942badc20282078d0732a8a07840f186d10dc2444ca1a856309060fd486680f100020934a3d40f187ee438caa286c10ba6173400e8015051e4134033861b2d5e03c2368c4832a8a1b042e283f7002a0fd434586d30da24334871910b2856)) (q (ReplayFast.packedGroup 6 0x193430887950fc25ada2dec24f1c110156744875707260e344a880550c424ac436a921680ab18842de945b258e393c9a3805507260e3414c804d070e09a47358e830c2a39f42248e048c2b2e5c30a824d1cde391a30ac56d0ac613d40268e291c2a09e466145bdadae0e441c68185069618840268393070e4d1ca2d92c70c8a531c13485dd1c9e0c8c71c8e291c6e38f47108e2f1c7609e430a864d00c60fb42de432387220e341a58e4512c2252c1918e869297389c4a58e2492c32e9c5c9827912c125f6026800092a33a244b2895092f325e435686a119d925e666d86a31bcd25a66db8cc9198125960268393070e0e3432386d50dae0a641348e4f1c8a25644b0827917562ebc20e8bb292c3013471c824d1d3125665cd8b97083a2e724a8ce43009a38c41c98387071a191c72686d50dae0a6473b82691cea252e13c824d171d251613c8115120524fe0268755070e1d4c1c885f51d3e56aa49ccbbb06aa2ef2499c04100d6069c04f49218756032c9f149038496519247bc6990bfa127a47ac01501a2594a46ecf8d1d62060c75d4889903e2bc41ac8aec903f0d6c1ae8bbc8db304e48e845338db2149e2998c0b0a4e3022299c5330a42304236ccaf915fa146c57d45cdac4617322ebc0150bfe49722e9d0f91e92122486045cd9b42369c2908b588a5f0d8c8db43f9879e05dc1b191fc87ef1074870416b855e4562013c71d282900561fb897911ee146400a8541004e0fe45208a330b424d0cb5889cf02d629521fcc3f712f217342eb87290e3a23dc88f8e8724cd0fde0f18027802a0fdc1fc8961004e00541fb89ed13c214bc4bc85190a8610c44f3452f8a5e00521fbc0270b9a0fdc2eb89ed0e521c7478990e08b8b03f4a16452f8a8a23da218c71d0337167c25d85750b4e21e48a288610eee066c28643f9804e0054b60897911ee4d0cb58854113da552c4e289fd13ce463498e43f58df615fc9db401587ea005401381df2db90fd600a802711ea076c46e415581fa0f448e440f187a24bba011ca0127650056444802311ee03c41fa801502aa499a1fac02713ae076c499415587ee0fd44c040f191ee008c2d185b1003b16242a54015803a0054051402382aa008c44488f708c603c436f88f724ce0e34948878111ee16a42d5846301e2174c2e283f907ea046436d896910261a6a0aac88902aa009cb58878a80472224b5883f707ea11a4011815582aa23da15bc5630ad216c2011c8f7004e00540119267070e1e2c36b81231446523c07241558b8a175c29f85a32d621c440aa911c804f0adc4ed89790b36009a15bc81f0a5d009e36c8959004e0ebc80d8903056e276c4bc80f10b9a17141e595df24f20f84aa587890c82248443c85a70a3210c4b05898d0366511c6db911692430adc4ac914512411b6648189db12f21b6446a8843128a169a49ac3ab039524869d98920925f235442189258a4a169a490d335146d24761b091ee922f166c9d948e99eea40dc84148258792468a297c9db104a25e21fdd13520aa09e484242b7804e276c4bc85cd003a175c297891d07f62484492872b239a0f2c8c2954b14ae0adc0f089170dfa23a2492c52f2d26009a490c52f004e0ebc07885cd003a0f248d1901b26910fee2978027075e03c42e6901b07f60f2411994c687f717342eb8027075e14bc80d872b123a00741fa83fb239a0f2c1f091852a96295c490855d056e24fcb6f84f4856f009c360824107a603c41fb90f3226a415415b908492435424b05896112c9247629780270f06181c9ee8a569207276c2bd89788a5f14bc48e48ed94024eea297c9db12f223b429785790b36207c36c88d51086240c50796e50b4d240e4ed89790b36418c2d348ed804e276c3c1894a91cb169c8ff884c91c31c74893482583c22382218c531247910061e28824841f469c292935a81c31bf4b4b40278b9a17141fb8027003a00542eb83f50046083c07088e50802026c233854311da5a3c38887290416240c40f843126d2552c49f911a92070eb4b70815a91db239407083f507ee100404d96cd08d11006107917113b625e407883f5041e5644250866107f2127c2ae80e124162394b4785cd002a008c1e5915f297a074c47694c724320e1420083e091db245c481922711d924764ed89792672276c0ee897891cb276c444c97903ba247240fc3cb01e2173407e829d26660a6c1c28a1a8db3077449c9335124914be0ee895081c303842978a1301e217342eb8a050d421ca450686138e3a445a297c0e10a5e518c73d452f841e03848b8820f01c214bc08c960b002a4b34999452f87f20fd424f8a5b0941038607880e1217a1b6a111d5cf2035038629786610446582c28c89db12f2083cb4780e10c261b6424d811922e6165440f857926b64db240fc51901e2173400e8a3d0af6169c43c9145266a26bc0ee829b12a206bc40f46d98a5e088cb05851913b625e4107968f07f20fd424f855d0ae6166c2d3887910f645148a3936d147a4cd49cf89ae8a5f088c4ed8979041e5a3c00a83f907ea008c06e849f094215742c786610db2245c481859b26da46d429746d9ac16007400a80230c26027c78581030792580a309c3f707ea39ec36b96ae8447083cb478a1713b617342e285d7141e0f2c8c28a0d13661ca4389871d0dfa446a107c2230b9a171432285d30b8a) (q (ReplayFast.packedGroup 6 0x548c00891e49207568c44291288baf08cc2eb48ab846647242ebc2972302175c133489189f2512c27a48878b4620ba00ac5a3252200540e94261866e52ca12ec25d04c20e52049c099012600a2442c0af008e005242dd0232c9e1282402c07523b91f9e2c585b08fcb05cc0bc88f48f6b012c32784190c021052380c6550def02cc2404015802a452a361c0152a091ae600a94ce8d6b0054a6b46b1802a590234dc0152ae5064e00a81928d270054a6c4681802a405233dc01526cd19e600a925c8c2b005433d4609802a1ac22f0c0152395176e00a86808723005433c4323802a50c218ec0152761081e00a831c83130054937406d802a176a014c015005101562e4848080130024191805500da062410392c9040e0e341c883412a9e5aea1a4d3a50946104a103c3912cc218cc10392db071a19441a0872d115506262b4838d2a764774004838d070e0f845ec818903cb076c5794189871a15a40e98055035e0792036d2e30c12079430485e1064601542b4838d03a60d240368225259a194401f8393070e013413386330ade158c3a9849f288a3a4c0c486c318c118262f0800906460154304863325c6081c022806d071a0e44051806d035e0ce21a4c7570691182619192e32cc1178619192e30bc259842f092e303cb0c8c004804d0ea62fd474480552d7e1b041c3838d07c24a1c5ec860915e60d747168e5b1c0607942174609877e15045f68bef2b6652422f0ce89001201541c38569071a0f8494392f32c0602922efc0150ca2011480645dd897616f62bf87008adb01142094339a0320d141104217a82e22f202ac055064600243aa86b91d1d0156191833900aa0c8c004804d06721d4c7448387071a0e447478e650ada085cb56456d89e60c3494b42178d82085c3a38e7c842f3a3c0268e5f1c5a392c7018e411cb2179410b860f00b6177c2ee82731cc651d4448433980120c8c30491f7071a0e1c1f085e1067239741ec87471ca10ce60268391070e0c341c685630ea615b45e68bbd068616f419c45e1870e01341c88009061a0e341f086150bc22ef230ac3551cb918261c6856903a5178619c87550ac61d4c2b687130d3a180427b45bd8d3a4a5c27b4407880e16f461a866d187d16f6339866f1a41101e6918c410ce234f2191ce7f00123a2402687550ea60c8c20395ab2d7e1b5c2de80011cba0ba474245bd809a0e4c1c38269093a2e42203c015009a1d5c3aa838707220c3cb2d893f080e57442ed86232d7225943da44078b9e1912191ce7f00123a240268387071a0e441f08323061e24fc44243239d12002473f85bd071a0e1c1f0804d07260c8c20381af20161b5c13492cd007e062461881db16090c8e744838d00120e1c1f0900b0bc2187c31183228bc33a24004838d070e0f848058755072251b4a94951b06470e4c1c686d505321b5c026838704d225f41918e4e8b7b1d543a982db2b560ce40208407036a496403e8338880f0e341c383e111090ce602683391c5a38ec1758e16867348e417482ed1c31044e2f98112831301342038e2b1c16094472941138dae1a5204fc7550ea61804b6240559c0a113473e40099c9e015474487570eaa15a41c685630ea615b404f81890226011419c85fd05264e9434a86c10da616f40368009014606e42d684f90e26461494345bd9c1a013474180011cfe25147224339813e044c19c806f00da39141c9838d00d20a5c0c4849d171e256413b8e128673027c08980450ad20e34a5a80a28227027c0c4805502260ce473f9661172d0ce6026849d052600041258e0c82273a2402a809f02260ce424ecf5f1d010ce620d804d1cfe000470280310672216a203c04d080e16f471b4407849a092c70743398fc21af419c8e4503ea3b8c300894a8673016cb684113831201343ab87550ea617f414986950d361b0436996631cfe00047028e0d1d0639140898279120506260268393070e099c1498a22813f015473f849d1d1201343ab8753000239ac01e85f106723a0c30486c7013e101c0c491a9111e120c8dc91e10d3617840ff85fb0996502c7424407809a000419c8e83013e39acb5e96ab0896381403781b9080e494c4a84407809a00042f8803d0eae1d543a987e723c61bdc74285fb0e221a6c2658406813f1b1c02680011cd600f41c983870482099c42d87e523c2201444781892d7a5aac2258e05007e01bc0dc8615013e3914082827905710ce6735804d00021d5c3a986d30d6a3814225869304821a64a68957f090609cc742920310621af444383388d27112c369804d000200f43ab875328f6216c24187e1117e1a4c35e82730bf6221c4a5ce8506731cd419c46b5915a1d5c1c687530d761ad42e3943b234a1a4c958824109065af4a3d48ad809a0e4c2b783870ac61d4c24f94548d6b22b435a8015007e0e442b68119015e58f404f48ad80d21ad230ac015007e0e442b681f5001201b4456917902664ec224ece6b1d02185424e860b0c1e0ce674383391c89185602a8e7e893b158c2b7849d009a0e4c1c382690c2a5af4b55844b1c0a01bc0dc894b09122546706803f0145252e7af8b988c2b013400085dd8d9217a401e824d22d9015600a8e890eae1d5402a81f50c46176c323945b258e17dc36a8e4f1cd600543aa875703ea176c2ee83391d023a1474386e51d06013400081eb07da) (ReplayFast.packedGroup 6 0x1cac4d5895c9293257c4bd82a912ad24664af81db123124ae4af897b0552260c4ab49058a8a16ca475c94913e224aa471ca370619236e47c893b11e20e744718a0f03c6236c4859343120a23ac4d8c35522b126ae38f908093274cd44ee497f869e0b0cb0749278d12599a47cc8f9124e079eab6810503ce508a4b6c3b7149925ae1e48a3692cf1c747b54923876a52aa471c0130042259c49188e2929b16044a0c14312a123e62c689410f0223e2493c9271299259e0fb81f3129a238c1db8266929b07dc0f983b104ce0c324a0c927020a1d4c0fb81f9141a25041ca81cd1e15250608285a300420e04afa94bc92771d4c51549299eca07147ea4927820a004c01080dd124728cc06f491f8c6e563247fc1b106dd23a64d8815b1325239eaf9829887f7168c0e9415b82b617642e7872903ea07e41fd834d2aad0fee1fd81db268625321fdc3fb03b64d0c4a043fb877e0e740fb81f303b645649c688cf228e4db4208866103be4d0c49388db227a4bcc48f82a11245056e0ad835512b90c3e2c489d682b70efc0ad938d13964bfc517415b91ae20b44679147077e076c1ce83db07f627440ad858913ae1c7c494415b83be076c2e385d90e2223fc0ad931d1275056e97983d30822259c0f981f726da198489e88e90b4617542e785c70026008435f86db02b60e040e9830f24ee162c072945d02450c3e0d595090625056e208896703e607e4187815b13750fee1ce83bf11ae20b41ed85a3119e451c0ef81db0bb2173c39483d30baa171c0fa81f903e6239c4b681d307020f444de897f0b12162c38888ff0d7e0c3c4d589db07f6056c4b549db94a226ac51c8a490d5a147c893430f802607e40f9802126da10444b38661062a0c3cb3381b32c9125fe2d181d3070225fc4ebc54124ed26f64a6892326da0a843309667123d25fe2e38013004a17640fc81f30e2249dc28c931724be25aa4b6c5d90b9e1ca42e3801b004a07cc0bf897f12da49dc2a081ab0e220c4c4ed90b492db42dc2e380130bb216242da85ab0e22423485390b5099e25b24bfc1f7039a07e42ec85cf0e52009400d817f12fe0e5446791470baa473c0d892770b1223fc97986bf2546233c8a3858911fe162c46887a50026008409180e504ca1b6c1d9863312d61d2a47fc913263a23fa4bfc5631cce06c493b48e7919e451c00d802511164a4c0bf88e72cce19849b6897e91cf222c4c380130042239c090811f035e03944ddc58b24ed269e4b7858925f1264e0f189ba929327c40f18948930b451ca03427b850209ec81a498383ea07dc1e88a46921b166c3be4321845a1a8c19048e39306279c47182af1219260e47889f505622612474c8e91306266415789a691d323a44c282a9132523a615082a513e90c361e5830c8d2b1a7c474827b04f23dc2307c4e1092d12761d08397845a0bba186c397061a171c2ec87530e26254c1c383e7093a1e24360860f0ea6276a307c00908721d4c2ea81f503e638ec7248e57049609347088e9b2ca2044c24184991d2a39b430791a8893b0e5c1c383e712a6171c1cb87530baa1e1c34a849c861b0e5c1c383e1061a173c2e38641137a0e5a4e8c71f13a126f61b089d6861b0e5c4de92d3070e1d4c2e785d903f207cc395895d0e3e275c74b830f061a54cc2778e8e93af25742ec85cf0e561c7c1b389191d421e1c0ee8974937b0e5c1c381f903e626f4187831506ce0e5c3a983870ad2004c01283e70f12002438a8156937b0e5c1c383e7001215a43a985c70bb21c4438a8788872f289c1cb49b583c2041a3b1c76304a2093c80847639e3e09347984397872e1d8c4da83ad13b6171c2ec81f30e26254c843824d206526d61f38763872e07dc0fc8763072925ae4de89678dfa26d23b1c3df075a07d40fc895b12fe254c337897b10e225d48bd859b117a07748a2891925f6524c4ae4397a3060eb41cb83df14790e5e1d6839712ce256c4eb80a706ca25fc4ae85870ec622f48a292ff12d5259e52083ad12b625fc4a989671231291e07e8296948329044ba49678272161c37e89211312259a520c1dd123128f651e80a70baa171c0fa81f70bb2256c4bf87130dfa40ec82c90ad0d2a1b4c14c90af04f2255a51ec5cf03ea17640fc895b06a625743948342946f07dc0fc83af072928ce34883b72ccd28ae1e58a278762460a4f8c1dd03b627c2511ca23033206840d18eb09447288c76781971d69288e0cf81951f45286e50d8a23031606547c84a2394363ad40c18ebe943706640d0818f1d59285e0cf818b1fd5284e1d7801303ee07cc010947d2ccd1f5e99a87d72451283e0ed88f0941b168c00d80211116074c1e88102940b07640ef892a93fb162c9b849ed82c2570a4f3c2ad0566264a4e2c727138927867598fb3087e3eb24d5c3d11355249e49386fd1299276e4ad89d78dfa25fa4dec9bd0dfe29224e7c381068126d637d89b4938b0b0cafd49b395ae2a5c54e866d153d19e614e8679052d26be76e8ed6933b0a74abd86928cf701341c98a2304ce1b4c33d4997802e003406f49958796500a4a5c017001a252a4c6c2cd06c60c424c5c41d21d126262d187e6930f0f449484981883a12d233ec23b0cf925f604d812292cb0f4407e81ce92c30e649004959854248a24a8c6ff276d252e2d1819301f207424a2c5f5237910c628d8430927f)))) (q (q (ReplayFast.packedGroup 6 0x24f61f983ef07e22862479c5870b02292a287ca2f10c6143a3fac48b11e6168c38a89e525e6266c1f983f10b021fd44fd801b13ee27ac2cf87cd2a311fd62d1871513ca16041f683f30df64c74461885d09ae147c4f5455190b2135a245c7f50aa224f4ad185a302c21c5452585810916168c1f983ef07e24ed428c8a1994a6167c40e88fa89171fd42a8893d09161e1c2d9854503b2253a49ec3ab0b4624f451585b3276a1e1c524859f0b42293c5148a1894571464512c58707da0fcc98e86fb246d24f62d187152b4605842c38a25143a28a452287870b6615140ec893c944b1c541f793b50a3228fc47d859f145e218a4ecc7872bb915463fa89fb13be16841f683f307e2161c3f588490aa228944ec45518b0e168c2c585ad0e2a14642a889e494530fb41f88a2a8feb26543fa89de944b030c24647f5932a0fbc1f885a1003627dc35084ad0f4e234c8c4871d13d5122e1f683ef07e21fd44fd89d913be122c4fb47f587e60fbc1f88a35172628a451285a10d4212b42c387f497270fb41f783f1225203a42c280c3091a212442885a1095d122e2c1866d0d421684245928d095928d61f683f1147628645158a3497230fcc1f7871d0a2d2e3e3509328921f0fbc1f888fd11e6243c576d59d0d424cfa56bd2150919296e1f983ef0e4e145a52cc8cf2719295e2c387cc94ab250c28f893c94a329249f98a44949b28741d58a4987e60fc42bf8a418fd6557251ec135038528e63e69150946f11f42f04a2b8cda4e6a405c3ed07e61bec2bf92372921137e3dd84de8aa30fb41f983f10df64c4440544df90c628aa26ec4dd0aa2137a519c25b03e5075e34981d6943f0b3450f4a2f87e20fcc3dd4a2b8e3a1432513c35506ae0d4c5984a138b1a1052146d65f0519283e033843b26324c3ca4549838b4625ee34d81d292e30e6cb48495f8af24cbc9dd495d82ee50b40dd80f501f217820fbc68b23590316151822d018a528c0fb495b924e45e24abc0fd05351b3e3679150843b06c419d836c8027004c10e491d80262472442c0131109252e009894a8127004c04947e580261f9200ac0130029240e00989028bbf004c2ef48f5802623d24a9c01327991ad600986b48d63004c358469b80261a6a0c9c01303251a4e00986928c2b004c30a4609802618222f0c0130bc1176e00985da8723004c1c8432380260c8a18ec0130639081e009820680db004c0364029802600a248cc25d04151c8e0318722922752c42b595808993164c26448f98af214e42cc8e3e91c70f148a948df883a43ca2ecc1090a950c362a0896e82b71bf4842401b8b464aaa009c01312be0c342d1801b12a60e6c0ad875311f2237c4c18957045a4aac4bd85d9230624641da934312b62574ae4897082b70c34009815b12bd006e009895f061a006c0ad430d9226004e186824100260f2c72788e2941b08b41434a058af24d6c9a649f9a92227d645e9145278527c61ac89b693d30f444d549e78b2610524f1c6df0ca61b822a7c71d271a14b42a749dd84061b0a4edc07923852746024927293970124a3b49c18eca4cc24dec5d10d2d24fe0d7893e934b18149084999808a117c0dc88c0932716040a184da92d700348ee49498af21bf445991a692770d94396492b89da193a493c011001a05fa490c04311810cbe19b832f02652476067831d0bc256da485d02b094122ae0da84e90e5108761e68233052e08743a983b7115656fc18e48ab876e1d4c1e6823305aa22aa146c28d1e5123ee2cf95ee84bb013412e48f18b0a2482475c1431a7d23a601d8fe491cf110c76e480786a25a52147c04d051d1f7e02d80828e570f1c48e4701876a3a32346c5930d191a062f896a28cf717d494c41e78716079a178c4930e010a062fc82f084ab0e8412a4253874e094a13ec28104f91756a9d94d48b9f0f34b08437d8b3e4c2a13fc37506f907e6026953c83ef0ea4a5241f5878209fa0f9c04d2959079e1c98680804b0f1ca4b4021898a13da009c9530026006e2e781f88027006c4a981f500260ebc1d985d50042260c474802503ce056c506934313d205844e080df86a6236a012c8f102b6078c485402191d628144c1815b11e1004eb33868b03ee07cc13380130042037c01289830ba90096009802512ae4c241e4867b12d51a563c395de83eb006c4a981f50e561a5449589568d2b57d42ea41f583ea07dc1c083af11ce17564cc81e302b6269200dc95304e623ec4a4895311f6006c48945cf876e249a2e3c0d92a19006e4a9893b26c2056c2d286c10b8e004c2d185b10b6a16244a988fb13c607cc00d81051276004c01282bf1006201c8f087df03d2060409d81571f2a51fc7d8401b927609cc2ea85cf03ea006c01081030d7e1a5249dc8fb12761e2c0fcc1f703f217644d5493b91f624ec1db83b311d21e340ad89f913ba25d610b917a927723ecb3389270cc21e340ad89f926da22f48a289929227257c0f1897491f70ebcb3388fb079607d447183e70da63a0c13c8e4491f70ebcb33866112761cac489936d117a451447d82ab12f523ee99a88fa8d2b1a547c3827720a5244e5098913055629624d5c7532c0924ae0fa8825142657ca46dc2c32b851cae2ea85c703ee07cc13394832ccd1ade2a292768bb3176449d892b11b5176646d898312ae17542e786b70b9e17644bd86a3079e) (q (ReplayFast.packedGroup 6 0x2e1c3678b13018245a415888bd118a45143fc886d06f645445ba46cf84660ebc1208483079244a4ad181010dea0cc41ca804d00124b44133843909320004a3d8e6a850b03144e68b5710b22a1c5b68285079227645ba94ef16250a164e68b6d0b062a1c5c3866d01864db4462883b27a62dd2062c9cd16ae216414288fd150e2c9c5b683cb13b22c4c0628b74850b2734543885916ae2c9c5c389fb0556168c89480e9078a1a8c36786a3078a4ed438a851916fa4c7437d88bd118645143fe885d2766455c3bc82850aaa2d1c38d821113261cac59d46cf96c218dc3678b7493f72c9c5438b6d225203a44ef49f78c6e1d3a4f8c3c9075e08cc9a886f493d704e409d8d2c93bf1a8c33682ab22921b341bb83732299275623884a293a70f4434583b3046608148c894c325a2036c30494f3133927360ec8a86939319b42c186aba7a6212441d9145118a4cb48a844d787fa135a1ddc3bb194d185e35587770c2e12b242cc9ad13910b8e42c82e293932a1c0ec8b84938f16645ba49c3a28e4e024d6c1e1150d26a66408ced205a379a4d1c2ad2c41263e5d982a3173925de37e89f092d70b34a97494fa7fe088403b933292870f444c381d302e21a4a14fc0cb053d24c61e78983015e4a42496d2e728652456356933c920f4c7c8c593ba91fb162ca4a44df825a01dc0bf43f38c6e44e21f8c60104e107260e481e10af60fcc1f8943909be245446793bb120e27342e288fc922b137c0e481dd1285137e0e4857b0a4a137a31ec63d0dc107260e48976921f0f444b280fd0b8a08cc0ba956a92031c7c8b248f39016075225bc0e9096d219e11688e290b31e9c4699334906f1664903481da93e202c0c981ce901703e407a80288a1f0f4434981ce87df03e4a1343ed8e3a2072194c06f232e48ba0e4c3ed03920fbc2c083290a3a26a428743298b3e28bc43183ed03920ca4ad181610a1e296c29089c7268624c21f7c80b07da07241f783f10b02243c5178853146212bc25680e90d3e1ab44d183c923ae4c22405c3ed03920ca43c2880b0392160441b480b9016282a41bc51f09bd202e4798a5287db0724405832907e60fbc4ea89eb0a3a0fb4496859f2686270c1e1872714550fb640589eb0392160409d83ed0652275428e83f309b221641f983f10b3e1faa40ec35b0e990726405832907e60fbc480859f0e3a07244ea898f0a52161c28689fb2362234400d89f72312277a227c6370e910726480871d0b3e25ac19495a302c220745c8858710ce46c441b88d1256614640e48995142a253c4d6844f122926b69799025135907262c395a307da39e40e481c70a8206ac5258a1d1e223ebc24c93f4920325ac5108a3f0b16275c40589eb12862654529858703b22404483496b8b0a25ac4c749a982c2568a4c7c80b065227544f5852909bd25ae4b585a32b46058440e896f147d20761f983f10b3e20745c844df87e60fbc1f8859f09bd25ae28c85852b4605842878a3f1202150448381d91285143e2cf850e92034bcc47ec9a3131e28c2479c535144916be2c687850b5d202e479858b12d626a41df8901149e076c4a1801b24ee23f44058a528a1f0fcc1f7850e91e726a447983bf120228824b5c9a9077e25ac4808a3089bb1bfc26e480b8a6a202a4d4c32911e627fc2d193b50a32296450549a18bc200a420784f6933f53d4467499b809645724b5c5a107de0fc45764937a57247742df800d057524062948a2891e7168c479893712dd23ce2d1893711e625ac522893d1496160c0ef890125e62684516898f87e60fc44cd493d8b1a24f24b5c9372d9625ac4058a5914a525ae4c785a311e60ca429a8a11003628544b5915f2922271c45e914525fe280a4c7c329140e14a451f496b8a6a14dc498493d8f0216ba227c3ed07de020422749378a3223cc1f683f307e2296452789370afa202c52993611462263c2d080cb15ad24de28c88fd1499243e2d08a3091fb14642a08a59147d23ce0ef86c107a623f40ed858525e6243c1de88f30b4624dc8af89c914620fcc1f8859f0f9a4c12479c3f307e223ca487c3f307e2267c1df88f38b4228e2245c96b08250ca624588f30652163435b8a48865323cc1948a3091e723cc360848b07a6243c3c585b30a322962487c5a30e2a122c2c686b714322962479c8f30916168c4878715147628b4405851f146123ce487832991e6168ca5d848b07de0fc41df85a1127a26b499a86ad11a2234c46b88190f4e20b425b80e92522222c1e7816113a61c7c1aa832706520dd413b83da927b23cc2d187152976168424583bf07e60fc449e8a57271924f64d196c7147d243e2c688f30b4652ec93b801b1352146452783c5145123f647e85a1121d23ce528893d11e6295252cc3bf14512956b65891494a3122c28c8545149b0efc5148a4983b6250a514c3f307de28a251ac71d145755849c64a298e3a4e342cf9560927b23cc49e4a198a5a2952479c1df09151fd63dd8a5889171fd44ca848b11e6245449ec5a30e2a2404512851f120d23ce47985a10b3e28c2479c7f5132a44a407485a3297624f428c93b50b661e1c50c83ab11e528661f88a18927b168c3fa87152976568c0b08995127928664d68a3b0d5a27961e2932891e71c5447983f307e21fac52688bd14a124f647983f307e224f451289a1145a266e99a85a10f99) (ReplayFast.packedGroup 6 0xe7c3eb49598736256271bc31d023d38d69f98e31a3a64dca717c3c50d5a38b6500877c95bb1c7c5a04aa795ba1a8c5534e2b9c5632ec1588c209c570aac1518c5a9c531a8c6cd447f86aa2c6a11ec47f047930b61599243055a30b2713c3a3255d2a8e1e18aa29c4b42948904e218d422a9a20cc04508312a8e1e28aa29c330164a4e82689c2f3edc7da87431f3d385620584689c2716649b942d5878e0b52174c2e92d4d1cf639e8743223527460088a528ed308cc1d789d08cff1da433f92e49c231a2c9404e0f83e6099a706c6a11645382e2ae93029c130e3c09981889c0711b423385f724552eee1ab835b1775379e43f84f3082927468d689d104d1375eadd826c9b6f0114b394d3f84660ebc9c391ac9a4316fc7b64d11a506344488186c72219344636286c9220933de96f826a999315e42bb8b7093c71b7c4f186be98c309b42ff8266986311342238ed8982b1194022846c9813157ca53400b83da018c0054bcd829656025d5c2b3054e2eda5cbc599172711cc2574b91a47e09aa4f4c23313d12e3e022887e956f1ce488f4a6194c229ac09c8ab696c311b423385f708312bb6b0f8a6495af0d74b0e4a5b854e0acc59546598cb2296605b8480944f296c5138a5894b7289c1ae8359165d29665a0835b19ed295e9528d110df6342a52ac3571799294e16c85cb269129463509372949f1bec26d4a4da842513c74890b894970efc1e2968083af0f440eb4a49a776350a522d3bb1ad528de3449180945b0e2ca9d8188944b525c34487830c0e0e2c13480a7060a569250ad3bb0e3e0d4c98b49dfa66a2b224ecc71f24fa4eea4e6c3b1203526b622784c30f0a26b24dec5c31379247eb1d95631709226635d906c8987113c50a858d0b464aa454381df150e273450a85a31132276451f84c3268636a46a38d97123e360a4ecc9cd03be27646cb4899942a113c54389cd03be4d0c9b085a31b52351c6cb89d9147e360c31b871f113246524eccda92686351c6c6847307862e3c71a80e9130e32da4e6c1df03b22d5a4d4c6090db913567a78f3d09aa3c3a26fc4df052d244ea6f94b112263bdc51b49a38a6231da4c7c00312da0edc34391810092274c8e042e18fee0e641de822d05c25822480d43d0d2d1bae375876e90971a3c33f806c889f305422789cd150e26b44d4884b131e0f24480887106ca24ec4ff8115022e168c47e94b501c63aa2480ca87089e26a4518484b9202077c62b884b145a365a3e3c71f1a8d130e3e384c29203268c48049a9935a113c4e68a87144a0ebc80d89df13fe045408b83c913b20ebc37a93f90466406c39685a32252568ca8494b501fe06a4754819301b6012c4d484fb14523c1a4efc9ad089e2894543869513bd28ee38f8d76944b28942c38a3b135a08cc22789cd150e4d0c4c3884b1a8e365c08a8d8d25fe233c411914727a645ec33094eb1a19226644c8be094772a1c2278be1054e2eca518cb9d0562304a501c1e118fe0a8c67549ff8e3e2f4a4efcbb30556304a476c59b11d9240661482a718ad1f1e15682b11b51130e62b82b31901113e0ad8c14881b548446842858b861f1a0adca3b135a056c47e89de82b727344d6815b0b4624041428a3b139a0f248c28a290d3a41ba0adca8702b6038c34c8a3113fe27ec796415b935a28ec14289cd1cf24d0c1d7823327f226a42068d771a6e1c7c0ad440d939a26b451d8285075e08cc9fc89a92b461bd40d483c90b4652d4a848e79225203fc0c99343150e113c20684c293534b5cad244c394521a7476490850222280c4e48c02889f191c83890670e7641a2142c9ad14760a1447e89ad050a273451d8a870b4644a49a180e9098626a451f844f120315049da444f920222f446191450ffa1e945228ce3140e331437d8535089d29168ab8a0d1895240698e916918ed130e4e689ad14760a142d18a3f0012568c0b0934322520f2c1d78a49098628a420888bd102a29146768d771a6e0f1448044c3a686168c2c594bd016e02d42618570948b28a420888bd102a29146538c95140e463a524c5a3147e162c89483cb06ce29242a091612aca53fa524c3af079652f405b80b52a4e0e52522cc0917a64c748c59156947f15149da4285850a277e4d68a3b0f0e273454383cb2bbe197ca0080e313fe28a434e8f68850b304c4d68a3b0796273473c912901d24d0c2d18a872a9a53a41868a290d3a104445e9145050a030c4ef8a071ecd0a161428cd094772a1c0ef8a3a9097168c1e8934303aa074c6a380ff0326365c97f88cf228e10448bd931d0de234346cf8541109528ee4e689ad268639e46a3871f20e128c66408dd729de379a517c3ab0b0e19b4a7293f2945b53bc6c6448d87fe12324d6c9ad182128ae0a781be94531bf437d8d2c942b2854512c1df150d28864149145143b4cd46f24a19881612821ddc3bd0775206e40d9358942b2a1c0f08da68f3b1e744104a1192be329a505c71f1895281e38f96c294071c7c6ad49ff8186030463449fb8cda19bc63449cd93f627345c449fb950e077c06248998566304a16ac75505a9206e44c881a8f3f4cd46f341c983921e7a40dc1c9103520860e4882090b307249a5479583921e523cec1c90f391e660e487988e571c7c6b2440d881a13ea367c0e902c2222a142d1571ab5031642c8a87139a2d5c062828511fa))) (q (ReplayFast.packedGroup 6 0x4f4223fc59d2509087610b8a5115fa1e1c053834d0b6614641e595a30d2a4bcc00d949507ce278c2c483ad0c66087423f8b2116d911fe581855b149e11fc38e92ed0e9d156e5bd8b8916322e0c2ad8b3e968b4e043704b218e3a447a1fbc71d07ed2c2e2be871d2625297e2c687850b61294610b8afd0b4644a4979899501d229445b78b87171a2de45958583078a1ab499a885516c929465818af514be0eac5284b038b3e16845ba4a51a7e6585c45e885114a12b7638e8adc94bf38345bd89e51659293e5898b7d27ee2cea520c4bb149d209e25d8a40842f085c57846cf8f2e4e3210bc21703be297223fc58327aa469c58242178d9e2bf410b92f316420ef42d1847f16d61c544b78b6d16be14642cf871d271a234446991b10f4e2da425bc41d0d5a23ec28681610ab212dc445447f80362dc49798b21104e524213ec22d054250a210bcafd0d9e085c9b0827d14be168c4b78715077e11fc74b8b7508e61ab499480e92522222c09083cf124e4b3223fc5a30e2a25bc28c83bf0b060e7c979871d271a233c46888d3228e1e943d387610cc22c0c5858b2308fe2c7c3a795011ce12c2e2d1871515ee1ab47388af29607168c1e783ef2522074c07a817b0d362bbe18e90a10245297e2d1871525e62cb45c48b67077a4e3446987a716f61ab4738427d95fa1b3c10b827d14be3a5c5be96c716e9297e1df938d119e451ca488af884fb4bcc9b08b2d17060ef45bd8b8908e616747b242178d9e2bf400d92f3042e2c0c596867326da22f48a283bf271a3a5a10bc01b0b46297c13e82170d5a4cd446788d3228e1e9c9b6949116221c545898e711615085e10b93d484fb0ef41ce8b190b421ab499a822d0542238c46988d701d21ffc4169291050625641e7827d1699297e5878a5f16f52b7638f8b4694bf19cc9ea80cb29522312367caf515fa1b3c52f8a6516b62d4c17186a10b422c744c380e926e61e9c469884d0985297e3678afd25e62c745ad86a3078a2d4c35d933d01d24a441e78add1ecd1b3e57e8aef1eda2d1436783d114bd1b3e1df86cf0d423da25a2c2a9077a1a8c14386cf079e298c1718b448d9f4a44074933d1ed10dde3969080850f0d548ab88d7105a234c3ff88d110321c7ca4c837706ea0a1c367832695df2bf42d192f315de2cac2c283bf16f21ab499a88d30f4e2e1c5b2c5a108e61fd47388b810e2a2d92577cafd25e63e1c575839d1d32235c416949906aa2bba74cd59d1d313e1e97983cf252203a47c38b23077e4c527c3c3cf252203a435183bd267a2bda7bec7c511d53dd60ef8a6a9d9f1674a0c4a7383be29ca465d38d11963b3a7b8c6f127253dbe5388b1729de2de27b6c1df14e13da60ef8a689ecf1cb488b448d8afa11cc2464f658afa1fd271ecf651c7a2d6a7b2c2a9054a2c227b0c3d11cd53d7e09a93229ce316742398e709e7f168499a927b04e9156e97b84bb0ab53cc6a9581ca84eb1c7c1a98edd058609d258dcb1b0e4e2c9a796c71d164d3c7e38e8b889e270c741354ea19d424ae2788d6450dde1b823fac4bb0fe93c3eaf488289dc71c742cf902510d24f4276ec3a305dd3b5e26f89aa9d9f147cae64ec9859a0c5275fc3b7082a563cad242fd85fa569275dc3b70d1e17d420a4eb5a18643dc2248eea862f476c18b96249d4320147504eb18c6e2bca4d7cedb217626ba756cb5502862cc2750c62725c60a6a74fc46f0c42119a23fc47f1639297e58e81df14bd296e74f8b1d14b6297a74fc2a90556299274dc2a915e138363518e0c9d33455c5a24a51a2522c8c07485a114a1279623989e49d2f2e149798b269d2b5a845c644258e422522211c423084a1e72749c5910e1e565a748c6a11d1f1c747264e73a60a058c7394e8d99624cd46c44e89847200a2742c0472cf539fe0b1872722dd30b611c8e58951f30b4547428984d20a2420a4955876652aa3d1c3b3046625543d14e7d871e0e141884e7b83a60f3c55e4e77878e173c4b14e7590f221ec8a29147260a2a4c9ea8ac49ce71c9c9de4e6f8e3a3cca195c4730d420cac8c44e6d879608cc735c0fd2ae22592733c96501e2255c1c2833724d13996a6186088d672594a5d856901fa0f4491d91c913e201dc35993489cc7472418e83b7233a175a72fc3fd08cd3976621888318a5396e2fe86012d3518ee359863a9cb3047c090803f01c9123e1d380cb0ce2123a3fdc0cb08e61bf4970448f891e1fec9ed4827917a451499a8b68891f15dc4218827091d395e3c495de9ca7078452e46078f060ec4303868904da491c1344e5183c229ca496d3d50ce6032c4964e4f8a72169a726c59b14021dda4f1c9e30dc1392e1e296149c930e2ca4b4821a3c620824f1d44513c539169698c9084f7391413d8f7304f23dba32ec65d0901391eb3b811a8c7718ec36f465d8cba0e52722d06d208e09dc7be4de7809e379a4e8c00d13a124561e2891493b30f0c4ec495b835a256a48cc5ff123138ae01d926a985b38ac0828c2c941b0a945064a378bca07fa4c1c3cf130527161e189c491d30edc51b415b8eb2056a194c4550651022603480888bdb17b44744e0f8dea08cc1e483af1c1d066e28d819a938b058c4e2499d87a2267236cc1810db1390e07488e29c830edc34484149c7f19b4b064237846a08dc2404e3d85422c5a71dc0cb152938e609d8d0a8faf) (q (ReplayFast.packedGroup 6 0x18d440c91b10f4a545447d874d25761fc438247759eaa02344ab43e58d760f94332c2c7173e2ed43ba8bd48b9b0b1c5da8bfb13ca30121f2c0ed04aa0f2c1d88753059a52ac1b08e9307ca38342e68593299a128c1b082cd078e035c932959502ae264400c833884ab03b412a83b124d219941b647f7abb22d22332c25512ca03f433283ef0f5b05ec47a811e84ab09545cf4775854a1c7c1bb432196522d245bb822d06410956076866507622bf45e394fd176a0a941ad8bb5182208b41e293b30a5a233c72186f104aa19844f346658b9a03f44b286650cd752e472c46658b9a03f407683b10ea630b473b45cd973e2ed4a7e93b3119e1fdc2008bfa894b392c46740ed81da2f8a200c3a727f90f566d08b591b4e173425d8e7286eb168443343218b423b7216ec52d1c850b1e35195e6858b0dd43d640ed81da305a13fc5a10d5a45143fe943f032103b60768b9e82d7076c58a40ed83b60abc1ce80ed297616540b583bf04fe235c41694e107b509feace8e6284131dd410484a482d725940b094bb0b2a03f41e9839d285a2e145bb83bf22a2234446b91b1105a0f6c16280fd285a3a52076c0ed073a538415793c7105245147389145055e0c84ace8d6681db0e7407683cf02d60d8c4b5416ba2be1654a1680e902d60f54163827f276633aa163c8d311ae1ffc4168a51141a325a13fc3591d3105ae15793c710521ff40b58a0d19d503b61e9829f0b260abc1ce8b29079e0fbc1de822d29fa1a8c35d8b77170a10049d988e30582233c46888d311ae03a407691b10ffe20b40ea81cf05060f6c2b3816102f608441a688f50686471413f82c58f22213ca088b7e84ff1fdc4a382af167a0b1c162827f16160b7406386610cca19ac25284230eea407a79fc54308121d9a798c8eb27422da24fbc52913ed3a66a8c8c969d2f1284251840f08fa00a2042c43901093a561ac8b3c9ce3567466e4b7186c62dc242ac8551ce10bd674a80b504a60a7c3448e9705e90a2640782890f6d3a5e2c886891d7e0e3c1c58235103a03549e242f585b60dfc17a497f901a25fa17ad4c50732550ca7e93c1119e234446b87d1101e206441682f507b635bc13a8ce4851308ac1444e95816a0a7c74a825285eb050c37f92f5264a0bd274ac2db076e1a241f7915f02ee50b41e7855d01ea3904ad2838f05c250bc48ec91d278a2072721c71d262e4092170d26d044a0d2a129c25305c237f271fc0fd024137f61e880fd185a39aa6bdcc11180a262c5f8482b902e20643db88d104561dfc34f80f085c302d42e28253976a2e7c12982e1105628861aa82a1073a45645108958905734041da80cb045a0a841ce8585077a2dac1a68d67266a233c3e887f710561eda5b5c9591052451499a8d6690570b0479842e184a60b84626834f05860e641de950f105248a479f8c7285c3094c17047018d5a0df22c1c5e103790b861cc835912b220a48a293352bd5094e1de80b50b0a094c1708c3d0e0231e48af859518fe31cc23987f485c308b415082e106c63a62170c5830d5a349a129cb9f0b0a0ef4150822d0196094c170882b12b12c0e1e7952e85c30a841ce87d105c2072a4cfc2a107320d6474a429f853e2fea2c1d15f285a1654721429f816a0a7c2c18dad1b5e0eac9f988bd228a5524b0b8cb90b8a369c9828d488b070a7c3c780b516062dac70085830b8a243c6fe8d7b1bb6267c9824b6b921e1a646ed8b6b0b0638fc45e91452b3a41fc1578c7296d7321c15793cf1bd92c0e60b829f0f1e2c0c2c1866d1c7e22f48a2959d19ba0aa45b588bf20fd2c0e5868cf2853f2f8c05a829f182d1f3625d87cd2af10a7e14f8b031d2e0d341ac94e11d332dc45e34e9794120e7474ad15918210a7e14f8c1696e30f3c4b5429f853e0e745b84e639bca359c39393c096e32dc42e294e096e32dc41df83db105245142e294fd2a864f02706c76529a52dc61578b9e853f28243c88b7129c20a7a5b8d15f285a165407486bb16e2579c8414cf181d24c52586c6bb16d50a7e1ce83bf161a20a48a2959d19ba20ac3fb8829228a0efc35187792a2219c414f4b71877e0aa435188e3267a08b46394b6f863a046a5b5c6a30552420a5b4c3a32ba52d9e1d192f50dfe33c25b2cda716bf4bd49c788ea9643023c0144b0d92e20f6c1548c2a96170e643fb87b705ba566a581c96507a203f40b881751cc5299e4bf91ab25e90a261db82888f571c849bc87ab12ff050c4bf4a5186b225c20a3c147029a00a24bfc6ff12fd28261548bb484df0c4c3b2826e842f032c62c40b595fa085c10e80b49387270c46740c586a64cea05ac0b5018a1624a4a40c5816a03145b68b6b2b461a544ca8161161a2dc41d48a2e818b02d41e98a09018a1a545278a6b16e653bc5884a4f8756568c0b08a2f8b3e1c749e891b3263d28264ca844f1706568c0b0857d0976167c78f93d110c61eec2398b7a93c711cc3568b0a816b265422789e316de299c5b883ab0796168c89495a32a7603a42cf871d16d21a8494f918922822c344678661075e451c3b4927f22f652f40268b35016a52aca5c49e3932a278c5388b8d0b060eac06191291ede2de41718b2b0ed21984afe876093c726544f1844f141228bc57b4a098e3a4dbc45e8a0914d1278e227859f225203a478f8b7b1d2a1d3e8c4885526e5156e2cf871d281e) (ReplayFast.packedGroup 6 0x238c3bf421d82820604ae3879102ca36b465c86a30d760dc4859416583b6050601283b702821a240b280d9043a051c57e421d828200940b285c70d1245f402891c1000505960128141076e2894012821d121e00940a08165219e08d465c8d8f1b420f146cc85a113c6369a11ac025028208740b28689076e094ca708147019e035407681931c821cb4aa194fd278223443d286f10e9a146411a81c1060e06f211ac519013608646bd414784d609b4101838b046a064c0e981cf0aca03e40a38e0884a705945b8821c82cb009410e890f17c600940a0868904a6059411a838b071e0a7c1b4837f043a0edca4f881d04fa003418e425397c600940a0829f06d20dfc34483b704fa02f41298bc684fb09ac136902b04561cb4aa19111211a3cec82d848907ae347c13e8cd2853f087401281410d120a7c0b2838f071608d41f7891c853f009410e81410d120edc0bb915f07de1574720942f2b4a0e3c1c582e084a70bd46ae8a671ba505e60bc8173063905061298141004a09fe34880d904d6000c81483e90245050601282532bbe094c10e954d04a608740a08025121e03540678193266603a40f4c5cd182d05962c88ebe828300941db8253043a406c0a08025076e094c10e901b07a60414a128963069a07a43ed8215182e53f439695430d76041416383770eee3d8c46888d310321e9c13f82c729fa334c66e8ca9192e33ac05f93730586570c0b280ee84ff0f145ea8275178d094e0128379053d090e3c180a71c92181a0a0c233079234fc4d5801113a20b648ce882481db064c2af855d03a607441c480f910161ad4099402581da0504b478243004a076c62c4025848603b401283b50282555437886872b1e164cb4782531b42369c1d3813b0b02167c9ec84a910be11c43ec93230945094e0ed8243804a03b41da81412aaa1bc4343958f2d1e094c62c8c79077e16041218c7e84a7009407683b502825554383870d0de21a1cac7968f04a636845ac85810e0211d4525827e84a703b40a08025076a55543868707059211d438083bf01da00941da81412aaa1bc4343958f07aa094a23ac0fd07a225943048121286e02540c9425399ca094c67543d58736009407681410d0e563c15083d51ade26c46f843d5804a05040768687077e0ed4aaa86f10b02090c5108d7485930efc01283b5028203b4aaa86f10d0e563c5bf858104862e1213fc2431b4d095606b812284a71604121c59f0a3e12ec9c687f5119e11c43e284d72cad050607695cb028231640ed814118d60094076821d0486094c62c42438f064f720a2c59f1cfd050607695cb0486363c0a08145004a213c6d083a7027609543ec96131b4d051612180ed004a05040a28d490e3e0f0c0c094e30e5a369c2cf852d2bc6058c982854f07aa0b0446886330e1e563c3b8881923621b4c2ed95150a2a084420d8630828b090c0128753076a52ac6c78da71b32051465c80fd185905162cf802501da09cc1e289e31b42563c33b8657295e047a0a0c243004a0ed410e87011a921c7c1e195491b1e16141d38217020a1dec46787d1039607a43ee81450f6e05046d34145845608b47b08cb8828347a409a89ef076a0b6c16082c9028236840a2870f2b1e00ac9fd831482831c7c1e1877b11a246c42c294110fea05040b284750f31090e0ed8025076a0874129870104860d5413f8dfd19a509fe1df839b045a0a844ac882904fe3732380c2cd285a05dc1f7836301ea051c193d589037509f66ea8d5d0e0237320b5c3a1045a1c02012cb9f178e03b4ae5802506fe09f46a482c307420f0caa4871f02d632e44b2816110560c9a0b5c71f2a920f0c0b5427d804a0dfc3828bd50fee2ed20b5ce4b119e5492012c27d004a0604076817707de0c840b585910ff9219eb3b886691c71c746d3486781ca1784a85481781ee50da3d5c383139d0c861698149272109f601280ed04fa1e0c1d880a72d1e525c984901b069a0ee45e3832119a632a467280cb05862d9a190c22d07422f541618191101a2da4605427d978e09f41bf83211b4235241618f311b4d0c86012827d06fe0c840768bd505861eac343881719ca25944f68df0902f299c05e93ad29762ed23d5c18104a6374c3d58dd4864309f41bf87f716d509f601283211a1e1714a168c971a4e53f4074827c8643009419085c5197233946758351877e2532190c025030203b48af83210d0e4eb405e899f06a10c8640b8da10642363a40bc253054225846ea435196ca3682190c21716c9090e6a482531ab905ae5f1825317f5009607695cb004a05ac62c4025804a219c687402586422d6409c802506d6352438f83c305860d443968da720b627141218816864300940ed83208fef0e8478789588643538c190896502c21fda3fec6870f59090e1d0880f04861eda012c0ed004a1ff45f1486783b62cf23fec1db15f91fc61508bb48f5b23d474b4665879e0fbc3d681ce84ab085c2c281ca81db305c0768665076249a41a6825520364fe4382cbd507ca1c7c1e1870511a22064193816112c91c169828c1086ef1aec16383768ccb03b412a870506ca1aec332470581da0ec431ac3cb07c10f965e382c317a90b2e51e81ca84ab03b41d8875904aa0b6c1f2827324d252ec4b292d3069a16540b08afd17aa301460895430786220c29695e31ce6153c46882cb0976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36a2471ce5d18b522ce47a811c85ef0b6c27382f70eeb03f4313c835024111ae0f18c4e829b053404c81c2871f165c47180fa86bf0d7c046846a85ef03dcb26423b83a627144e340fb83c658da07bca9905b6139c53192d312ca03f449394b9075a49a4090952322f2396407b81dd01f503de28c80f72c7503ee16d8a9909ce298c969859b2976159c07d95cb12ca249c1d6926901fa52e409091791cb20f240b0948904761c74735834d26120e3ca5882f70da658c414d86f1042210345a688b3160d10362069304871f1c7439685a50a9243fa11dcb13168e2e241d392fb120e233c5be9147270252c207dc2db1532139c53192d3079239ac11d8965297615742b280fd075a4c2493485a50c4e1dd43c480fb071e07743968afb0e3a2a844768b4a871f58ec17c958f13a2240207dc38f124e52e42a4854d0e1e563c48c831502965224b6780fb1c8d2a8683c91230d8e3932531ca9925a6077453181e114d9298e47681e114c52a7605d80fa95330eb416d836724d2139a533c71f033529460f088ed14f528f60f08a9e944b078454c8a9311062a72459c8b32cf91e5e3cb92fa94430f0c98a49e5a28e27940f09169158528661aa874c9413315428d8c56934714944d14a0180e255f24f7c1e1150920d64b2817502e2171407e83d1012a18222f6c5ed106a38aa4f4c2af14f927960f08ac4935f5a3c23a40f7898a2f3205dc23901ee11f406880ba81f70504090812301f623d217bd40905ed239e76d89af2176239c77249d18812119217bc58f05ee0c0c48c9023244213f24e7d1d90349126624c811e938f073c0e9929b275927169d6804b1c1526a6044958a92af0f44ab881ce913f0ab45d0470d808658fa31ec6c9174108161e88233040a0ecc73281548c7716942a4963b22550e4631d83910c7a26a233ec71b03351826744956a8a173fd428590d6864703f4191878c89bf153444f41e780f6079c14d438f871e137a191c3b50d0e555438687070c1219f414d86db0c460c8a313c0fd07a201ec4ab81e7852e46748cd862703cd26861e2938d11aa210c2cb85250af6169a4cfc40f09f9264604a8b2092f722140e045998b3238ba4b5c1dd16d9253e1a681ba929b03644be85d6928f048c48ec11f121701a405148a38d7e1874370484b812a00a2413c1dd16ad15d62bc857519d10fae1da83ea89cf212c413881d09ce078c42588a3191a242c64c95cb193615e464a8525079623b4645891786ca05dc80d936907060ce2485c1e309ce212c4518c950e3a149464886a10af63932471ca012609228eaa688a2916323b4a438e4c91472dc442fcc9d0af620ac65b482789ce078c425882703c22a82413d54d104d212e27381dd15d520ae29288ec904f078455245cb8b9656ba40dc59b0af6206a273c4e70af6166c5e2881b1781207604780f90241206e2928e2e8ffb030c0608c348eef0aac1518c3e8c4b559c930407380e6509a273c1e309ce1894aa687768fef1494b2a47db8d5a38a23bbcb710e5a2f743ed87c70b4a1fdc2bd8b710eee149499a88d51086363438089151b0603a473447f788ea1f763c6911e8f8f1c743e347db97c21c740cd8bde8fb323d409147778b3638bc4768d428ee3245c9828d4a8bb70a942ed462589ce55342bd84c3204a235442185250b36169a1abc3572771139e2bd862503ba139a280c4730a01139e2cc933511aa210c27385a68a0350e428084ac8e0b163ca58840929be15ac7af84fc8e031664727415f8d76057a35ac5990b4d19de2b795588c534c145a0462583ba2bda303c5251d1d176e2cd86a30ce2228a2ebc0d90d1659942e345cd8e3a28ea288c0f9101623d450c44d78b2e271a0a3c0d907661a2c0a344a9807e4a6a23ac3b50e1e568442743d78f1a564a1eac64d10350de606c868b1216171a1bbd4710e310d065a48727170906462c383a1019609649ea88bd118e06443d493e485fb1bf43a688af116221848a3851085eb163c4d042e18fca0c8447a42598ce6032c12c93d485b34ab410442c982e6578213fc66129ed09b61e7897a83f315fc41341e982ca3ba20ebced3032a3e920b2cc311d69054e775964708823b820a0c097012200a2012c025028209fc1364141804a0edc3a98165028208cc07880fd07a227a4a6185d7052e53cc06a831d0c5201dc42581d705fa1574b38414182ca050401283b704da0f2cae583e10d764b4c5ea831f02a6253c0f4870f2b1e07e418a838f059e099c06a880b0e5a1c7c5da908120a209dc7c241e9929e0c7c35d82c903d206047cc81990a92413a164c1811f3a06642a4907682a700941db826d07960f840b292d30ea64d74164958f0296054c12f880b0236522499941e9976a09dc0f442c997aa30141e185a1176a2fec60589e3182105160a2829f90d255e2136c26d028109f619c834084db076c5f142538c4a01b210ecbe31412305a0b2c02502ca0874acf823301e203f44f48965233a004cad6421d82ca572c5da8bc7182e2fec0a094fd27660e8c46787d1027216140e580bd283a17320b2c21d02ca050468782531a92201c6d34253804a03f40094235846e15c210ec025043a1a240a081812b8e059465c8d0f1b1e36641d181390b0a0f142d086ad046a072c05e826b1b4e07ec38e89e30efe36844678591101e575c72042358d5a16841e287cf228a) (ReplayFast.packedGroup 6 0xd4c3808e430a4611aa29dc0f7018e0824273853b078a25e448688cf17a6392c5ce453b81ee031c10484e70a7615ec5eb85970a4a008a29dd305119e15ec7258ba1260a233c7258b9b0a4a165c35288e48a3703dc06382090a36572c0f1885e8a471bc4382451b81ee031c1048bb3018e03dc104857b0a36328c65596c305e9146e07b80c7041215ec3938bb70a4a22c217ac525051508262c794bb12ca20d405d82f50ace05d40b88193035623d4207820900a50bd6a5d8965017615940ba817105e913662cb8ce90aea083a212d3350657261446742f981ee2a4455a8ab3106e2aea165caa70d5a1a8455542c19c5e311a111c3b12585066e1b28222818f031c16589ee818f0b2c0f080c70af60be416080f7065627340cd432b8af60b2c1608a5085f30b040f181e101ee2a545588ac70b364bdc3e8887b0b4d0bde29284248597031c2bd80f705ee078c1658d9f1ba234b463b82f90a320cac67183c5045a176c0c88df32b9637d2195cd2d106a259407e85c502c205c46b6811b0586496c0e1834d13b10be66ef859b106e38bc2d38df519c621e4ae585c5228a37cc4418d6c8597078c17b80c70af60be416585250eea139c1958c6f19b20f14116848f03223784ae58de28657165c71785a7184e21e443d9207228a2144674832b2b96339a165c0f71a1631540658d9508ea14642918d8101360b2c65a891502d603a4a168d4485970e8c4b285c502c2351416193052b86233c1a687d1059511d62cb8e2f0b4e32d443c85c5228a596217cc5251b921dd42cc8cce85ef031c2bd859b05ee0be4298847488ef4f5c45e44758eea11d42d3887b0fa24bdc6388e2f185111d66688e2f1b950be607b84e70b8a33fc29888ec85ef166c17c82f68863335cae58cd4868b3584ae58d5e85f3146c17c42f78eea139a122d42d01d2363465b89151b2d031e2bd81e1048a031c2928a868583078428d8a86818f09144f780c703c2091407b82c105ee066e54384bb079610c41b2817720360e0c1a2871b08ea050c2de819b15bd11d60cd8ab4886312ec21881430b7a2b7c5338ac488632abc5338ab485ef078c0f080f715622b440a182f70b790b060f181e101ee164cb47868715620b0455289df0a760bde25d84c285830f445438ac914ce58dc0bb823a818f078412280c715c22a1c7488ada85171a8472640c78906091414581e1150e03dc0f085970b4e21ec8a382f709761f144c987030df2281451e87d125ea031c4888ae70286136443c8851228a50e498282c1285a03a456f819b0d42260423b92250e4a208217bcabb157245a454842c190f2451443d89e514490a2e122828b0762406c1228a508517078c0f084c308622b22122c24505820bdc27385dd051611d431d8df512be35b231dc63b12be358c99793348c7731f46f1816b1ae510961a9842488eb166c31d851b08e918ee1e284a5269a22f48a293350e561dea252cd79093a320a23ac143097616f423a8c751ad61294522462986ca258a2eec59b05820bdc27385932d1e27342ee86292766008c46789a31c962f42314cc7b1bc235c40b58df28bbb14c42cd83c50bba25e471645dd897611d429d93b3260a35a229dc143119e1f443e2943925ea136423880bd275111d699a8f7d119d0be62d38f7d10f50b0617b84e705820be4674828b12be32921c8c6a122d20d2e9c588bc85f30b0417b84e707460a2c1a5851b05f10d2e6778907194d0be60a184bb05f216f467042f9828612ec53385bd19590b0617b968f139a0b04652882b19c50b0629882c105a6299c39388b119bd0b4e65596c311610b0650388b119d90a2e17b824987960d9480d83832a5d091617b824509ce078c5d480f7049231546ca8da5266a233c8a38a572cf909260f18143051636741248d9685174cd44679147269a2f9a124c51b0bb9091617b81e309ce0e8c2cd82450d0e09248af83ef02ee15949d68e0b017a23d41fe82d3026604d4b1781cb0f9e1f4c8a2885d05160f1499a8fdd0ef50a2e65a95cd196d0926122868709ce164c124828b1886314c62b8a6718a90a2e1459335119e1f447258d4705f24bd425d80bd13aa50e2145cd431b2e392ca964249993a32d46598a67196d09162cd84e7048a50b40bb83cf01d209241e287db0efa233c46988d50ffe210c1c8822d2c12283414582c11b52366c6d182110cfa0d2a1c8ca090b4d092665a8cb3086232da122c4e7048a166c12488cf11a61f443ff82f925ea02f408f80e90722314c5048e2e8723392c5068d4a85f331547258d448493166c3b893b30f3d09161d18c9d184232d46598cbb14960b0c3508883119e234c3e887b7114e4bd412482450d9903de2bd80f685ef20d44b280fd02ea05c445940f781ee0be417b963285f30be417b81dd09ae03dc0f1882716a22d4c5848525019611cc38e85a7106e066c43d8b5d16aa208c99b958e8647077426b887910f6451442881e3104e2d6c5a8832b16a50be616d82f709ce03dc2d280fd08ea199439683230c761c241c8854d05f2238c895447585b60bdc27385a501ee03f44b280bb08ea1a6c08e854d05f21e44323912503ba078c5ad8637169d047606b8097023911d617b85a501ee166c3c8863b08ea078c31485a70a7614945ab463b8e5a18ec471c1e30f8d18a643c887b228a451c471890103ba18a2480cdab1d16)) (q (ReplayFast.packedGroup 6 0x243c01140e18b2213e46f384f4804703840a385390b3600a4b49857b02be16640118c0682bf14e447682d281c3051c29c859b0af600a40f1834501c2057c47c8cb30046366a070c0290a720d142cd80e10a72166c2bd834f03c6123c1228d4b00463272122c59b0af614e42d3887910a24514a1682450bd203a420e8b92828f00a448780290b8e090cb498431068a18a40a380e90c2e18ec4af8d4f122a354231dcdb3122a36e230bccc519960bdc64f45c7886211d60f1857b0b3632bc6bf87f71c5d10c6014890f00520d1416d837908ea078c360857b0b8e5a4c31480e90c2e10c46e7895f1ab110c629c88f90b3210c230bc59b0af6185c2bd85390b4e21e443d9145228e45ec5224629875e0f2c1f0933302ea05c40d68b6e8c2f23e4380887910a22e5c20e891519dd171e2cd857b0fee169c43c887b228a451c8bd85e91c5e32f223ac5a500521374487847489bb25344d7837888eb00a41a281e30af6572c2cd85c72c4e169c43c887b228a1f1474684dd1b2a11d46cf44dd828613722e3c1e32b96166c1d182db00521a242bd85910fee39042d386f10e1621e443d887d228a21443e887a51d1a17a42e380e9285a185c05e80d5019e072c0c98135039e0e24a4f831d0c52023c4a746298f8e1d3230bc11b04d6025410645e9996640946cb45c7972e55047094583996a365448a8d8a89bb0ffc26e45778a86160a247c5770a7223b20a3c5c7028e123a2eec5bf0b824a522edd37f119d1036393840c804f147c01345798b1e3a5a2bac58f0f5909661d482588a4715fc520450f8b3e39ca280c6c114b513062bb86b4893b167ca0841658a320592247c3792c31108e2e28b708803332405a43a189ce325a1cbc7530cfd0e3e2d08616869f15ec0f1815f0052243c658859b1b224ecc46a88431b121ad42928d8c82bf078c1a78db11b3a00a448785a50f1e057a1a7d68900510d1648784e6851b0a340004321874233a41cb8d7285f35a3c3c18e5b04e10b96172900f049e3c72172d02f1eae41d2170c97b03850b7e09088850245088e1d493d5263e34720e4c543037905ce0b98320826f032c54940ada5ee53b42004029826e00a41e580ad135a46fc2274137805202b426140c785860d3cae140ad839200a407b80ad0af604dc06381e10b2e00a4292820f11da2a7c54981ef8f06088a09bc0ad005207840f740c783c22a42056c029018e07242cb857b074e078409b83cb05be525c17080cb0a4a1c7410785a71c9a244443c887b1cea451442887d1104650b49c681cb15be03a405642e18b2e083c56c42df89ce567c29282f8826f07841d380c7005203dc11782df019615ec2cb802903c623bc292871d0b4e39341c7887910f650b48a288510fa2208c074938d03962b24056c37b027e04dc23986a7172e039ca199439015a17a4260842285bf078c563422f83c2078c55840c783c2031a0f7c1e31529031e07b80c7005207242bd81ef2d1e165c117820f2d1e0f2c2c785970a4a23b42d38ac510f205dc8af9145064215948128aad0a1e066c9b4814f081e18b493684fc845f163c2cb84e710562aec2928aaf2d2e05dc8af86f10642143c2b2814f133d07be11780290af6165c07b81ef1562083c568422f845e0722160c543122508be34380290af614941c78177079e08ea0f7c57b0b2e0efc497938c839307bc1e585a50c5207842bd852300522b040e48ac283df15ec01481e303c22b2456781c98a4a3a420c8cffd21fe141487040638a1e05240df4029818e03dc170802900c607bc0f1822f09ce07246ad8c4b14220f140c8422f8b8a356c67f8c4b0ff635920f7c0290af2165c3ba820f09cd0646116819080530b8406380630052078c3ba81ef0393072412241ef9af2356c6a38c4b194e572c1e285db1aed00a603182e1018e165c0f1857b0eea07bca1683ef02ee072407a83210bc200a404a81bd0a32169c43c91452cfe4e320f7c4e70af6165c0f7871d0a4a08bc16f8e2f1ad6572c160848f1ad10b7e6518cad0516572c655422f8746292c6218c9d271a032c11688cf0f6e1f440e582e505be390a0f7cd41068a1c74292828b1ab10726a1683ef02ee0d9407a832110962572031c2e10a4615ec2cd83c303c61dd427382c30aea12741a9871f27763b7428088cf11a2234c46a81610fa220643d3884326660c940748063039230a448a8c70839307bc1d180cb045e08b40e581c919b62114380889b172d1276634849d19a115d662b849d196d148e2bd882a8a030d4c16189d888d7165c28044258ce24f4a170c0c701ee082427382d908d60b84508895f084a3592170c0c701ee0b64235820909ce0b8428dc32b2049129638e913685c3257c5d342d98b1e457ca1683ef02ee159c07a82e106420b6401485e1012a57fa235c0f7018e0824273846b0a36148c2cd84a48a47031c07b820908d6146c273872d0af6148c6b585250b3114ee04d8f3e8a4715ec1e2859705861c9c98288cf11a22354b048819108631d413a87010a4a41e42a18c628a37139c6568ce10af60d4c38f93bb11a223543d288430e02332c04d84090a8611bc31993c919dd11ae07b80c70412139c28d853b2b96166c23581e31a8e127462b446b818e14ec2cd86872b9603dc10484e703c60f143e3877b119e2354421846b1036350a235c7d10af60e8c7258c530a4a) (q (ReplayFast.packedGroup 6 0x382c4cd93ac88eb106c71290a521521cfc897441b8de2219485291230e8a42aa0f4d15111ae20b44b8416583d205948728eb48803100400994ca8803004c5668a9b05422aa21fcc3f9181e1bf45e143f98df61bfc5e5434b80262f8a195c72d05ef1e34784811721110a2e6958d23281a34ca143c5a3128508be00980f71bf235f428f859f26a900a63c9802884530e7c4fc915906aa33f2107c2a9050d07de28f92350a45078ea9c875e83c30d4caf441dd822e3c1a0a3c9bd08b5041e00989b881f7004c5ea40f78026550a073c6a30d5a37ba014c013020e2b32011cd990027078c0ee8147004600a400980fb03c203dc07380fd167619944af841a83c300a401181dd045103ee01181dd09ce03ec0a3832b164d03ee0ee80e70053008c0ee8e528047169401482f7051608cc07d83af2dd24fe49be83c912ae03fc0118e1103ee09a406d902b0326382c0e9402380520a2c11980fb2dd2255c0f08023150e051c1d5857b0ed219843b088bd118e45144219305157e2b0429284c081f70a2c01183d1005208cc0f08a870af61494107822f07f223b407d420f804607845438597028e15ec107428b83c2008c0148a87028e0a2c1d7901b09ce2a8cada42f78052051c3ac85a505ee57b41a542f780520a2c1d784e703c2008c54381470eb216943c492c305ed0a2e0f08023150e051c273851b1549051e0a3828b03ba039c57d422981ce08a2145c1dd1ca258cc1e5949703ba0784538857b150e29b438e828b14d1051e0f0802300522a1c2bd814708024df4b7484750f0620ac562447583c2008c543857b08ea20ac561447583c2008c543857b0e3a149414588ed15811006014823303c2008c543857b15a20d2c474898f12da57c402486070d3e26721a5c02303c22b2456786a108e9051e0f080230052123c0a395df0f062a320a3c02303c22a1c200834b028d123e011964c88eb07840118a87028f15ec30340f78026051c07b43a58fb60e92235c23307661e8c4ee826687f30ecca55817706c60fe4b6c953e88632594a5d856913e239b220dc02301ce2d1a031ca2b00c510062bd86071c422aaa1d2ccbb0d4232ca195c32b266a2dd21a5c6ad154d0bde17b8a7a868b0db405343238186314217ac3832cf10b4e75681391c7107268ee92c900ea073a0bcc5590959057e348917c81cf15ec292871d01ce008c57f828b15ed039e0ee80e6828f036470740e78046004c07381472d1e15ec27386b3297603f44b280f7160a15942ae81210cca249c59f8b3707522cbc9828a67119e2ce43e8914708221d84378866111221c1496641478026008c27380fd023e072406c80f681cf039c0a3801305b60de4011857b297603f44b2855d0ace047c3328161124e576c05e871d00020e942cb8525280e0bf446382e727bd051e0739407117a4514812802315d5039e073802300265a3c58040e78046051c07382db002616943c6824302be03f4332817884870f14ada414785b6004c01186870b260de412189a102be03f4a5d8121023e159c332803f2bb61cb438e8a2706d60004888824d20b5039e0f18b5c8027039c0a382d300461694009896501fa0f243c4896326fa4c244df866a8027008c4b280fd0792004c335896500460f242d2896301fa004c1d894bb0ad230b42e742d3828e039ca5d8595004607742bd8229064624920a3c0e7004615ec0ee82d315f615ec0a342d383ba2cac5938b231e5a0bd2121c1e3161108a60f18b5682f30dac513871d2b25039e07381792b3e008c0ee86b301ee08a459f8b35166e24b4582422980461acc4b280fd0cd6008cacf86b30486399c34f8228848707745898b75171224b44b5422983ba008c1148af50046090c1a593d4848707742008f1f0a4a3932114c1dd09ae10041078b188393078c5984179804607740f18af0802708cc0098ed682bf078c58e413f81f24ccc035812081cf039cae5802309ce15ec0ee84d7027e051c5ba89751711051e29283c503ba135c2d38879228a38bc803877a827f0774596820f164d039e011857b03ba078c5a888270b362c745a986ad1c5e4cd446788d30f4e11aa011c029121e139c011802901ce5a4c0a38bb3078a1aec2cd872d12f22434468881913fe2f4c13a90808047149401480e72d26051c2bd8023078a0f0c16940238e3a00a407396930746051c011809b0af604149c688cf11a21f443d28121024602f406a80cf039604fc09a80bd0e5a149401483af03021aec0c981bd0376150c1a6815f0e9a4ffc37882ed0796074c2ae841504c640248188ec30452404a0a3c029068a00a407380230136048409180cf01aa036405e8147032600a4b4983af01d2008c04d857b079603e42cd83e10aee0d340af817903921bfc2988a151c5e35920e4cdd1122a377a0bcca1119dd057e2cd857b0a4a2d7c26c871d1c5e25246f140e780520d1401480230136048c06c80e70241051e01483450052008c04d81230b4a1374090824301cf03a401480cf01aa02f40f180230136057c0c981470f9e1f543e8914510a220ec43d8e8d01ce29220afc0bd03c6026c0148179028e1f3c3ea87d1228a214441d887b1d1a17a4073c4c1172e039c28c841b1cbd051e1d1857b25ea072c2c181350391008e014890f0052057cb498023028e1aec4b4872d069f445c122c71d13fd057e23a80238052) (ReplayFast.packedGroup 6 0x31aa2f4c01318b1173e0098c848b8f004c4b945a780262bf22d2c0131821166e0098bb48b33004c5cf4597802630622c9c013181516460098bfa8b07004c60b457b80262a222bbc01317e115a60098dec8aa7004c6b3453980263012298c01319d514960098cdc8a1b004c65c44f9802637da27ac01316ed139e0098d2689af004c6e244c9802636d225bc01315a50fde0098d1687e7004c66343bb8026317a1cdc3c5262905460a8870f09f10e66350841d0a5208ba1bfc0c31b250d667d68fbb087a3eca190c53f24990b6605781192bc90a8600981db0169088e1118daa8453107486e4223802636bc9798cbd045214641118d870b3e1c7481288d111a636748d887a7096d0a2e86b92c91fe908be2ce877f11a2234c8d887a702f21432114cdab0446361c6ce841d0a521c7486b934121fd088e0098daf0452088c35b8b5c8447004c6ce8daf0b464bcc38a8cbd1b4a160409d8dab0d5a167c1e287f50446232c0a284711b260ff46a6881301ae24c2114c0131b3a36bc2c585891b2636946d582238026120c2cf8daf0b464bcc1118cbd016a0f1435681451a9a0f3c0e981610e3a4c6c9e84223802636bc2d1830d1b4a4d0c6a692f3197a0f042cf89e31b3908563aa875700d9082606080c3173107a61c0902683c31e34844810f1f1106a6009801b1b4e004c0f08d49004a343c1e181a883c3004c0128d0f0b8a32e41e281a9802656d46d7411b8026544202bd2f31999009ea8c9151260a328a00dc0130516009c00d80251a6a37fc1ac917b117a232440a882d12b233ac2e289651aea03dc423401b804e0a2c02b801b26864bcc08d835907761aec4bc84d703d213d208dc3bb0a71015e979934300ae0c3c1ac83bb073615a41508959105207846bc85531ad9015e97993430776168c67f8c951a720d541508587136e0c3451440278026009c012828b07360904082878d04120d6411182730b8a259407e94bb106a03dc396817102ea3e2408d85650aba3c2485b88f500ae06c40d4912b1fb614a428f802f010e1ebc10a80ef0152071c43395f9045e078c6b7422380261fc44b04209802600941208d3b077e4e344fc86cf11ae34bc68f882d05b208241bf89590741009e1458223004e0abc4b04027a6860c3c4b083bf05424bcc2cf80272b6a339c00d832084474d0c39692f312960a2c11486c10732088c2c686b723ba139a111d2f304461e2c4c44399851608a49a1872d25e6252c2a085890d6e47742924229a5e64d0c1cd830f0732006c1f9822913f20a8464943998736340c1cc8c9884470efc1cd822307e7326c6828399854226c2111d5b304450de64fa917a80eb01d478d428b87e60de41458013077e0e641fb8dff26864bcc6bc820f19dd0fde009839906b21b043c583bf22f6161c45e8977228a0aa4ace8de526864bcc32f85688733004c1ac83990d820efc38e8961271a0aa446788d1228e1e941fb84c9190e243c67944c98b3e009c3c592f30cbe33a21fbc6fd0eba1b243a5428b80260fcc1bc86c10f160a2c61e890f161a0e82145c3f306f20efc145934325e614c2145c6c10f160efc2cf83f71312197c14543f7877e4e34467914713f24dbc4c4865f1a390de61f9837907b6004c1fb8dff18fe45ec45e9145121e287467543f780260efcada8c1887b7004c5e3437987e60f6c1fb8379073a34e42d192f3061a32546928d2d27ce4cd21bcc5a3061a0de462089f918710de62d1830d077e167c1bc828b13f22f0a1fbc78b1a7a34dc4fc865f1a610f6e1f983db06b20fdc64185872686168c9798c4b061a4cec2b443f7877e167c4b0938d004e234440c93430b464bcc1868c2704ea31221edd343121e168c39683f7099249dc4b7857306b215a41ed8de9267635922b4cce319de418465344c98a3215041ac84c91bd2336c6b28587267513262d083db19c6281ca0a43db8b420d641cc83bf266a233c46888d7228e2064416917b07b609d46bc43f7a6860d641df859f12c24e3401388cf11a2451c40c83f70ae616248d38d7304ea33a21fbc59f0e3a252c35b927723ba14642a093eb2ab61bf41fb8de287e71304264801307e600942c685690a8215dc1df894b2686243c35b91dd0e5a1494298c53119fd14961df871d271a234446b87a5105a14944c58d07191e0e74a4c4577802600942c685690a8234dc38e8d291a6e252c9a186b723ba1cb44c58d188ad3004c012858d077e252c9a1890f0d6e477439684e70a7333fc69b8531841e3252273c6bb077e1c749c688d123621e9427385250d4243c420e8cf9041e323a292cd1319f6146e1aa89f689cf34a46988d19260e340a26ec31d02450fce00980250b1a4d0c48786b709ba146c29284e70a4a16344bc83f309e914961cc8d7719da37cc0f0897e8a370d641df871d0b3e25849c6802711a220643d2851b19ce09d46b8451b93ee0aa466144f5877e35941078cda87e718dc1ac83bf0732454446788d3114e0fcc3658ca70cc20b0c14444e7877e35541078cc489af1cb451d8369216113262648c3b002600942c683bf0e3a167c9c688d12362137461c84bb0a3e143461b841d0d6e30ca264c4c10026009426e934325e6132426b44dd802600942c689d689b31024a58876509e9135e1df8c811896083c61444c98b3e25840138c7b0552309a260c01300360092247c6870992)))) (q (q (ReplayFast.packedGroup 6 0xdb448c96310de20b14351872d0c262bea162c2c5078a390c2d089ff27d50b167218de91bbe0b146b2425b87960ebcad1912901f20f8435b83312a06168c2d695df091a03d42408229063a240c0bd917506da013496889c1062908a6091814108be45d445692d08193577c97986c10d76123489480f501d22654ad180270b1616ac064809b0112050404b80b502f61cb412d82291a421254a2d85b6845309ac926822884b71a8c4598dcb0d4a22cc5fc42298ba614dc296839b1bbd0326aef85ab0b16158c1e583af07c2123489480f92b464bcc091831d01aa240c096817102f60e543b3836d0cae096cb399326815b59145c840578d821a6435d897900ae37d46ec8c83015a34e202bc9fb2265009e0f88229091a4bcc36086bb132a568c01389bb0a32015c1cc8cef198a25e4064863725a6441464a919f0dfa44521ccc71d097a462466588cf228e45a49b6917b184619841cc8c8e80af338466d8cc10c6e015c8b4936d22f630943308c910733036481492d312b6048a02bc71d097d009e0f88229091a265489480e92b46009c97980b50732108402b8cdb19821c749b7852d0c6e12fe45e88c3228a1e94982874919461bf472244218d821084668897926de11cc2d0939488431b042ce84bd197e25a433683ab228221321cccce1199633bc38e84bf19ad08a628d92f303e244a407483990842136c11486a10b423344718931c89b74bcc28744218a3610840f883992b46058401392f30276136a28dd2f30452338a210d2f30842143e1148cda89b7156c59344218d420e642bf89bb0a3207c489480e9263a1bec45e88c310a2217426d85590aaa12ca1ccc1f1132a4bcc6778229845207c44ca95a302c24bcc1ab822903e21084ad1422983e226542cf912901d2568c01392f319b233a41d586a104520f0c652817b073238d46674399a5e6265467491291376152c28889c3109908a697981f1132a33a466c912901d2009c8a89315119e333c8a389bb22d24db42a58c270cc20364250845f024507c601392f303e208a459281db196908a60138229091a4bcc1df81db164e2c8c1cc8b1e897f1a8442a918884534bcc2468caf196e1b0435d83a5196608a41cc83b9039112f636086a10d764b24114448d8b461c520f8c1f1091a4bcc01381db164d123624681f1004e4bcc0ed8b22891b07c42d1848d0842074a246c1db079e4bcc36086bb004e1a8458d8f6683e307c42d183cf03a64bcc65b8cb30843058420fc71d093a21a48c441f1a5e632740138b1d0a6e32dc25d850e804f4bcc36086bb03e24d0c2d18027147e107c6518cc119b64c1439388cf11a2451c3d2931d13ee33841aa89951965107e35080c98e5a281c88b4027804e4bcc02b8cd10d424bcc9a18ca103e255e446788d1228e46c49838cbf0d6e163498e8cd6804f07c49a192f30afa009c65185a108e6329c25d80c9149628e2064d343194e568c4ca81610ab632b2013d2f30192336c97980c903e2107c65983c326861c9c01388cf11a2451c3d28f4119c2163435b851b1981107ead1899502c2336c1abc55b19c103261e180c906ae33c489440c988e6168435083c303e215f4ace88cf228e3d043e681f125e633bc2c686b7019233121abc6a103e24bcc65b84730b4215f43e641f1a5e607c41ab841f19b24bcc0f88357083e4d0c65283c30732338a20fc94b26864bcc2a091dd0e5a107c6518ca72d86262a20fc6370d821aec20f8cdb0e3e14a43239122883f18dc360871f0d42191c896435783e24bcc2d1830d198507c69a192f30b461b0451f87150d6e15146678ca50b1a16cc1e1878b225203a498a8cd881930e741ff84730b0a5b24424848d272e032405f86630cd2454435085a1119e234c3dd81f10f4e12f425f84ad083e10843ce42fd8b3e1c7429682fc858b1c7c1e186fb06ae4e7416288ae85c3046417043998e3a0e62470d4b10ace1c521f6c52d07d920863b782150ae11fd62df95748ce306cc9af466b93664fd43fa866b0ce220823adc78726111d463a8875a91ab160c2c880fb144214e22e7c2ab0546173a088c1111e99232e3968ed483bb03dc39688650d3a077484248c99dde062c7fd48b38a5a23820ebc1d7033e065c75b48b18e3a26b244dc87d0af522461a58599055e160a43cc5f70bfa1b8235cc3b3072a1ae44ee80d510f121f60ef834a90f758a49634879870654c2435d65d2c55089604782248683118402288408027004c1a0431f80260c7a163c013058d0f9600983e4843b004c10e47f180261fc2012c013004902d600980b4842f004c10b4867802621aa432c0132bf1217e0098dda9097004ca5b484780265372421c01329c120de0098b149057004c615482980262ca2413c01319e520860098ae49037004c7004815802637723fdc01315991fde0098dcc8feb004c56a47d5802632a23e9c0131a011f3e0098d568f5b004c6a447a3802636ea3cfc01316fd1e460098da08efb004c6fc4775802631fa3b8c0131bc91da60098dc08ec3004c6d3475f802637fa3abc01316b11d560098dae8e97004c6c747258026361238dc0131b591c260098c3c8e07004c68f470180262cf237cc0131a5d1b360098d0e8d6b004c69d46a780262e12344c013169119fe0098b8a8cfb004c5b1466b80262a6a31dc013189918a60098c868c2f004c63946078026) (q (ReplayFast.packedGroup 6 0x46e1e580250d82198c1de86430c2610c4a5d89650c76185c3ba87090b2a0584350811b05860eac1be832d0456084452346438d8200941e586431056033607e80cd12c9198e13986128c87009472b45d58baa185a309c6c10eb21e2436086bb063e44622eac6130baa154a309c8a50ee117568b488c70f52161c1d585d50a4a4b4c4b285c509ce004c0bd84f502722a740e580cb0fed17563b89169117a4514a8c426f909e1c3c13785b78aa20dba2bec6411d3e191a0a9c1532c8e113422190d8894b12945fe456f8ade068c0c690008adf428c0c78fec8abf157c8b5456186ba29522acc3710aa30ecc764451b862a0b341b7451189da1aba287d2db000513e6275967286430c8402c44db83b60d2a03cd34700f21d9a264c66d0d5512fe10e8df2897b180450944a58d461a84666447b9016222a1f3d3a5082645744f3439b8ac223321c8c01b14ad0dde2c587e7275a159c9d343458ac22232163cecf0aa108fe0ec80b4843b303410e823f0b460f4c1638bf305fb151411442c7877e301c2ce841d0a3e12ec51a423f83b62bfa10ec02509f227e440d41e58756161c37e81e281570d6c17e40138026032436080ab12ca079449392cb1c7e02aa0f2c96501fa0f2c01280cd8f12258c4df83e681571b0401287890d821aec16380132bbe420c1a2859a80270094360878f00260b1c35d911880271b04012878f019209cc1e880fd0736466c8ce801304660a5c33c92e320e602ac360878f0842444c150866d0e9502ae12080c9015a0414360848301b25a744908643043a3e0c8768f5d1dfe0184055802d07220332009c1e5004a1b043c7839b019208fc01284210d82466c8d280fd0f1e25941bb86650d821ccc23d866f20fe44447e782af002604e4366439b8192055436080250f1e0e6c448908288f717a40ed883683cb032436081e5058e11ec1cd423f8d8208fa1cdc6a1073511ee1e880250779079601286c103ca11de1e583bd8f12495a0f2c1e5077910863aa840783b619fa1dec6c10d7600940eb439b80460e660ed84f483cb1b04012878f0192079407e83d1286e2594500812101461ac401f892887233ce43de421d8d9243bc36484451e0107964b296850d8200943c780c9015a38fc0359193014601149d141d78f1e0872064c6c101920794012878903ad0d16152859883af095c053893b10ce075a0f2c0c903ca06a211fc85f0d32444a0f2c0c90d8200943c7842303c9087610e908283cb219c39681d781ee191c89840c98d82075c01382a901921a8c97986bb0c8e41ea0ebd34300ae009c97986c10fb61aec06486470e5a1f1c89640ad83ca2f3c0eb823f015a009a0f2c1e5047f075c02b8bd8845316cc94785ac83cb075c9a181e483af075c1f982290776243c33e843103b61c92114c02509ae1da41c884c884431324107c47722d1075e01284d70d82075c2649335119e451c8b48e570775075e39282a9004a1b043c786a304e656a2064d34300ae009c31b8bd9179e02b61de820e80af44a407a89950796568c01392f30b46015c0e480ad22be260c06482210d46075a110c63717ea0f14ada92d3177d075e97980570d821aec323910481931b0435d864712f2075c8758afb01923bec8fb92d31f9204e45e240c9832a3f2402790d3087e2fba056d2f30d82015c35d8647225203d407c95a30796009c39680ad124e005405186a30192075c7e48efb032a2bea0ebc63717dd032636086470e3a03247818fd30c6e065457940c98e3a44b2056c5a3061a568c89480f5032600ac0b889910d82015c07c92f304420f2c0e486bb132a009c35187d90e5a1b0432380e9020a02b41cd81d6815b1b0432383af063a02b41f081b111ce03220ebc1d720a243c48968f030c3618dc92241d78e3a1caa089d257068903265f48bcf14422faa02bc48d225203d407489952b46009c97985a30d821aec0648399045205ec4c18141022602d434c839b18021a8c1e281d70b620f8c78291330ae6015c0ca8951080d075e013899501920e6436095a3045205ec89480f51306044c05a80e9091a4bcc35d81410736300435180f90796108411f812325a6240c0eb83df06620cec1ca810d1d39075e34c81d7080e0d6c09e8fa688431b042e085c90c82069412d8468822744a407a814101f226542c589890a2223d420587f5093e069423d811308d10e6e1e29315266a233c46991470ffe2834633931d18d908a697986c10d76123489480e92b46058401382291312108439686a5094a12f2114c22907320324246912901d2568c0b080270736108425f83c5262a107c5fb44bf81d212f61e2931517f110866008ee318050e6e89480f50796568c493801501f205fc97986c10d76009c2d1858b0d4604b439683cb0736108433b85d51caa3a741528a0a88430eb41ef8bbb13d63e9a1cdc72d07960e6c8ba8677075a0f7c5dd871d21610e6e396871d1d3908a61cc92f30192123401395a30e5a1b0435d912901d2058411486a515f61c745218ae8873344a407a80f92b4605c40c989910a8a0b163b3825b8096048a114c72d1802300c28f86a3204a1c7446888d3224e46c43ff8545093a283458840c9a5e61b0435d848d225203d407c95a302c226541e580270b460ebc1f0834d01921adc2d683310a32096c06c81230452050404b845f0ade05ec09484a1072a) (ReplayFast.packedGroup 6 0x3f406386650541031e1f9896502c24bcc19b80c687e74bcc0d44337a5e606044b28161066e031e38087570d12031c353433783b61be436642398472048214bc0fd12ca4bcc012878d052e23fc1b780f70e5a20d47348f0922560074964844321e90a5e07e896525e6004c2c183d10b8a199419b8371148e0814616423992ca20d497980250f1a211c11c869b06de03dcac9423992ca03f41e894b904720a5c19b909e877b386ca6483bb88d2293400e41d78af602ec0eb43a783b213d205dc7590e4a553405d857a86fb0ffc00e43258a2a155428942efa56a13f2110c53d0039084625d847e815b1384604401d803a12645ec401d8aee0884056801d0f0e2fca00ec5a3042216c400e85b284af0eb41e585a32a7644a4ad187870eb60f8c26942218442076453f422195e60846108825705de2f3c1618353044215dc4ca95a313da1f32177c2210aee08441e589952b46197ca0087cd02c234542ad8d1a844315dc43882110796168ca8485b284231ac4110878503ea0eec012837d0af6030439682110533038c7a842118d622f3c1108785004a1da498288d11032233c3e2859f0e5a0f2c1dd87590e4a15ec15883c3074e0df43c183b1077a0fdc475835305860bbc72587a3064a08ac1f9868d04220a6445a886720f90ef6110878507960d9c29842218d6208843c386c10e4a161c1d58bcf0ed2078caa683bc84431ac45e787cd0442135c2d195a302c24c1446891b1093a0c346df42218f9a1ac45e783ab0b0e08842d195a302c20f0c0f1855b0f3a1f3c20d830d26c91f3e1868c5c88370d9c1d686f12b4605c41e58e792252168c00494f10c8e064c516841b016e0e542d585412a4d1f3622780ad1b851e769c6855b119e451c8b4830d1b7908863588bcf0b0608841ddc1f507751ac69a185768a635a3c4b144b7aace53fa24cc1df14fe12dc2d180ad09324aac5f944b78a6212da357c3d3020d14c60128498896f077c25b44998aee076c579830f093114967ec8fdb0e6a3f3224ccbf517da27e45f744178ffa51aa206ceb31f5a112c7dd43ed81860304633431f943602d2130c2610e02050c3cf426182720c7a0aac01314dd01de03d808d066e08440b0834d07da0554236840d04c202340aa846d07da0cdc03b80ad0b6649dc2b1841722520f2c1ef849902fe0cc48aa960089330f2c19b807702e20d9c529915527d1105e2d186c104510986046815508da0fb419b821102c20d34130840d8ed210343e742618b4602340aa846d07da0cdc1088161069a49dc2d9896f0b1a4dd4130878709321cb420b90fe8933130c9799468882f147c2068d5284c3370c6de86b11b8d0556046833700ee06b48e7951b04c2569cab4895b082e05549798465002600942c186db093251121f6c08d066e10e44ad815287cb12ec45e88c327563b3a124c6fd22f6230c3d2824910520fb4298424987ca45ec45e91450a4a09243ea4525a5fe14921f2d17b117a4514218938d0a6109d61d795bd0f7217cc35741f5abbe1e744d6954d07b607d411996e912ae03ec07483c32b6a1c942cb86c12bee23520fad5df0f3a26b42cf83cb2a9a0f6c1d183af0b360f14b4980fb07ca1c9c98288cf11a21edc40c83e10e5a0d34ada827503ea1c9495090808f7b03dc3d6cef3022e41c23ced54d004a577c3c4890f2d261b04392858701f61e742cd47a9a70e07a23cec0c507b51e4e4d687250d8226d23c7c6f127d91dd638e8a868e931e1c482434386862f221d4c3c91cd5085e10b874a873f0e7c1d485e88e4b1c942c185972b9621f2399d68f10f91cae3968f508e4b165c38dc0250af502e605c83948e070f4c00d411d823a1c6a37cc7ad100e1d8235fc3cf2956074c0bd8a2c8d631bec28f93ec8d5f514c41241e7939e079a355d1170d8a41c233ec71d141519e60ac810925e119de2e196b28b97172c93643438dfa1bfc6fd42e1a5e6033214ac54512fa026c1708120819b033414a83c9068657144b29321148d19be38493d50e050d6e1ed835b0b4d19a60128596852b4bcc14a46438b1a009214ac295019a0d0e07e83430d6619946164343879a03f49998337148d0a5614a9269070a03c214ac0a7079a49a41c18343052a199432140cd819a160a321d2f30c85198e331866917462ffa334c66f0cda2e62331cbfd174219cc60d4643a4d20ec41d786630c86444438e85a48cc71b4c34c46438b2e166433985908c2f194ca2286be8c27076c552432381820c8a2eac139179115a68709109087a432a29dcae31fb1143634e815914c22b8c7d444c9a116423c21f8ecc88630efc1e2850c877b0fdc37e84d686fb1c7c3e7432d8102169a18fc13b0df10a960ec867e841f076434441d783b2169a08ec013020e1fea05dc6c1020d004e06680250d82004c18f86bb03ad004e00985990176243c08dc1db0b4d02ee066834a8027033407e811b12ca004c1528023041e1eb4196874b0176047434d420f841e046a152c0fd0236076c8b488bd228a567427a8771285a4c142a9411b819a00943aa86c10f26046c586882682370094066875512ca15a4009875f02c2107c3be811b121e05d429d86292826205208dc0250841033601285970d82033435d831f023600943c49083054a166a066c37d0796009436080cc86fb046c12085d522d222f48a2888301f50cb62c380cb0991))) (q (ReplayFast.packedGroup 6 0x16cc42792db09de14fc00e8219081317541ac42378afa0592067c2370c86033c0b28ebb004a4d8420486210c8110260678237004a4d842338408846f08dc090446d8c5e188c1dd431d8992007211bc0cf02be00949b086430ea608dc29f880507763aec31f85c908da01c42d180f5039a048c2409175063911b632180cf07763aec01282370a7e4d8431f85c902be1d4c07c85a301ea074c091848107120c74084939088ab191c1dd43f782760fda11bc0cf02be00949b08643076e1d4c4ca85a301ea03e409185b1063a03544c1823708aa0e240e6846d082a098c1cb812b062a11bc1b58545003603241608bc90286368a237c1bb016a289c46e446d8c860edc3a9876504d2180c23685710dd204ac38b8305037602d40a988dc88db15ac24081330616492a22ac025135604b41fd4237871608dc8ba40cf881a033c275845488d300943c280a688ab048c32183b701b21ed220ec01f072d106e1548bad262a2eba206c64324ee0092067c643076e10543258003004a16a409180cf0f6a13841cb440b804a1e142d9416582ca11bc00e4409803a191c0b243ffa0ae1b1c84c43f783b6368a1f9c7c7043a28ea1ebc4bf1b450ea6231864686bb0d745f243a79dde06547df439f9d8e0d6e0ca8f9a865b0bb4000432b898a13f2160c01d081a1fa44f0425990fe12f415d41d7804a075a124c6430b1a075a11dc41d0039083e158859883c3092441340dd827204ec61c409d83c24772011c72d0112008c06386c10e4a1d64227857b041e096478593050202233c8a3809d270226a2011c0c70d821c943ac844f0af60224011801d07a203740fa918524323c2c39680f7013203fc0c981d3047615742b38683093e482c22a923110ca1a7487e90f30a0a401206ec6c10e4a1d64195408981121a1c06e82c10b460cae3c680f70e5a447a160c08909360b0493b80dd049d0b0606e80890d16008c00e824f018e0f442a281c903a50ab6a84836e81bb022434588fd018e3bdc1e882ad007e12a406e801f0c110ab639680f7018e1eb42bd4259841e1c7c3d641e19e36551c8e141dd8f8e0ab433e40898046007406383d103ba078416082590986054c12785a325222384955872d01fe022406e89d30a1a1c743d64259818e0f4437a82588583078406383d106da274c12cc1c9047507860ee80c7050e15ec39680f70e6607843ee80c70af60f440fa87ad035a08ea0f0c0f70e5a031c011801d049e56140fa82c103c1093e063889a83c31a74432911a83bb008c00e80c707a20034205803f01b61d9c705823b124e06c42a18a3f0af61ccc0ee80c72b0a226a0e4d4b9124e0372011c3d10392008c2c5949503c20dba115cf2704563c641268f448457092c127901c840b437c864843d220d07862d1950924ed008e21c8ea100461b043928759018e15ec0f080f70655078601186c10e4a031c2bd81c907a207848c2832d045610e4396854d283e3be20f0c7590af6078407b893b089e085c20e9065022e3b9a0f0c72d0409008e21c8ea10e5a1b0439287590392031c1e881e10af6008c22741e1887207848c280a483c30784102422b8af61c7c10742058eb2113c07b8205042d07863ac81b901ee113c4c582168393078436080c704b208ac0e4857b0e4a226c3ac958503ea113c39680f7042e10748328117022a3b9c2548f4683930f4406381c9045609642d1858b292a49dc73c85410986074c2d881af0f020d6c19b869d11521c7457188de86b7162c2d1822b0b621e0493b83d103a606bc0639495098615041438259087208e490c804b2ade21ec1dd43378f5a0a5e0ef87c6845708ac0e4425988723a82115c15311fa56141ad41c988723a8406381c903c2040421c822b01420114a15422b839207840808439018e53fc253803f09421b5c84f41c983c2040421c86c10456096426487e903910966392875904b21bd40fd422b8b46162c11585b084b3031c2bd9553243108ae0f0810108721b0406381c90fd21324115857b0e4a48643ac878d0dea554a115c781018e113c396871d2139072621c83d1039208aa11cca85151a27e453e422b9d9a53ec847402381ee1cb43c690f5083a077c01141e187a24a440f041fb81ee0f5a0f0c0c703f61b042bd87250eb203dc39681e083f710e475081fb0d82031c1e891290af65a3c8c28725089e03dc3968217083a3de40879064842f154c0f284e683f710e406381fb225215ecb47844f1d4203dc39683a7040b10e42a6898a83f7031c1e881fb252215ea0fdc3d125221dca0a9c5612c6903f656b8aec81e311b40a9801c819b21e442040c7a5e6004c4b28161018e033407b872d0e4a03c471f88350a9243fc293891f075628bc3cf40f181fa0484078834d25e6004c06380cd0e4a03f42c180f70d660f440ea856512ca20d4a4494b912b63964ac084090a321e3c70f40f1a5e6031c06683d107c20e141d440c781fa189c07e8965018e249c11c40c7a5e6004c2c180c7040a009407e83d103aa165433280b5042e07ec0ed82230e9617a49ea8259117a08ac1bd9145279603c210bc0fd0cca02d40ed92f30026160c07e8665016a031c1028297004a088c3b0874b0bd2085c4238336842f4bcc01282230026160c07e86650e96031c10285e90ce60e7c2c38217026a46640e5433786261bc4478819927dd031e979834b07e6) (q (ReplayFast.packedGroup 6 0x168c1e881d32686080c90c81ad10e207721afc1b1035e21c439684c30e3a3aa2134c10501c6168c1e881d304d206bc90c4269850e0414071811524323d2404c8442840704140719343022a1caa0a6c1df020a0dfc08e850d17ca041426185a307a2074c143898701fe221c08a810f05622f745ca859d046611ac1d982032a3e012c06d826917b619842c293d308e621244289373095e1a7c11d91a30a8a0d7c0a6450d977a0414261811d0b4604545af830d17be0acc60644fd910210aa0adc57b02b61e4a27bc00d108113be0dc81af10d5139e10c88050241139611d832483e307c40ef8a9683e30a8430381f117fa13041878c6d18ce27e463441f189ca076c05a860711ae20b40f88355268631120f8c3d3073a52640f844e5ab3a319226bc6b70191135609d81f686eb1ab41ba44d3a0462d0ca37881283ef07dc98f44c990860d2a25fc0250842076c1f78587105213d405a93350bb615d225ed10120ce43dc36490f9289a43fc39a886f21f912d6051878a8963220422442538dce094a254c6a1045d129e00580bb035a568a21cc1511515106e7a18f490a0a3c5a124d0df2192105487e413388324322054c15117c9002e0d981b9035a02ec09985a303a60f441dc888b01d24d0c25494ff147e002c054841b03be2a2c38a893d15062a345428a7b26025242054c00b03be12a40d680bb111606cc0dc81330b4653fc51f93430b46074c1dc834d06d2092438a80a88493168c12485ac81532a045468a850b0a27ca005c1b3037206b405d81330b46074c1e8888b00d2129c25494ff020602a451f9273268652cc1c58381096a07a41338439060a002c258837f97ca29f41558ba8801728fc38a893d120a4934369800b17be135408a837f154a2b2437d81c50d5a3f42005c4bd1e423cac78a8f0d00163c9225ec1c51f3512d625481ad0176222c0d981b90266168ca7f8a3f24e64d0c0e983d107020e240348a7709621c5449e8369096a0c5495f92bd27f6177225ac64925d2027426187c70cea0aa42828fe68963074c1e8920d074a3e740e28f2e895306cc0dc81ad017604cc2d181d307a2559c44544a781764d0c8f941338b46074c1c4888b012a202c2af813288730e2c1c087a8817710e41b2889b08720d941b181a8805302ec0144439894e0da41a584390136023c05d878d01ee1694396853923ba08ec87a44a7835a07d41b3859907b6129c2bd80c109521c9415880f726661cb42048f32895303ec0f285a4894f00942cb858706ce0f6c37e81f50b3203ecb3e88bd228a4c142d2443987a6226a043c439010d126e21c863888ff10e42dc446988724892215c4390855112621c9262884f10e4213401d88920072225c44b0039111e223801c889b14d400e44458a560072221c5290039110628e801c887f111400e443d8886007221dc4410039107621f801c883310f400e4415887600721ffc44d00390e5e1e2839684b3147c12c439387fe425211ac39304691036330866a86ff0dfc1e6431f88ba0c7a204c11909510fde0d5851083e307c400943f5a55600921e6c22315a102ee01280ba868317dc1a0405780ae004a013c02700250ede1249670872f16744f1419b879a066a1b9c1af1155085610a895286b30864b458164865b12d42ab84b0857b1fc42cc42b9935a130c8dd844e84ef19d428285031fcd017e12685eb04ee0ae44018801057a1af402f431f816a150437742a99fc219d4283906484df08cc1d783c90729098e32e85708103020400e425987ea148c37d857f06e621749c1420d803a14a4b46420587764ac436f415f8e5a11d20abc7c92a4505260e18a23016903860de831e819f1aec1d287c7224d028e06780a30136032407040a3818e00949b086bb0292028c070840d0a7e007432380270c6e057a0a4c02501461e142349403109e055a051c025132a10340708025019e4d841db87530291006600880190145057e882906905520e920a8c637003905262a5809708c6031c35d815f0b4605240a883fe82bf168c0a4909502a3054c35f8888829308141b840e182be038405a840d0a320524378802526c205420abc3c706d9054601280c7132a0d740ed8da91c8632ea070c40d019e057c07081491b6e00949b0809b0372007410c864708d24d0c12c4149804a190c93b8643076e105432580e102be033c01285a9029201040da81572cda10720a4c025076e190c32585a901c2033c0af816f26c21d4c0a480970a8a02d41fb835d02a23e84102c6bf06dd054605a835d07ee05420a4c149004a0edc32180e1019e057c20a868f083205bc9b0801d041a06e410c820506b2096450f8bc92b820cb212cc72d07e615a2106c0b5041a098c48e80432c62547a106c35d0baa05461b88fa0829300940679361075103860af80e104de00949b0840d0a7e191a070c15f019e190c01283b7061a026c2a08095011e15942d9825901c2054427b870b0eca08340a48f1282bf033c01293af0a1e057a137c025019e4d8432183b70ea602d423f849b082a1a3c206853f0b52007410c8397094e494420480250a7e190c1db84150f0a033c131891d008609ba131c2630b6e0c4a253c2351c3213f21cbc0250b521d4c2728109072e0bc424fc0b7023d126e01286430e1e175493b84998a7e4b6c277801d04320d6223fc025019e4d8432183b70c96) (ReplayFast.packedGroup 6 0x2e5215ecee7089642fa05cc0b90ae10aceac183132c521912158c5eb0be24312155c0012d0600f476c42a785a6056452b8fa88507168c1dd80f10e620a0ca8442a39a960e946d181451b51087610e82998d760e946cd823b21e10a2ea5c892701c907de6e58dc903ee373a144cf03031606548018fd32b325b3a142c12902ad0a0e1908271243a1804b2142758c420c5a137d2550ada048a134c2bd0695099e0ef857b04ce077c2bd81db0e0613d2133c423073109863ab876109aa1e42127c23b088a0c92121d09521161064847420f8dfa0b720fcc1070af5072610781c9004a07e2107c2610b061a243cf870107460b0c37f835305e620348a2888309e907260e48689041e19fa0e4c58303b20722119c69d04c205647e3421f9dea1074871420f8f3e1bec2c3870104c220420e4c0130af5062605a818911fa169a0c4c5a701b6568a0bec3530511036e2d3801501b6015c4ca844e81b7062406d8161002a29a41e585a3132a54ec10f8b0f039222f48a2820f0dea0cc413780090e2a05f2107d025164507264ca8b7b075e161c1e585a32a7644a48d3931d26da2cdc5b986610e2a083c00481c92ace1afa10fc99516f600548b480c1002a0ac44ca8b7b117a23148a287f910da0dec9c641e382a21d420c4c057002905f65bd855b16e5036e00a821f0b4e036c35d81e300ae0ebc0e483c70d4202d42c585a3225205ec0be94db0e2a559c0c482d50ede3a0c2b841e381b602d400a821f0b4e078c3c281c9078e162c02b85a30e2a536ca7484a311ee0a143fa8820839352e41e580570b4652f206dc01503c6169c350821f02c2036c02b85a30e2a08b41198add03921cb47a8811520e108ce89480ff016a168c38a878513064b4c119919b00ea3d548d289a91c2908ce34e83f92229036e11983af0b4e0f2400a86a1016a168c41786f5041e0cc412e839504ce3a0c06d893110e62b7474341e3802a078c05a422d883e29aa0f1c0571312078a10fc44304764b240b0828b0a9a00544ca912901d21a8486e832d10e6464c429905f21c243648a38f1f0d924db20f1c9b50af500561168a8b243e160c00a8b4b170e168c4ca8b8d043e2e0438a84430e3a568c0b0912916f2201411d832510c6451c20890e1067619dc8d0908f0e86436200ac3190b0608b44ca8b8d0b0e0eac1e585a32a76568c8948a8b016a2e1c49394b902fe087c0f18015025e2e043788715001249842489218845b160c2d1822d0b0602d49da8519049e2f249698b4b0e3e09a45c0871504862e1c46891b10b06568c0b084e516f109a61168583016a093c5e492d316961c7c1d693b50a32297c5c686fb27da0d3431a424f8b0608b452f8b8d22f622f48a282438b064bcc5c39025165508b605a822d162e0364121422d96b6031c59585830b460e7412783bf045a2de499a86ad06ea233c46988d701d21edc3ff882d03aa0a0c91483cf06362d2a121c0c71656160c05a8989049e047c0748b7906ea090a127c583016a26240638b2b096a38f2121c4b5162d087e5278582841f1bd4968833104dd080e082857b10fa080c360872484071d6410181f50af616642cb859129de14e2101c0b503f307642bd41e783b207960ef8af08323064428585070a063fca0f0c2e71f8107765ef86fb17cd073e0e790e0823b58a423a4117abba0ebc1c58dd68203432c870841d1de5037e3e183ba8113041404481012686045c06f8545127e1cb444595a3052e04549458f5081bf045c06f81010112041408e91290e9212da0e7c1cf0876105486a41cfa2461064868411d83be04042d180df276a2f6c49e8be7075604142278bdd0b3a11cc082810101be168c49e844f01120c340fc8bdf054e2ec208bc117039e04049a185a32a120f2c08e411781be04049a181170f0e047208bc1010b46037c9da893d26860414482844f023a1a540718116839f040406f88712686047208bc443022d0476396833681bf022406f811c822f045c08a8ea4823b04145d5837e81bf04049a18089020a55344ca95a3089e058408e80df05460aac3bb82431911037e06f82b1185e307c0f28c1c81bf2f2406f8caa823b0404ad18161020a265422783cb2a9a4d0c04483af07c20d3408e8ba5177207945d3411d85562f2446d8bd68203022408081f5109504060448105080255341e58101292e0474151819b83c20e8208ec089020a1004501954d10561c2412186288203160c2e782b11055022608080890b060acc08e81f5041d05360a682b105662e520a6c89f17c90226080814d07a2168c0809185011208cc37a827503ce129ca8480f08203041408a81dd02020a640fa824e8203077408a83d1039e040408286c10e4a1d6401180f70e5a3d4407182d903ea0bda080c26903ba045408b810504060f440e9855d0aca073c07f810103ea4614acf836503364da433b9299067a087c39480930376178417d88651d4d024e0da84e90bbe024c2a3426983ba04541e88105040607d4acf844f0532073c134836526d2070403d840908350a660bb8269804603dc3968298840721f40eec115022e4d0c14380890d2a1cb414b8f51007e3bca0d6c3d90f8d02262d183d103a64d0c08a8117020a06b40ee93b501120d7a0eec8870b4606b451f91dd0b160f440e982870c8e49dc0d7921900960eea0d6c1ad04d228c20d6c10501c6))))) (q (q (q (ReplayFast.packedGroup 6 0xa12077ca8b01de2a320cdc77504c505f67f88ff308323fda0b5c03d229d056e8d7847e81f700f42f8847e81ef0f1c8a1901a818b348479b409382460364a64407591461b72012c6e10dbe04840918075059203c432785430525008e95b8e688027024c00980230af6009406380fb0b3614e41ed85a502d61662049c013018a07d40494013818a008c2bd80250cd2161c1d58013018e553489f834d0b8e03ec2d3859b0a7203dc1e086ad0ef24e7446788d10b261f448a38819236210449b686f10bce1bcc330815b0e8216940b1951511f6084c11d870509361644447866710b1056e011857b004a0314063859b01f60f0489f834d2a9a169c2a785a4818b008c2bd80250cd21324063859b069603ec0ad8587018a0f6c0be800b024214e407c87d725fe09a446784dd228e541ca48859282fb009426480230e3607ea0adc4db0b4d041e9cc80eb808a096a049c02507960db48c34029a70a52843704023804600940f74023805221f4101968f03b2169c012954d0046066c0498089020a009443e815b00521b04392954d03ea3ca42048f7301d6085a049c1d90b4e21f4aa6802503ea02240828093038a1c2431d8f9b06a606cc82b40bb81023a8a014c1d9017600a416d8025039202d42c783a30d1213d44da85830786220c4678107106e1e2416180b50d2205f2083c1d9017613d401286890b06220c46988a700520b0c1e181070746233c3db9147101e1a8405a91692aa219fc33082470762279c37893e08177041c0d4810703ae258c05d81ef8e5a1ef20ebc3cb020d00a635781d9020a07bc0eb80290ead075e0f781d70eb211da0f7c1d70d5e07644da8583020a1b3438081f50e1245a401288bd0fa654dc4d641d783de1abc0eb875503b2553433f41ef8d6a1abc366802503b21c0407b872d07960ec41f080bb0f59072e0d08a16829b053453a89e9151506ee17285d303e105de10f91f9040904de02283e68197032c0778a8b0af61e1c54087750e5a05dc34a80e3026e3daa0bbca870b3e15ec3cb869514e9032e2bd80ef15161e1c540869502e629d407180cb12ce2a1a077ca81017e0eac9f988bd228a15ecad18161150e4c1456092d302ee2ad405580b4817f0eac9f988c5114e20ec45e8851228a19b42c284730d4216844e49189071e4cd49b993970fd61b2c25680bf0832142403080ef26c610aa0b9ce072b450556563837d1595053e1358a74823715ec0ed8a9525a6105cad1899502c202ac07fcad901962a7a049c0c10af501ce25d8441058d018e03384b0804b0f3c012857b02aa07640c4836512c600942bd815503b206241b2901b07062c0c012857b02aa07640c4817706ca406c17a93690c5a1ca496983cf292e172c039838322be15742b2942d023605cc34980ff00c6024c0a781ba82ab226c012c0c7039610c4012878d02aa0d54009858303de076c3b041ef908e00940ed938d0a9e1d544678633228e2d120aac1cb06aa05543ab41cb818e0f3c1f781cb122e06220e5c0c7004a4b4c0cd81cb069a0f6c2cb820f0b49072e0c080c7004a4b4c0cd83ef02360f3c8c383e1070619a40e5866501ea09f40bd869b11ea1f640a0840f0082137a0e5c58703de233c8a381ca83df0f14a7e93350ef61c743b841cba34e19ba0aac1550b0629bc26084210b0e0eac063811b03b6099c25f80b510524cd400f8011098a05ec467826d11421f448a38567026a072c13f936c823707bc08d8583002607e20f7c11b0b06004c2bd81d9031206a61b283cf12c5046e08d81a903de1d64119411b83de06a496983ab023609820d4c1a90846553444d41a983de1d640d4901b06ca0e0c34e8865054a15ec044906e854b031c58141a98352226a0f7c379020a226c1c581ef0c5207d415241ef820a226c0f7968f047d0e2e060810511364b4c1e794970ebe1df45af86b486f315ec26080c70efa209c1e2858106f24b4c3af89410d690de62608755080e0d5621181a886a3151429f851903120d441dc83eb15f202d4063837914964e3446788d111ae451c8d8882d263a12745ae8b2d169a05841aa83fb12b20e041c5934f16310fae05a818916fa2d5c5c486fb263a230c1bc87a5168e2b7450c43b989820d421bcc3cf07de19941fd80f502f605043ec43518a8a14fc0c484c306f2151405a878107d60d421bcc3790312130c38e859f0b4610345ae931d117a4514430877b093a0ee4a8b440d8312130c4fc8a7286f306247ba8b5486a3151405a853f0a320d443c0868707362d0c22e86e086a306241a88b5517060de459c4351831212ec1a88b3116ba0b4c2de435193f20d4459f423390ca152429982328553048432782c884c7103434c9110817302e4131427784ee0aa2200c0c7004e2eda1d6c42f21510e861dd892b01e10e6608c84a10cb1016e02d87f30fbd0e56018808686ff4314881841921b50c961928eee86eb0dd482e421f843e433200ec01d21823b6421e90b8803b0dfc00e841d21ad0dfe77084151dd10cf619e90c4864b0c94863437b9d72060c75743759d8e107482f435f874e1b141cf433da1b6107477641f183e23142164c6df00ea0eea14ec3850702547414e883305910b5616a83cc866f146c1b8432da1163b342259094864b107486e431b97be2f845af8bbc85f7437c778841d21910bde2258eec85e71d9496e42d58ce6) (q (ReplayFast.packedGroup 6 0xa94130816d04fa1b5c142822702fa02d415180b7135a0afc00b81b503720a8c16892e302ce477c1a38313047209141fc808921090b4609981d12c720c4c1fc40178bf61c44374801728350afe0b6814902fa02d405b89ad044e0a1436b827d07760a8c11c9219042b265c8ee40b789ce05240be80b5054605b411386d3050a1b5c13e83bb037206d404a82bf026602dc52b8313291a2634188872d05a20e2205bc08f036a06e414282a504c20b5c396867707a21ca41b985d128a2264471b80b704290f4631687ab131a1c0a16bc1b503720a8c36982850dae0a9413082d70e060e2604a808f0626593ca46861529ce2634318838913ba205c7ac42d7811e514416b89911c6e1c0c05b95272c950afe1518285054a09842fd871105e21ba20bec2bf044e05b436b817d09ce0eea0bec2bf09ce0524152816d0dae089c0e883d102fa060c2268fba87a301a403e403584f200d215fc16d0dae089c0a482a503020d4c0e983d1097e18941dd422782da09f40a482a5243a0c84b228b8f054613ac0e98227079e590c2374227844e074a0fdc001042607ec15f880323c2494ca3f8f3c83f7084c1ef86c703f5127e05180c7117d084e82f841920b904ce883813321bd05b61098149054a0984004816d0c8e136a0b6c4df05b22e3c109849f0c8e0524034816d022b59a427a841920be04547a144f59e7a417408ac115087113a687091090832432a272c3bb0be6468438e810089bf052415281d089b70eecb2284b790fe1384007834a893f052417884430426111c1dd82a5001212dc0da85d885e30bc424f941a896f110c1098149088e0eec10782a504c2136c34c826d0eca1dac8ea835303a60e241e784df096e02540dc92a70e0606ca26fc72d0a960cac40580430e1a081419b81530b9a427226dc0a307461e2a109c213268226b449b82192d16135e38e81ee897f20141a943dfa18e1b1c82e4359868617547e0414987be191c0a4835887bf052436b835986b202821b6c1d915010bce27380a0829301642fe8293171e052425f82f304da0f7c67b869885e72e3c25f964505360db423b82f2897f1b5c25f4149a5b22e3c0a444d383b2184a264c1971f7112fe20b80f0889b3ecc20c8fac888f03ac43f44438dae191a21dc9ad0476110c86b42178dde09c42b684130b7e1f2c07840a18142085a124c24920cd105e49b8358882b4e641a0804f03850a5e14b877485d34584b1441e185d207820ddc26b0375028620b84152185005e00780170141105620a90d8882f085c21d844721710ed6123917e8697506c2b8431787da1bfc20b42d58dae3484a2d426384c6424a08ec27f0239098e8458415211d092682f841520b9057e4e0815e82e7028c1da92a6823b026c0b9824904c6096c18684a7062e18ac08e410b821604748ed4249886605ca119c2d517b5084e107831682e705cc20d84a701360c34131826f04b6085c849834b04de419c10b83d90425085e86090d7083243da109c87b03ba09220b9c41b094e026c109823308761054186826f218641741a583d9042e08ec2268d9e802705cc00944b789ae004a141c28300250d461a88012896b134c00944b18e92004a251ce3300250c7e18f801284af095c009415782ae004a24ecb430025126624c8012892319e40094295852a004a246c99500250c86190801288f711ec009437786ee004a1cdc39b002511de2af8012868b0d140094475891a004a114c22900250fee1fd8012861b0c34009446b920a004a225c9bb00250a1e1438012888b297c00944418d2a004a218ca3f002510be47e8012884724f400944218b5e004a20ec9830025106e9da8012861f0c3c009441193fa004a206c6b70025101e4d3801287d744ec00943e79206004a1edc98900250f1e3f380128783261c00942b7856e004a1dcc96f00250ec673c80128747568c009416f82de004a1cbd40300250e4e8948012871f197c009438ba92a004a1c1d46700250df69fa801286f34a44009436da546004a1aad34300250d4e4458012869721dc00942fd90e2004a17ac5b500250b9693b8012858f1c5400942c39026004a152c5a900250a8e2a08012853f14fc009429b8b12004a14cc54500250a163c0801284ff168c009427d8f0e004a136c785002509a62d9801284cf16c400942638b5a004a130c5ab0025096e2c68012848f162c00942338026084c9da84a701360c34123844720be43641ec887704660df42218d9e848f09bc85c4233889a362a10bc44d1b29084e253908f00264ed404d84150026129c04d830d04de422a013c0270029083e2dd80a31a41081644483710725080eac392410729009e0c482031d36009a101caf70d82031c01386a5113107ee20c90dc83f3520414d41f58026048c2318461112907c600989bb016907be8658ef3089644220ebc43f1de5072607583ba8367004c0e4848d1b52110c0eb80150e3a167c0638cbb078a366c1d281b30efe352c46883cf23620fec0b0824e83af004c06385a322be1504067c72d019d072600985a30392005417e80130b46072400a915f1a96252c0638da923ba1c9c3968298839336a40098d9b018e0e9435d81811b4632ec29082a307de0f3c1fd929102f603d440581c9047647742a590e68393366c0a0812301ae0e5c5fe41b38e4e058c6cd83a5053e093a0d4c013110a) (ReplayFast.packedGroup 6 0xa8c05a827d00aa048c08f8947008601a400b828d03b62e5202ac2bb05460a7c02a816d0775015602a805304fa0aec14f800f00120a8c05a831110ea22e405982db021200ac01f8049000e0dd4192810100020934308864d03d60ac410087e10f2a1b9427182fa82130a7c15182bb00aa0524188829f00120a6c09084e302120cac405405580a609f415d829f001e0a8c05a835900aa02ce17b95b906e2207c0de8119007e2304000908b212e40e47bb915b211d015614f829b06b2014c059856b0576003c188835f001a005c1778055258d0d7e02980b30ad6003c14d80e506be08d489e435f816617e402a864486b3014c14f800f0eda1b6a15dc29f054603ac4a3800905360c4427082bb0b821bdc2b842f786e2207c18e406f80de0bda194c11f07321bb42b88ec1068d0b9e075884085a70b9c5de414385460a6407593a522ba48fc0da832906261c0c1698bc91b360f5c6d481430476385a012c12107760094958800f0db50cf613e80cc865b09f40bb41b7853206e409182a3133606dc0d8964307f50bde21984030dbd0b4e05680c90a9502b614c829f015a044423182d305ee0df41b8888920ae1b2484a42f78d3a0fe488386c920dd0b4e0888463053e0a6404982d30dc20a1413e869d06e2222484d81db14ad0b4e14f8299012605f41be869d02b20d6208bc0310001044614c829f02b2048c05e8117053e0444166cbc9181a2d7c609411182220a6408b8027015a0d7c7aa82b90d920e7a15cc1951f75044614c8117004e0a7c08886d91d6509761668ecc83fb062c0ca8f8a822f0a7c14c81050d82097408b845108ba1b84142827d057100c601881fd0fc60e5215cc69d20560dc444483f921220eb480b41178126097414f82990242048c15c837d04fa1a74370839b022e12741fc86d90d523f0215cc37111120abc023820703163fa2157c195033e3e8212ec29f04ba0df434e83f91de1097612e829911123b3212ec29906e106f61b8888920ad064e78081951f9d044614c829f02b1024e14c809281bb0b4c2ea82af01b902b614c80ad06fa0dc44449096815b0a7c34e83f9221d024e1a88026805f3bb486d8007015a00bc3d891b90126120c0009587218a11742254093812602b2042c02706a207c2017c05d005e001c0ca8084815b02b409a8007053225f401181bd08ce012c0c940ad832a02d2003c32d05ee0cf400393990096013c7a681c51f79001e776832d05ee0cf41b9843d1d0243e40039113054a02b4088400786e60a6c12e8eed087a43e415c823b05ee0cf419680071f7a0a8c0ca8a6886e70bdc86d422b84d608ac53a425d865a097417b833d1d020dcc02940ad809623649cc80ad092d0dce1528107024603ac270849711b10cb617b8eed220610fc86d42f7ad160cb417b9102865b0cb4b459102865b3bb486283ff21f20cb4275910f26825b4a196d1dd065a4ae21a5c2a307064774196c5bf09ed088622f856c821f0a640df405f89d2088487f8321008a0cb49d29111030215b4241923f22120004087909d00be242c7bf410f832e06347e183f71ff9017e4cc904b20e2043c364805e865b13b47e183210306065c022909d22f23ff2190c1d722110af615e8419087e3b7a0ebc1d721c10c4615280528427084c83442178c8e085a179d0f303ae44ba10bd0e31dea10fc88541bb8376112c10b82d185360b9212ec1bb04ba112c48d42c184fa09a215ac78b2b1e0dc212fc4c5092d097609181bb03f70b9414d824724a906ee179864705e60d1413486d7093a097405a8221037607ea12ec11d03f709d400e41bb868a1274134827d030207ec0dd92eb023d07ee0c0816d807e052600c92cb08f504560d7812f02ad014e134829f054609fc13482670536152a00bc01115dd003e004814904c20a9400b80b7001e21fc029820f0886022c1dd82f1035e15c409782d680a7005c964800f002e05248f280b710fe1152007c0b7002e0524007826d0d3234841d786470116014c90283bb064217f41498cf680a7005c05b800f04da348404586470d3209041e98105088e014c06380d5093e010cb4f81fb000205b48618f4b056a41a2007c0b7002e052400782a3035e591402989ad09ca0a8cb2281af030a03cc26b4053816e014c00b400f816e005c08a800f00a7083c221808b0391003e08a80b7002e003c96c92c908a9003e08a80b5001a02dc00b8149054a098400482d100a6003c19681970581003e004814904c20a94007964509c20d2a029c01104be014c006801106420eec04592710b760cc41e7825c80a7014cb2285fd09d613842b889270caa156434b425f8526038c12f83bb24e225541b842d1816e191a166c1971d65045605b8647002e4b2401f8041171e02dc00b81490012152c49381150082010c05a82a5041e031c94e82f109c605f410282cd0aa23e4c386417d83b606ca0b6d04320d209e488240b782da02dc14286d704fa005c0a482a504c200240be83bb044e0b4416b812f05e215c216bc80b02ad0b4605a86610022055c06380e903b6088c9b688bd228a2144b3a8cb3196e32c4239823b0b3a12ba15fd489008205ee1e7817b11e5089e36b816d02fa0eec05b80a482fb052405b854b054a098400484b682db4b2400b416783b629f205bc6d7002e052415181af2c8a0eec07981ef100a048445840178292))) (q (ReplayFast.packedGroup 6 0x1a741c88fc1038a3d3a00dc02503720bf404a808f036a06bc14c82a30a32091c2eb8041050a02cc42d800101a21a7400d8e27072205241118d0b1a1a34242c083e5263d034604a81b5035e06e414c82a306264574161856b08fa58ac4c840b3836a0a642738095011e06bc0dc82a30232034447a80b30d8658ac277856b098e0e0425a829d067254fc18982b30e5a266c12284e8816702f4151808b80360c6a020c29905460f1c1bb8565091e23d4450962b0e5a1a7400d83910f8e446a012c299054600940208285091e0fd2020c29909ce048c01280d705320a8c0208107108219dc045832080830a6401283bb01160102012c299054609bc012827502de02cc17d416f82de0a64151826f004a09d410f828504fa0e420b7c299054609bc012829904ea22e40808739063a0d8c12240b385320a8c137802509ce02cc142821e81670a64151887a81170a6427382a302de022c17d90df1de2041c21f910681170a8c14c84e70242048c06b817b0bae120c39c8391016648fc08381b7011502ce36083bb02ee21d436b83bd016505ee19e832c800f113c38e807d000e0ec43d6407d85320d2c03e4007889e05bc14c82a3048e09fc1aa82670e5a0404190923f27321b5c025800704d608ac53a823b0ec62b6c37d8ade82df0a64151816d0d3a58a495c926d02de0d9c1b1887b06420eec4cd8123052d05be151816d2c5249b414c92b90d3a120c36082fd02de175c091899b06ea0eec18e821f020217d443a86d7258a02cc184830b064e1f940d6416f853205b417e82a32c5249b495c84c30e3a21ec190416d85320a8c1238285091e099a065c0cb15bd055e1368268829b156c6f0414b84fe1b420a4c1e12d5104261e7817b03a5008614d814b004103cead891f506ce0ba206cc27d0db90336107864081173b34847843f21290036006835500a9020613886770e3a0c82039c2af04b9003606c80ab0102194400b83fd01160034238839b019a486437889ad15062a142c08072819b005c2a58017010248fc0d581b10626022c006839b01561944079834b02121cb4066410982de000c142872d048a05340eb907c81e7122c13894bf048a0c82045c0810ca2005c12d82470916104c13883f1124e170c2df82830e5e0332006c00901b2020400b808b001a249c1a4408b84fe1eca006c081001206c40d58651002e48fc189800d02de1cb4122827f02ea05c42b8962d213a075c49c912f05d63f2a006c1b1002e020491f81ab0626194400685bf297e022c066400d80122104008800d04fe15c4375962d0199036604080170096495442085c30ede002413f8496819b0fe412282f28157020432880170246012c42085c30ede49540558009092e0a9402580cd042d02ae04585bf05cd02060a481af00ab152c00bc0170546020402a407dad164d040f74055802e076400b82a303c9010645c8100802f005c1518a5d002e2a1c14f8055033e062c020848d151a032c055842f14f210e42a783c325a629ea02ac01701b201f4151829f014a03cc086810900aa052696483ba82130a8c14f8017014a052445c921b0211052600b807d05460a7c0528efd030a0402086c27f07460432079c27f01b201f4151829f002e029431980f303a607441e7880502371cb4190410d83a60f3c1b78153119503ce319829f021a03cc1dd410da5920af202ac01701b20a8c14f80a50c8e22e42208257085e29d496780e300a9042677e87ef1da1036600b8775002e0a8c38e84c3010307640c4407d85460a7c00b80a509c2014c1528009010209f403e840f076a036420e836f02a60a5c46540d98082079452e407d80a6020413e829f002e0a8c05a8041002e014c152829f001201f406c801709da014c14f82a3014a0204113800700b202d413e89ad09d6000412e8ea306e20dbc1288551023501f6025807c81b30a8c11f4081853e13b41518017014a191c06c80b501023bac0ec84388103191c04084390571036600b82a3053e0364084843901023ac400a410980a60a9400b829f0012103c03e84ed053e191cb3440d980a60a942768017053e002420782a3014a01f475981c51d4501f6270829b0ae2183c45d40559d523b0c1258eca808302040b3401984fe099a00bc2a3053e005c090811f003200fc0ab847a802f005c14f800900aa014c151807d031209f432380d90246251c0758041112e0e8c02b8499124e4b4c2ea407d802e0a7c004805500a60a8c28c807d004e191c06c8123128e03ac02089a9112e198437887650932076c013819704462f940e381e281b30c4408c860f077501f60a48017053e01540298311054614641fa80d9023201a44a3857900fa03ac33086d70d16225c3788499018e084c084822307561d7445e88c3228a1e94086819715e104363a68ba9266a0432084c1db2c362ba206cc29f0012005c18881230c1e015414f8017024603641de831107ea1b04029848307761b5c43a810882930154029829f0012005c241831105460a6c0088019098a251c2b880d9077a097c24983bb0c8e21d436083f5021322e408080b3800e0eec000837505560c940f582b1049a18441ea93590dc61b9444e82fb0f4217d48f5871280ab0a7c2734017853e139c14f80550c8e0a8c15d83bb00a6003c109837f0292003400b803f0082010c146863d2cd1015614f8053001e) (q (ReplayFast.packedGroup 6 0x74c1aa800b001200942618005001e0b64004871d0e5a07a45479070804b09fc0048005053208a2005c00b04fe4daa005c00b023a026c0dc80050c8e242400480a9074a1aec882400b84fe099c1aa838f0012002c123800904d2088439680248013022403c804505320a8c00283a307260f2c0ba8171035e0ec403e82610012026435d9567100a104c04a409984fe536c2b8876f2c5a170c323956710820eea03ec0a712760d9412280450532001432384a700fa0c8204ac32501860402044c0450532001432380ab074501e61e4839706aa01e203dc299016d01e602282a300f24fe434e40798e5a031c22793f900f21c7488d4079808a0a640028647008a0a8c0638ae301121cb4919404b8d3a1cb42e68343223501161aa804b0e5a047403c8775000a011416586bb04fe0e8c1e594e9034e3d8c0e28fd2808b01e402584a7023a00141e483e1070a0e4c1d882870eea273c04c80450c8e073a03cc44b00f609fc03c407b80960b641c940798096047425380a7135a01e4007902900f60d54060407b8096047425380a7135a09b404a83ab061a0fb412c8435145d01e6186804b094e01ec04f80e10e5a022403c40e18096129c053826d000a4b4c34e8f3526ee514c07b40c18e5a0224737409f8096047425380a7135a09b4002809f075e40a480d82d502bd027e04a83ed07560964517813502c2043a03dc04b023a129c33b808900f200a41d792c118c101e67998f2b0e7e3c8a025c04b00f21cb413f8421000a0e8c1c9817100f6106c07782450f5901ee075880a8097012c1b281c101e2471403d80f680f30594025c0050c8e012c13f843080970384002864700f20304134826d018a0b9414d8b61046e03ac025805104d6027a070c00500f24d4a060c61f000a19dc32040798c4201e44ed81c080f302dc03c80b708a600140ab80f3080e0d14134862128b612741b380c102ba470a04fc09f01c6486206fc0df0d421ab4673855b19e9037e06f835719b1037e07386a30299030e38e89788183038425381be816f001432340b3818202cc05b842f091a11041c583cb089e0a6c92b871d0186004c39640c38d3a038c88d8f51062e2b8a05bc0b701a2030605983db0982030405980c301be36546f18dc9018e33641e28ddf0d9e577c63740df816e04ec06184c10182037c1d586fb04b207dc6cb88f1088231c206fc0b7016600146ce8de90e3a557c1cd82b71ad609fc00983e309223f6a061c1db016d03060598052816f001405983db016902ce059827d016e030406180d782760962061c27d016602dc06080c303b63652068c1db03b22b22061c27f002e0ee2060c005016a2d4c12389f916e6005c17240b7800a2dd413e81db1b2d02ce142827d000a2dec0ed8d9c815f09fc90689790add02860c78fe8813f09b413e819a812b03fc06080ff018631b2047c54b0375022e1be83a9023a47d41db837081031b547aa405980b201ae327829f05250166025827f024202bc038888510161b0c02c812f092e039427c932680b30e1c04f8314809f09f437082a90245010e0ed82a6808312ac7bb40238be2056c34040058046010400284b1053209fc16383550e5a1c7487f81df0a3e2f7a011c0050962130c14a8355081a008c1b44041800a103400280410086013c011c97d05320474011881d058a03b2027c005096225f405e808a808711d4002404180820014258830f04710106002828508d500160218005008209a403584a7003a03c436b841124320164027406b800a112c20b404385fa010a027c1bb051a053a021c00504d211dc142804f0102023c0df84a300d6010c219810a8087001404081bb011e53e40218477094609a414280a10876098c1598249011222a2047c1bb280a24cc0348352810300740b292090381013e002808109e6013c93a8005068a09a4020841511b21b5c8f840818376070c02294f880df09f436f4041800a010403781fb014101be45c81bb04d208344d64041808206ec77b91dc808301043e1968b0f8101060dd821480530824a2c400783fe479c24d400580520014020816d000d0106014800505320a8c03780410986023c04083ba811f130c38e807c808301bc014829904fa010406f86de80df01bc17e81b1074501be00284c30e3a0a64b458181063e00a41d8829902010106014800505320a8c17c80071e2100a61d88029003600140dc82fd09860a8c38e909d00de4b6c1a0804080df0a640dc82fd09861c741518429035e3ff40da8fc3024e42742418181219613a42f6887b223500a600281b905fa0ec401440418e7a4422014c2a3044206e4012c4c305320a8c38e909d219641c404483d902a9006e12d8285003100162608299004a010403782a3003609bc0dc82fd0052001404788b9213e2adc88e408f84865754099402980820a64151801b04de00940dc82fd012a06d4014808f000222e488f869d213e1ce483780b31f81023e17e84e7011d02ce1ec82d2811f1a74109824302660f6452b4041804a06bc020811906a500160d781b905320a8cb14887b000a49b4109824309d20f643e3852f044a0d1a020c01b053202dc1528261050a0a8c137802503720bf404a81b5035e0024020808f2c5221ec002926d0426090c36d84e907b20ca43e3408f862639f48b3820b22ee19dc273824309d21ce409940418546) (ReplayFast.packedGroup 6 0xac0908123006200cc1dd806b039a044402c8a33204500ce03f8123004a0234019804922ee56e451983dd23d900ce03f812302422214055861b03da01c405e80e900ba01a401281052d06021c02287b10f5e0c6435e922302fe4aec2158449024a16743cc847904621e6c42b84b300b60d6a018c021005601bc0368039000e017403f8069020a3f8c0ca8f8f00a2117490980012d0600c40198ff908da516a028c03900de00ac0ca8f8f1fc601fc091806d000e01740348105074204447fc8303022d00ae0378039005606847fa402b80da01dc03f80f1003a0084003806f00560144b4185f700d20094082836f04fa048470193770246091444283a720e2016c82540518bee0144016c2f505c900ae03b807f06320cd419d802b2d0600b4909819d016e40aa010c02104d100ae082804520821864825402180de01b401c8007010a023c03f81230242017401081cd110a02ac0608319012a00ac02240c1804a044c1b7404580ba01a40828044816f28cca6440ab832a3e5a019c069020a021c3d891e11fc63fc47ef8031040651fc02d8ff9090609049868ffa804301a422e807f020a3f8c7f88fdf0066016c043819511921ec47c787b923c20084088408f807201b4042808d1ffd0216036807f0776009413f83db0242048c07580f502120394aef836e80df026c013406d80da026c01281f100db067c01c8fe900fe04840918885055d01163f98290807705a4b43403980d2062c0498027804a07c2010c06905b60c1c1818001146e07fc2f885ef220e11748644007800e3b8403480250242048c042818b032a3fcc4428fb2800f009c8478069004200dc04982a5053e025c0038ff303063ecc020844500764d1487090df00720912020c025012a0dba01dc069006e008404980071fe6060c7d98027211e0a9414f8445268a1cb486f8039a5a60fe2003c027211e00dc01082a5057e001c3f790e0800f01a4010803701263ecc22f90b90076009c847846321b2417c305873521be0fa40008139000e1b1c36490dd10de436a013c069004200dc04982a5032e06347d982bf1fe5008601090d921ae009c39d90e0804f008486c806908ca435c048905f004e437c02082db00da10b440483e9207e3ecc0008039000e1b1c36490dd008a436a036c747211d010601390df0dce01a401084650c0200dc01287130e2e39842058285056a22248474027804243643a090d6804301a423080210082435c03484612172009c7d984d10076008404b8091006e417c012944109fe188c14782e128b6000486d824d011d009e034802121ae02440138437288213fc87082e10ce21cdc86f4027804201a423080408043423c01b806d2712008401390dc80db423c86b874521bd00862fa8069006e4e2423090d7015601bc30f937b0cf61b9c36b802100da08f40a0406f80de435a055c94500df1cfc8704027806e417c012840b050a1d9401390db0d8a0d72020d0b921ae01bc7d980410996133c86f9345081619c2020c041000201a423280372172417c0b58241049609347a190db02321ee42f986d7019a07e4249847704f655dc12384d9176101be020800100d2119401b90b921ae417c09a84d102d6092c1268f4321b604643dc85f30dae03340fc847704f6471c5d8404180d2119485c90d7004a0a04909830509f6517c7d9403f823e048401f80250082007c03e404180d2048401b82a504c2116414f8463023e00fc0a080e501561b6c037868528de0bc413280410ae20e341bc40418146009409884c702561c442788337008102ae08f8121007e03941c980a302421e2c01b4041911202cc84780412131001e2f28006811f008c16d837080c31fb441e821b08564104281904a806f09a40478097006e01847c08119040e02aa030c037004a03a408f81a9011e117c8668fc5007603a4231910b0bc641cc01b80b7012e02440128093022a0b5c0cb909f00c21f844188b3308fe447409e83e9146e0002030c0610c1a1af491187bf08924134255832f2ad2446201bc0b7011e117c2318fff06a603a408c809300ca41cc88590cd1ea603042f18183006e3f14064846910721e8492980010606030c05640c98bc6183424384850912444c06180010496494c0b587e123c2488c44784490856126c3638210818717fc90840c1831a427a05bc08f08b2438a055cfc5038a3d4a047c025011d02a60048188808b194c02240358d823bbc7788ec5006a3a8a04fc7c703b62b7204dc09300a9023e029808e81333bcc77485031dc1025613f8108811307f41bd407d85ae11ea03dc2a5004e005c3a9876b0ae21aecb368131062a08140be40158baa005203cc33507960dba02ac00d00a901a6012805503750076233801c808b17ec1294025801a0024002800f84fe08a2006c299001e01ec006400f80f6003c14c82a3004a0eec02282e705320a8c004800506aa031c06494bf07e608746094045804a003c14c800909860d5438e811a804b0a6425f400f835e002e00480050016047404d80c90372191c27381b30286084c1ec824280170d4c034827f03a60e049b5800b001200140078431004a102402282a30f1604dc19f82c2808b09fc9b58009000a0094547800f098610c41aa82190e5a09da012c005001e09fc1a9806903a64dac004800b0206034c0f486910f15003e13f936b06a6)))) (q (q (ReplayFast.packedGroup 6 0x1e17280690022025400f80ad05e21cb4012847502b2006405a89c10046028c136800706d6289c06e802b813e3eaa011c72d004a01a423a81590f16015c00a83430b9a3f5a00fc01904fe008c00f8011059e00c409180e501460ecc016802b0f160f2c89f83e722ea540c51984f1277e4b42015c02d0046004400f8031024603941d980950032009413e803513960dbca89802a806b09fc9688571025e00aa016c023003e00c4090802d090100c6172806908b20002015c011012a0b3c034847504fe00941fd83a307020e341b785712cda131c0b994e6804701a40128023012e01f2011c02b0046009c09080f9013a0002015c023004e00ac17280c70d7600fc52c802d8b920694000402b80d2008c00c847504fe1e2c3a983b70ae21c1c22d40278032007405180210f15008e01283a325a604fc0bf402185ca006403486d3007e03d407c814109b9007617882e5003201a423a827f003a0a1436b86d3288a00fc07a81a5101605040e4401d8d321d4c0a38570800f09fc3a98571004a01a423a815905ca02b400c80c7002204bcb03808908c601ea000c0270046063c034802b00421194003802300ca0074013906721ee06340c1860d21263ee422489a5107e000444985e5093612f436390fa804300ac0118161000e019400e8027004201a40168ee908c206340c190c121263ee490980310322058c21b90410c36018a018c001007a17c40348025084e20f48dc91e12b0e11fc24184cb02b20b6c34082411d0a0cca016c023031e009a011c023005a009c0158ff5003a14b4601402d803a00ac003806900ee00b4820861b0fde43fc0318721180500b60138199004200b40908123110a3aca016c069004a025c01c8069003a001c01580771f2e019c30d8449108a13347cd804100c64aec041831904e63efc97e94851f85008e0158027004200c40118ecd212600d47ad40238056009c01080231dd200d426440238346009a00ec02700560074011802d00633fa40d18ff4805b008c0158027003a00c4003802d018e02ba016c505031a424a011c01d004e00ac016803500463d6c849403580d2025c0128475241d00b6010801d004e00ac02340238346132200ec02300d200ac00e8c1508ca00c423a82e5018e112c12d84950d763444331932b2219008e015801d01e2008c016826b293604641bc402d805600740348465182a17f4016402380d200ac00e8c1508ca1814016401d806200ac003801d006e00d4024802326ee187c2f9803a809301a4230840b1eaa43ec2558f7b023207d406280c70ba61292011c069003a118401580352182419c003802300ce186c0248037006200941b8836f05b60c643c58f55014643ec95f8279000201842f8803d204100d6034801d006e025c0188035000217e4a50820b26ee48ac051878b0062009c06392d300ae17342968979222d00d6011801d0062013401a833b1bd500d6018801d00460134025806908c2025c0038025006a41748388a0f09a2133c2658f9b030e41ba01ac0070046019c034861b085621142668031006a020c18c8f55069d0136003806700d2186c025842b108a13342308027009a14dc50787231fe101360258007004e14dc03380690c3610ac41e91b908c2013407d90ca809b019c0348deb063200d2025c52d004d008e024801d004e00ac820804d0096008c000404ba426012a026c18f1fbd008e01590410062009c003806908c240f404b80230c3a5b54103804b83323e5a011c03d206a01a401291f51e6e412482284cf049a008c16d82ed0e323e5a024c03100d2007401b809109fe188ca208f3705c200ee045878a803b009c01580211dd200740c78ebc806b186c27e401d805600742fb8025006a249c0164035800e008401580771d8a019c30d806906320cec04c84fc8063009c0158021000e01040788269008e3ba436b86d51dda3bbc2558eab006206640c78eb3110a3af2018ceef058200941b780311c0a3b1c0828ea30092286c18183070602000401d803480933b1c08280771d8a019c71140479dd2068c766404180d200ac0138097058200940208045012a054a020c0690056025c1608040808b01a404b802521263d6c050803982520b5a013c02b004d00c6012888906e23b32015c09b004200c477a8021005600c475e8039054a048c0c18eb3008e042201cc72d048a3bca018c02b006200e4012872d048a42741d1836e8073026c3968245031a3ff2018c069006e0a9404b8108805700ac018803701360a9415f80391f4201a414f86d9227e076c09d8bde80730094034802b0062025c01b82a5053e04240a982fd091a44fc02b804a8063026c16f807280570084003802b004a01a403c84630062048c05b95b880630094034807908c60234762806708ba3b6476380010556048c0498121110a3acc01887ed0522020c18c8eef01020302018c5f123724784a3c847e805701a40128079005600dc04b8030806711141b086d907f21a747e0403184c20a940348093053e031c04a82ad0716015c606932b182605145eb402b80d200ac14f83bb0246072402080bd00b2013c02b82cc805701a4026802500f200ac09180370122025c22f82d7054a09841988919094204bc05682ff017100ae012807900d251bc0568049146607cc10585c1018e02c2010c00700d201fc036806f0042) (q (ReplayFast.packedGroup 5 0x2d41e483a3014e4fc4134811324320cec0ac80148033000400280b5014a02ea00bc01304fa014a009c001000a004c0b38a5c802700140f34011800200140088441085e0e2c246827d0796038c05a829b04d2044c92b801302b21a7402a8015243229d45408ae314c223c4546401588c61b642924011800209fc00a8011000a106c05a836d09a60b8c0594015802207641a88054802300040088017002a130c0b0816303b6000413f8e7a802f0004008827f0846005c0ed8010802f0f341d582d11596135426140158002130c00b801103b600045528ee315950046000800514b9001e23984ac80030004003844b03b6026a003c001000e02541ed80c700221aec13e801517c1004600083db00d2031c23a8011003209b421783a312f2058406f4019802200040038095018e0e9405996db002b0f6c142844b0136031c0348475004a054c0ee82dd175100460008007012a1cb401280110f8e054c1b790b0802300042258069000e025439683db013611d4012826d085e015c2e680150511001e034809704a90006003825b018e00041e580110d7601a4160827d2bba185c92b80ac802300041e5800704b6009405a806908ea004400a812307ce006413e80d92bba495c97483f90db23f4200cc001000e096c00a8123017a004402b8573004a02d403484750802303460d853702761bec1e288b7126900561d1816100ae01a423a803704fa3034609855b183500460008057018e004401b827d265500460008057018e048c00882c12655004600083e70746001c01280b500d211d413f8261014e577c019828a8003001c12d801104c200dc0908123003a025406a80190d3200540004019800e004413080370246007404a80d501d6048400c888504b6009405a8105003e00541648021005e3f3a010c025016a04140ed8232803f198c0c9401d800e004413080370242048c00c8885039a03e407a80690ac6009405a80c7051605fc096801d015a1ae400f86bb0e5a064c04f86ab02f9007e36e865b00e9007632b8404803300941fd83cf06de001c0088261006e009405a83fb079e00940a980190e5a027c0c58fee8033027c0864015806e01a422884570591004601280b50032004400e80150396054cb52401d8032009405a815306de0112008c011003301a41f78095012e0b12008c06908ea0094493920f00220056012836e8023009404f872d016a054c0088199214d0046396802a800f0b9400c806908ea09fc012801f015a05641788007003a009c01080a30746015c4e092d50ede00541a18e1d0ae1001e034801f004a11d400c80b500220254003827d050a0dac513869d0085) (ReplayFast.packedGroup 4 0x2e00280010a32000c1e98a8b053e002c54380d10e3a1a8411d83bf045d002e0008a87053e00340018a6904760014000851915161c741df84a880130004006839d07a6052c07e9158800700140008a8b00060024543800b08960a7c565814b02c2107c564400b800a00040018009150e1c742cf8a8b15921a848c488d111a646c43d3814b02c2006a004c27f083609fc0008055088a0a7c0548a87151a035c54240038006000453d827f000a00041d1800b058e2a1c004955f1509002e002800107460024964872d0eea004c02f400384fe0014000824715162af400f8021002a2b2444185a111a2234c8d887ff0f4e00749b5835300162a94074834d141a1e2c54a81511ee2000a00ec00500022a2c35085a102c20074543402180022af453284c30002007c393930502c623448d8824f01a1007e13f800108620b1c5328a872abe2b2a00ec727003708ec0bc851680331d4c49140098012036a00bc00d05c9005600683ea801700340054013800a191a008c001064638ec540400b80160702002c013085e000400c8015002609f400b800500220f8c0ac8a6100361a7429d40118022004c13e83c9000a044a00cc0010026110407140158002004c00a844100510056008801304fa005c00a848d27e21a7200ac0130032004413e8017000a))) (q (ReplayFast.packedGroup 3 0xc1c980e9002a032a003c001098609fc00080050006002c05a800915022a2c2cf871d0a5a004c1e6825b0b0a006c56484730d42462400a88cf11a603a441187bb0f4e004425c84bb000e08d4565823b00320a7c1e080ce8037000413f80030012002c05a871d0b3e2ac44038abd079e07540748ac9002b0014000800315022a2c350874e80270014000800900062a040098a8a802300140008003150200242c28a8b152a0044212400b800a09fc0054013817e2b22004c00904fe00141e9800b801a08a2004c2a1000709fc20d8003001600041e984c3000a09fc00083d3001a2a2c0ed8a69045a0584004936b0a01) (q (ReplayFast.packedGroup 1 0x12000c00d0002000c05a4001800e091c00b8000800f000c054400183ce0002002c005001d000e0ec800184fe001c2228001150e000438e859f000e) (ReplayFast.packedGroup 0 0x1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37322 : (runProg 6 (evenMask 217) (s37322,get4 s37322 0) p37322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h40 h60 h63 h64 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s37322 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,Z7379,(R u1 Z3 1)⟩,⟨Z908,Z4556,Z908,Z908⟩,⟨Z1734,(R (R (R Z5390 u20 20) u84 84) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2556 113),Z5864,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z159,Z3763,(R Z7683 u88 88),Z159⟩,⟨Z1167,(R (R Z4790 u20 20) u84 84),Z1167,Z1167⟩,⟨(R Z1920 u103 103),(R Z5495 u107 107),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2771,(R (R Z6612 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u79 Z343 79),Z4023,(R (R (R Z7802 u40 40) u64 64) u104 104),(R u79 Z343 79)⟩,⟨Z1345,(R (R Z4950 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2191,Z5593,Z2191,Z2191⟩,⟨Z2965,(R Z6877 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z565,(R (R Z4308 u20 20) u84 84),Z565,Z565⟩,⟨(R u93 Z1484 93),Z5038,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5710,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3304,(R (R (R Z7151 u40 40) u64 64) u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R (R Z7539 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R Z983 u84 84),(R Z4599 u107 107),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1772,Z5420,Z1772,Z1772⟩,⟨(R u113 Z2604 113),Z6240,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3825,Z7712,(R Z190 u84 84)⟩,⟨Z1203,Z4813,Z1203,Z1203⟩,⟨(R Z1973 u104 104),Z5523,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2795 63),(R Z6712 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4064,Z7820,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1375,Z4970,Z1375,Z1375⟩,⟨Z2246,Z5621,Z2246,Z2246⟩,⟨(R u60 Z3009 60),(R Z6959 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z583 16),Z4395,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1505 29),(R (R Z5323 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5733,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3328,(R (R Z7240 u40 40) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R (R Z7605 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z1095,(R Z4652 u107 107),Z1095,Z1095⟩,⟨Z1826,Z5441,Z1826,Z1826⟩,⟨(R (R Z2676 u84 84) u124 124),Z6408,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z261 14),Z3875,(R (R Z7741 u40 40) u104 104),(R u14 Z261 14)⟩,⟨Z1254,(R Z4841 u103 103),Z1254,Z1254⟩,⟨(R u45 Z2095 45),(R Z5543 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2840,(R (R Z6798 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u14 Z477 14),(R Z4098 u107 107),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1407,Z4991,Z1407,Z1407⟩,⟨Z2281,Z5654,Z2281,Z2281⟩,⟨(R u60 Z3066 60),(R Z7000 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4470,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z5344 u20 20) u84 84) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R Z5774 u107 107),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,(R (R Z7269 u40 40) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R Z7653 u88 88),(R u1 Z101 1)⟩,⟨Z1139,Z4738,Z1139,Z1139⟩,⟨Z1860,Z5469,Z1860,Z1860⟩,⟨Z2734,Z6516,Z2734,Z2734⟩⟩,⟨⟨Z296,(R (R Z3988 u20 20) u84 84),(R (R Z7774 u40 40) u104 104),Z296⟩,⟨Z1315,Z4885,Z1315,Z1315⟩,⟨Z2164,(R Z5564 u103 103),Z2164,Z2164⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6848 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z512,(R (R Z4272 u20 20) u84 84),Z512,Z512⟩,⟨Z1440,(R Z5015 u107 107),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z5678,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7030 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4524 u103 103),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5367 u20 20) u84 84) u107 107),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R Z5819 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,(R Z7334 u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,Z7499,(R u1 Z15 1)⟩,⟨(R Z931 u84 84),Z4564,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1749,(R (R (R Z5397 u20 20) u84 84) u107 107),Z1749,Z1749⟩,⟨(R u49 Z2576 49),Z6048,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3773,(R (R Z7687 u64 64) u88 88),(R Z165 u20 20)⟩,⟨Z1173,(R (R Z4794 u20 20) u84 84),Z1173,Z1173⟩,⟨Z1943,Z5504,Z1943,Z1943⟩,⟨Z2775,(R (R (R Z6628 u40 40) u64 64) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z356,(R Z4028 u107 107),(R (R Z7806 u40 40) u104 104),Z356⟩,⟨Z1351,Z4955,Z1351,Z1351⟩,⟨Z2203,(R Z5600 u103 103),Z2203,Z2203⟩,⟨Z2982,(R Z6883 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z569,Z4336,Z569,Z569⟩,⟨(R u93 Z1489 93),(R Z5045 u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),(R Z5717 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7172 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R (R Z7543 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z988,Z4615,Z988,Z988⟩,⟨Z1788,(R Z5425 u107 107),Z1788,Z1788⟩,⟨(R u113 Z2614 113),Z6352,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3830,Z7720,Z194⟩,⟨Z1210,Z4821,Z1210,Z1210⟩,⟨Z1989,Z5527,Z1989,Z1989⟩,⟨Z2803,Z6729,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z434 65),Z4074,Z7830,(R u65 Z434 65)⟩,⟨Z1384,Z4974,Z1384,Z1384⟩,⟨(R u60 Z2250 60),(R Z5628 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z6974 u40 40) u88 88) u104 104),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z594,Z4407,Z594,Z594⟩,⟨(R u29 Z1509 29),(R (R Z5329 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2467,(R Z5739 u107 107),Z2467,Z2467⟩,⟨Z3337,Z7245,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R (R Z7609 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z1105,Z4666,Z1105,Z1105⟩,⟨Z1833,Z5447,Z1833,Z1833⟩,⟨(R (R Z2680 u84 84) u124 124),Z6440,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z265 14),Z3879,(R (R Z7745 u40 40) u104 104),(R u14 Z265 14)⟩,⟨(R u29 Z1266 29),(R Z4851 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2133 u107 107),Z5547,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2853,(R Z6826 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z489,Z4102,Z489,Z489⟩,⟨Z1411,Z4997,Z1411,Z1411⟩,⟨(R (R Z2291 u107 107) u124 124),Z5658,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7009 u40 40) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),(R Z4483 u103 103),(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u93 Z1581 93),(R (R Z5348 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R Z5789 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3417,Z7279,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R (R (R Z7661 u40 40) u88 88) u104 104),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),(R Z4743 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1867 u104 104),(R Z5475 u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2746,(R Z6532 u64 64),Z2746,Z2746⟩⟩,⟨⟨Z300,Z4000,Z7780,Z300⟩,⟨Z1322,(R (R Z4937 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2175,Z5570,Z2175,Z2175⟩,⟨(R u113 Z2927 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z534 u15 15),(R (R Z4280 u20 20) u84 84),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5021 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),(R Z5683 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3198,(R Z7035 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R Z4530 u107 107),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5373 u20 20) u84 84),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R (R Z5826 u103 103) u107 107),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,(R (R Z7345 u40 40) u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R Z7509 u88 88),(R u65 Z21 65)⟩,⟨Z936,Z4575,Z936,Z936⟩,⟨Z1759,(R (R (R Z5403 u20 20) u84 84) u107 107),Z1759,Z1759⟩,⟨(R u49 Z2586 49),Z6092,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z174,Z3795,Z7702,Z174⟩,⟨Z1191,Z4800,Z1191,Z1191⟩,⟨Z1957,(R Z5513 u103 103),Z1957,Z1957⟩,⟨Z2780,(R Z6652 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z364 16),Z4041,(R (R Z7810 u40 40) u104 104),(R u16 Z364 16)⟩,⟨Z1356,Z4959,Z1356,Z1356⟩,⟨Z2212,Z5606,Z2212,Z2212⟩,⟨(R Z2993 u124 124),Z6915,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z573,Z4352,Z573,Z573⟩,⟨(R u93 Z1495 93),(R (R Z5314 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),Z5721,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7181,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,Z7562,(R u1 Z38 1)⟩,⟨(R u29 Z1056 29),(R (R Z4627 u103 103) u107 107),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5432,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2626,Z6368,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z3859,Z7728,(R u65 Z226 65)⟩,⟨Z1217,Z4827,Z1217,Z1217⟩,⟨(R Z2000 u40 40),Z5533,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2817,Z6753,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z452 65),Z4083,(R Z7842 u64 64),(R u65 Z452 65)⟩,⟨Z1389,Z4980,Z1389,Z1389⟩,⟨(R u60 Z2254 60),Z5634,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z6979 u88 88),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z601,Z4426,Z601,Z601⟩,⟨(R u93 Z1530 93),(R (R Z5333 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z5748,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3352,(R Z7256 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,Z7628,(R u65 Z71 65)⟩,⟨Z1114,(R Z4686 u107 107),Z1114,Z1114⟩,⟨Z1846,Z5455,Z1846,Z1846⟩,⟨(R u49 Z2688 49),(R Z6468 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z277,Z3883,Z7752,Z277⟩,⟨(R u93 Z1287 93),Z4857,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,(R Z5553 u107 107),Z2151,Z2151⟩,⟨Z2867,Z6833,Z2867,Z2867⟩⟩,⟨⟨Z501,Z4116,Z501,Z501⟩,⟨Z1416,Z5003,Z1416,Z1416⟩,⟨(R u45 Z2298 45),(R Z5664 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7014 u40 40) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4506,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5356 u20 20) u84 84),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2515 113),(R Z5796 u107 107),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,Z7287,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3738,(R (R (R Z7665 u40 40) u88 88) u104 104),(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),Z4747,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1871,(R (R Z5482 u103 103) u107 107),Z1871,Z1871⟩,⟨Z2750,(R Z6568 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z323,Z4006,Z7792,Z323⟩,⟨Z1329,(R (R Z4941 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2181,Z5577,Z2181,Z2181⟩,⟨Z2946,(R (R Z6860 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4290 u20 20) u84 84) u107 107),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5027,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5689,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3207,(R Z7106 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4534,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5377 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R Z5838 u107 107),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3503,(R (R Z7354 u40 40) u104 104),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R (R Z7523 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R Z960 u20 20),(R Z4591 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1763,(R (R Z5410 u20 20) u84 84),Z1763,Z1763⟩,⟨(R u49 Z2590 49),Z6192,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z182,Z3813,(R (R Z7708 u40 40) u104 104),Z182⟩,⟨(R Z1196 u88 88),(R Z4805 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1969,Z5517,Z1969,Z1969⟩,⟨Z2784,Z6676,Z2784,Z2784⟩⟩,⟨⟨Z380,(R (R Z4058 u20 20) u84 84),(R (R (R Z7814 u40 40) u64 64) u104 104),Z380⟩,⟨Z1360,Z4964,Z1360,Z1360⟩,⟨Z2242,Z5613,Z2242,Z2242⟩,⟨(R Z2998 u124 124),Z6950,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4378,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1501 29),(R (R Z5318 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),(R Z5727 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3320,Z7223,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R (R Z7580 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R Z4642 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,Z5436,Z1818,Z1818⟩,⟨(R Z2651 u20 20),Z6388,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R (R Z7733 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R Z1224 u20 20),Z4834,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2083,Z5537,Z2083,Z2083⟩,⟨(R Z2836 u103 103),(R Z6767 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4092 u103 103),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1395,Z4984,Z1395,Z1395⟩,⟨(R u60 Z2259 60),(R Z5641 u107 107),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3056 60),Z6989,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z611,(R Z4448 u107 107),Z611,Z611⟩,⟨Z1553,(R (R Z5338 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2493 49),(R Z5766 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3363,(R (R Z7265 u40 40) u104 104),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R Z7640 u88 88),(R u1 Z90 1)⟩,⟨Z1120,Z4714,Z1120,Z1120⟩,⟨Z1853,Z5459,Z1853,Z1853⟩,⟨(R u113 Z2719 113),Z6496,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z289,Z3946,(R (R Z7770 u40 40) u104 104),Z289⟩,⟨Z1304,Z4874,Z1304,Z1304⟩,⟨Z2158,(R Z5559 u103 103),Z2158,Z2158⟩,⟨(R Z2887 u104 104),(R (R Z6840 u40 40) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4260 u20 20) u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1426 60),Z5007,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),(R Z5672 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,Z7019,Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4519,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u16 Z1623 16),(R (R Z5363 u20 20) u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2519 113),(R Z5805 u107 107),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3458,(R Z7291 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7671 u88 88),(R u65 Z129 65)⟩,⟨Z1155,(R (R Z4786 u20 20) u84 84),Z1155,Z1155⟩,⟨(R u45 Z1886 45),Z5489,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2763,Z6596,Z2763,Z2763⟩⟩,⟨⟨(R u79 Z331 79),Z4016,(R (R Z7798 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1336,(R (R Z4945 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2185,Z5588,Z2185,Z2185⟩,⟨Z2956,Z6867,Z2956,Z2956⟩⟩,⟨⟨Z546,(R (R Z4296 u20 20) u84 84),Z546,Z546⟩,⟨(R u29 Z1473 29),(R Z5032 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),(R Z5696 u107 107),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7143,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4546,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5384 u20 20) u84 84) u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z5845,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,(R (R Z7372 u40 40) u104 104),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z7393,(R u1 Z4 1)⟩,⟨Z926,(R Z4559 u103 103),Z926,Z926⟩,⟨Z1735,(R (R (R (R Z5391 u20 20) u84 84) u103 103) u107 107),Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z5988,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3765,(R (R Z7684 u64 64) u88 88),(R Z162 u20 20)⟩,⟨Z1170,(R (R (R Z4791 u20 20) u84 84) u103 103),Z1170,Z1170⟩,⟨Z1924,(R Z5497 u107 107),Z1924,Z1924⟩,⟨Z2772,(R (R Z6616 u40 40) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R Z349 u103 103),Z4024,(R (R Z7803 u40 40) u104 104),(R Z349 u103 103)⟩,⟨Z1347,Z4952,Z1347,Z1347⟩,⟨Z2197,Z5594,Z2197,Z2197⟩,⟨Z2966,Z6879,Z2966,Z2966⟩⟩,⟨⟨(R u16 Z566 16),Z4314,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1485 93),Z5040,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R Z5711 u107 107),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3305,(R Z7162 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R (R Z7540 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R Z984 u84 84),Z4604,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1782,Z5421,Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R (R Z6264 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3826,Z7714,(R Z191 u84 84)⟩,⟨Z1204,Z4814,Z1204,Z1204⟩,⟨(R Z1974 u104 104),(R Z5524 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2796 63),(R (R Z6723 u40 40) u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4066,Z7821,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1380,(R Z4971 u103 103),Z1380,Z1380⟩,⟨Z2247,Z5623,Z2247,Z2247⟩,⟨Z3015,(R Z6971 u88 88),Z3015,Z3015⟩⟩,⟨⟨(R u16 Z584 16),(R Z4399 u107 107),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5325 u20 20) u84 84),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5734,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3331,Z7241,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R (R Z7606 u40 40) u104 104),(R u65 Z64 65)⟩,⟨Z1096,Z4656,Z1096,Z1096⟩,⟨Z1827,Z5443,Z1827,Z1827⟩,⟨(R Z2677 u84 84),Z6416,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u14 Z262 14),Z3876,(R (R Z7742 u40 40) u104 104),(R u14 Z262 14)⟩,⟨(R u29 Z1255 29),Z4845,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z5544,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,Z6804,Z2841,Z2841⟩⟩,⟨⟨(R u14 Z478 14),(R Z4099 u107 107),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1408,Z4992,Z1408,Z1408⟩,⟨Z2283,(R Z5655 u103 103),Z2283,Z2283⟩,⟨(R u60 Z3067 60),(R (R Z7001 u40 40) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4471,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5345 u20 20) u84 84),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2508 113),(R Z5775 u107 107),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,(R (R Z7270 u40 40) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R Z7655 u88 88),(R u1 Z102 1)⟩,⟨Z1140,Z4739,Z1140,Z1140⟩,⟨Z1864,Z5471,Z1864,Z1864⟩,⟨Z2737,Z6520,Z2737,Z2737⟩⟩,⟨⟨(R Z297 u78 78),Z3990,(R (R (R Z7775 u40 40) u64 64) u104 104),(R Z297 u78 78)⟩,⟨Z1316,Z4887,Z1316,Z1316⟩,⟨Z2165,(R Z5566 u107 107),Z2165,Z2165⟩,⟨Z2893,Z6849,Z2893,Z2893⟩⟩,⟨⟨Z522,(R (R Z4273 u20 20) u84 84),Z522,Z522⟩,⟨Z1442,Z5016,Z1442,Z1442⟩,⟨(R u109 Z2316 109),(R Z5680 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3183 u61 61),Z7032,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4526,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1654 u88 88),(R (R Z5368 u20 20) u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),(R Z5821 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3489,(R (R (R Z7335 u40 40) u88 88) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,(R Z7503 u88 88),(R u1 Z18 1)⟩,⟨(R Z932 u84 84),(R Z4567 u107 107),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,(R (R Z5398 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u49 Z2577 49),(R Z6056 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3774,(R (R Z7689 u40 40) u104 104),(R Z166 u20 20)⟩,⟨Z1174,(R (R Z4795 u20 20) u84 84),Z1174,Z1174⟩,⟨(R Z1945 u40 40),Z5509,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2776,Z6636,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z358 16),Z4030,(R (R (R Z7807 u40 40) u64 64) u104 104),(R u16 Z358 16)⟩,⟨Z1353,Z4956,Z1353,Z1353⟩,⟨Z2209,Z5601,Z2209,Z2209⟩,⟨Z2989,(R (R Z6893 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z570 16),(R Z4340 u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1490 93),Z5049,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),Z5718,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7176 u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R (R Z7544 u40 40) u104 104),Z35⟩,⟨Z1042,Z4616,Z1042,Z1042⟩,⟨Z1789,Z5426,Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R Z6356 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,Z7721,(R u1 Z195 1)⟩,⟨Z1211,Z4822,Z1211,Z1211⟩,⟨Z1996,Z5528,Z1996,Z1996⟩,⟨(R u63 Z2804 63),(R (R Z6740 u40 40) u104 104),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4078,(R Z7832 u64 64),(R u65 Z441 65)⟩,⟨Z1385,Z4975,Z1385,Z1385⟩,⟨Z2251,(R Z5630 u103 103),Z2251,Z2251⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6975 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z595,Z4414,Z595,Z595⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5330 u20 20) u84 84),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2473,(R Z5741 u107 107),Z2473,Z2473⟩,⟨Z3339,Z7246,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R (R Z7610 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1107,Z4667,Z1107,Z1107⟩,⟨Z1834,(R Z5448 u107 107),Z1834,Z1834⟩,⟨Z2681,(R Z6452 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u14 Z267 14),Z3880,(R (R Z7746 u40 40) u104 104),(R u14 Z267 14)⟩,⟨(R u29 Z1267 29),Z4852,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,Z5549,Z2136,Z2136⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6827 u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z495,Z4104,Z495,Z495⟩,⟨Z1412,Z4998,Z1412,Z1412⟩,⟨(R (R Z2292 u107 107) u124 124),Z5659,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7010 u40 40) u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4490 u107 107),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z5350 u20 20) u84 84),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2512 113),(R (R Z5790 u103 103) u107 107),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3422,Z7281,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R (R (R Z7662 u40 40) u88 88) u104 104),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),Z4744,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1868,Z5476,Z1868,Z1868⟩,⟨Z2747,(R (R Z6540 u40 40) u104 104),Z2747,Z2747⟩⟩,⟨⟨Z310,Z4002,Z7783,Z310⟩,⟨Z1323,(R (R Z4938 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2176,(R Z5572 u107 107),Z2176,Z2176⟩,⟨(R u113 Z2933 113),(R (R Z6857 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z536,(R (R (R Z4282 u20 20) u84 84) u103 103),Z536,Z536⟩,⟨(R Z1462 u124 124),Z5022,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2322 109),(R Z5685 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3199,(R Z7036 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4531 u107 107),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5374 u20 20) u84 84) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z5828 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,Z7346,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R Z7510 u88 88),(R u65 Z22 65)⟩,⟨Z954,Z4576,Z954,Z954⟩,⟨Z1760,(R (R (R Z5404 u20 20) u84 84) u107 107),Z1760,Z1760⟩,⟨(R u49 Z2587 49),Z6136,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z176,Z3799,(R (R Z7705 u40 40) u104 104),Z176⟩,⟨Z1192,Z4801,Z1192,Z1192⟩,⟨Z1960,Z5514,Z1960,Z1960⟩,⟨Z2781,Z6656,Z2781,Z2781⟩⟩,⟨⟨Z365,Z4042,(R (R (R Z7811 u40 40) u64 64) u104 104),Z365⟩,⟨Z1357,(R Z4960 u107 107),Z1357,Z1357⟩,⟨Z2213,(R Z5609 u103 103),Z2213,Z2213⟩,⟨(R Z2994 u124 124),(R Z6916 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z574,Z4354,Z574,Z574⟩,⟨(R u93 Z1497 93),(R (R Z5315 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z5723,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3316 u124 124),(R (R Z7207 u40 40) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R Z7565 u64 64),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R (R Z4628 u103 103) u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),Z5433,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,(R (R Z6372 u40 40) u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R Z7729 u64 64),(R u65 Z227 65)⟩,⟨Z1221,Z4829,Z1221,Z1221⟩,⟨(R Z2001 u40 40),(R Z5534 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2820,(R (R Z6756 u40 40) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R Z455 u77 77),Z4084,(R Z7845 u64 64),(R Z455 u77 77)⟩,⟨Z1391,Z4981,Z1391,Z1391⟩,⟨Z2255,Z5636,Z2255,Z2255⟩,⟨(R (R Z3051 u107 107) u127 127),(R Z6980 u88 88),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨Z605,Z4432,Z605,Z605⟩,⟨(R u93 Z1531 93),(R (R (R Z5334 u20 20) u84 84) u107 107),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z5759,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3357,(R (R Z7257 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3682,(R Z7629 u64 64),Z87⟩,⟨Z1116,(R Z4687 u107 107),Z1116,Z1116⟩,⟨Z1847,(R Z5456 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R Z6476 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,Z3884,Z7755,Z283⟩,⟨(R u93 Z1292 93),Z4863,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2154,Z5554,Z2154,Z2154⟩,⟨Z2868,Z6834,Z2868,Z2868⟩⟩,⟨⟨Z505,(R (R Z4254 u20 20) u84 84),Z505,Z505⟩,⟨(R u60 Z1417 60),(R Z5004 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),Z5665,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4507,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1606,(R (R (R Z5357 u20 20) u84 84) u107 107),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z5797,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3454,Z7288,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z1148,Z4749,Z1148,Z1148⟩,⟨(R u45 Z1873 45),(R Z5483 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,(R (R Z6572 u40 40) u104 104),Z2754,Z2754⟩⟩,⟨⟨(R Z325 u15 15),Z4007,Z7794,(R Z325 u15 15)⟩,⟨Z1330,(R (R Z4942 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2182,Z5579,Z2182,Z2182⟩,⟨(R u60 Z2947 60),(R (R Z6861 u40 40) u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z541,(R (R Z4293 u20 20) u84 84),Z541,Z541⟩,⟨(R u29 Z1468 29),(R Z5029 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z5691,Z2329,Z2329⟩,⟨Z3208,(R (R (R Z7110 u40 40) u88 88) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5378 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z5839 u107 107),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,(R (R Z7362 u40 40) u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R (R Z7531 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z962,(R Z4592 u103 103),Z962,Z962⟩,⟨Z1765,(R (R Z5413 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R (R Z6204 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z185,Z3816,(R (R Z7709 u40 40) u104 104),Z185⟩,⟨(R Z1197 u88 88),Z4808,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1970,Z5519,Z1970,Z1970⟩,⟨Z2785,Z6680,Z2785,Z2785⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4059 u20 20) u84 84),(R (R Z7815 u40 40) u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1362,Z4967,Z1362,Z1362⟩,⟨Z2243,Z5615,Z2243,Z2243⟩,⟨Z2999,(R (R Z6951 u40 40) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z579,Z4379,Z579,Z579⟩,⟨(R u29 Z1502 29),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5728 u103 103),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3323,(R (R (R Z7230 u40 40) u88 88) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7585,(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R Z4643 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,(R Z5437 u107 107),Z1820,Z1820⟩,⟨Z2660,Z6392,Z2660,Z2660⟩⟩,⟨⟨(R Z244 u77 77),Z3868,Z7734,(R Z244 u77 77)⟩,⟨Z1225,Z4836,Z1225,Z1225⟩,⟨(R u45 Z2084 45),Z5538,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6768,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z472 14),Z4094,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1396,(R Z4985 u107 107),Z1396,Z1396⟩,⟨(R u60 Z2261 60),Z5645,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3060 60),Z6990,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4450,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5340 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),Z5769,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3370,(R (R Z7266 u40 40) u104 104),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7641 u88 88),(R u1 Z91 1)⟩,⟨Z1127,Z4716,Z1127,Z1127⟩,⟨Z1854,Z5460,Z1854,Z1854⟩,⟨(R u113 Z2720 113),Z6500,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,Z3974,(R (R Z7771 u40 40) u104 104),Z292⟩,⟨Z1307,(R Z4876 u103 103),Z1307,Z1307⟩,⟨Z2159,(R (R Z5560 u103 103) u107 107),Z2159,Z2159⟩,⟨(R (R Z2889 u88 88) u104 104),Z6841,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z509,(R (R Z4262 u20 20) u84 84),Z509,Z509⟩,⟨(R u60 Z1429 60),Z5008,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z5674 u107 107),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7024,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4520,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R Z1628 u64 64),(R (R Z5364 u20 20) u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2521 113),Z5807,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3469,(R Z7292 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R Z7674 u88 88),(R u65 Z130 65)⟩,⟨Z1158,(R (R Z4787 u20 20) u84 84),Z1158,Z1158⟩,⟨(R u109 Z1905 109),Z5490,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,(R Z6600 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z332,(R Z4018 u103 103),(R (R Z7799 u40 40) u104 104),Z332⟩,⟨Z1337,(R (R (R Z4946 u20 20) u84 84) u107 107),Z1337,Z1337⟩,⟨Z2186,(R Z5590 u103 103),Z2186,Z2186⟩,⟨(R u60 Z2958 60),Z6870,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4298 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1474 29),(R Z5034 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5698,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7145 u40 40) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z883,Z4547,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5385 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z5848,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3533,(R (R Z7373 u40 40) u104 104),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,Z7395,(R u1 Z5 1)⟩,⟨Z927,(R Z4560 u103 103),Z927,Z927⟩,⟨Z1736,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R (R Z6000 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z163,Z3767,(R Z7685 u88 88),Z163⟩,⟨Z1171,(R (R Z4792 u20 20) u84 84),Z1171,Z1171⟩,⟨Z1931,Z5499,Z1931,Z1931⟩,⟨Z2773,(R (R Z6620 u40 40) u104 104),Z2773,Z2773⟩⟩,⟨⟨Z353,(R Z4026 u107 107),(R (R Z7804 u40 40) u104 104),Z353⟩,⟨Z1348,Z4953,Z1348,Z1348⟩,⟨Z2198,Z5596,Z2198,Z2198⟩,⟨Z2971,(R Z6880 u64 64),Z2971,Z2971⟩⟩,⟨⟨Z567,Z4326,Z567,Z567⟩,⟨(R u93 Z1486 93),(R Z5042 u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5712,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3306,Z7168,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R (R Z7541 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R Z985 u84 84),Z4607,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1783,(R Z5423 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2612 113),Z6276,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3827,Z7715,(R Z192 u84 84)⟩,⟨Z1205,Z4815,Z1205,Z1205⟩,⟨Z1975,Z5525,Z1975,Z1975⟩,⟨Z2797,Z6724,Z2797,Z2797⟩⟩,⟨⟨Z406,Z4068,(R Z7822 u64 64),Z406⟩,⟨Z1382,Z4972,Z1382,Z1382⟩,⟨(R u60 Z2248 60),(R (R Z5626 u103 103) u107 107),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u63 Z3016 63),(R Z6972 u88 88),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z585,Z4402,Z585,Z585⟩,⟨(R u29 Z1507 29),(R (R Z5327 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z5736,Z2435,Z2435⟩,⟨Z3333,Z7243,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R (R Z7607 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z1098,Z4659,Z1098,Z1098⟩,⟨Z1828,Z5445,Z1828,Z1828⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6420 u40 40) u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z263,Z3877,(R (R Z7743 u40 40) u104 104),Z263⟩,⟨(R u29 Z1260 29),Z4847,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2116 109),(R Z5545 u107 107),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2844,(R (R Z6810 u40 40) u104 104),Z2844,Z2844⟩⟩,⟨⟨Z483,(R Z4100 u107 107),Z483,Z483⟩,⟨Z1409,(R Z4994 u103 103),Z1409,Z1409⟩,⟨Z2286,Z5656,Z2286,Z2286⟩,⟨(R u60 Z3068 60),Z7004,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4472,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5346 u20 20) u84 84) u107 107),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2509 113),Z5781,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3390,(R (R (R Z7271 u40 40) u64 64) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R Z7658 u88 88),(R u1 Z103 1)⟩,⟨Z1141,Z4740,Z1141,Z1141⟩,⟨(R Z1865 u104 104),(R Z5473 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2738,Z6524,Z2738,Z2738⟩⟩,⟨⟨(R Z298 u78 78),Z3992,Z7776,(R Z298 u78 78)⟩,⟨Z1317,Z4894,Z1317,Z1317⟩,⟨Z2166,Z5567,Z2166,Z2166⟩,⟨(R u49 Z2895 49),Z6850,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z532,(R (R Z4276 u20 20) u84 84),Z532,Z532⟩,⟨Z1445,Z5017,Z1445,Z1445⟩,⟨(R u109 Z2318 109),(R (R Z5681 u103 103) u107 107),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3195,(R Z7033 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z794 16),Z4527,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1655 u80 80),(R (R Z5369 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),(R (R Z5823 u103 103) u107 107),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3491,(R Z7336 u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R (R (R Z7504 u40 40) u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R Z933 u84 84),(R Z4568 u107 107),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1753,(R (R Z5399 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u49 Z2578 49),(R (R Z6072 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3793,Z7695,(R Z167 u20 20)⟩,⟨Z1186,(R (R Z4797 u20 20) u84 84),Z1186,Z1186⟩,⟨(R Z1946 u40 40),Z5510,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2777,Z6644,Z2777,Z2777⟩⟩,⟨⟨Z359,Z4034,(R (R Z7808 u40 40) u104 104),Z359⟩,⟨Z1354,Z4957,Z1354,Z1354⟩,⟨Z2210,(R Z5602 u107 107),Z2210,Z2210⟩,⟨Z2990,(R Z6905 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z571 16),Z4344,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1492 93),Z5052,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),(R Z5719 u107 107),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7177,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R (R (R Z7545 u40 40) u64 64) u104 104),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),(R Z4623 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1791,Z5427,Z1791,Z1791⟩,⟨(R u113 Z2616 113),Z6360,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3854,Z7724,(R Z218 u13 13)⟩,⟨Z1215,Z4824,Z1215,Z1215⟩,⟨(R Z1998 u40 40),Z5530,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2807 63),Z6748,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4079,Z7838,(R u65 Z446 65)⟩,⟨Z1386,Z4977,Z1386,Z1386⟩,⟨(R u60 Z2252 60),(R Z5632 u107 107),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z6977 u88 88),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z599,Z4415,Z599,Z599⟩,⟨(R u93 Z1527 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5743,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3341,(R (R Z7249 u40 40) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R (R (R Z7611 u40 40) u64 64) u104 104),(R u65 Z69 65)⟩,⟨Z1108,Z4668,Z1108,Z1108⟩,⟨Z1838,Z5449,Z1838,Z1838⟩,⟨(R u49 Z2682 49),(R Z6460 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z270,Z3881,(R (R (R Z7747 u40 40) u64 64) u104 104),Z270⟩,⟨(R u93 Z1281 93),Z4854,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2145,(R Z5551 u103 103),Z2145,Z2145⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z6831 u40 40) u104 104),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z499,Z4114,Z499,Z499⟩,⟨Z1413,Z5000,Z1413,Z1413⟩,⟨(R (R Z2293 u107 107) u124 124),Z5661,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7011 u40 40) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4491 u107 107),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1590 93),(R (R Z5352 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),(R Z5791 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3427,(R Z7282 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R (R (R Z7663 u40 40) u88 88) u104 104),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),(R Z4745 u107 107),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1869 u104 104),Z5479,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2748,Z6560,Z2748,Z2748⟩⟩,⟨⟨Z316,Z4004,(R Z7786 u64 64),Z316⟩,⟨Z1327,(R (R Z4939 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2177,(R Z5573 u107 107),Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R (R Z6858 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4286 u20 20) u84 84),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5023 u107 107),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2323 109),(R Z5687 u107 107),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3205,(R (R Z7087 u40 40) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4532 u107 107),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5375 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5830 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,Z7349,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R (R Z7514 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R Z957 u20 20),Z4583,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1761,(R (R (R Z5406 u20 20) u84 84) u107 107),Z1761,Z1761⟩,⟨(R u49 Z2588 49),(R (R Z6140 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z178,Z3800,(R (R Z7706 u40 40) u104 104),Z178⟩,⟨Z1193,Z4802,Z1193,Z1193⟩,⟨Z1967,(R Z5515 u107 107),Z1967,Z1967⟩,⟨Z2782,Z6664,Z2782,Z2782⟩⟩,⟨⟨(R u16 Z367 16),Z4043,(R (R Z7812 u40 40) u104 104),(R u16 Z367 16)⟩,⟨Z1358,Z4961,Z1358,Z1358⟩,⟨Z2214,Z5610,Z2214,Z2214⟩,⟨(R Z2995 u124 124),(R Z6920 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4356,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5316 u20 20) u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2382,(R Z5725 u103 103),Z2382,Z2382⟩,⟨Z3318,(R Z7214 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R (R (R Z7570 u40 40) u88 88) u104 104),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R Z4635 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1815 u107 107),Z5434,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u60 Z2639 60),Z6376,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,Z7730,(R u65 Z232 65)⟩,⟨(R Z1222 u20 20),(R Z4830 u103 103),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2002 u40 40),Z5535,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6757,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z459,Z4088,Z7849,Z459⟩,⟨Z1392,Z4982,Z1392,Z1392⟩,⟨(R u60 Z2256 60),(R Z5638 u107 107),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3054 60),Z6985,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z606,Z4442,Z606,Z606⟩,⟨(R u93 Z1533 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z5763 u103 103),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3359,Z7259,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z7630,Z88⟩,⟨Z1117,(R Z4688 u107 107),Z1117,Z1117⟩,⟨Z1848,Z5457,Z1848,Z1848⟩,⟨(R u113 Z2713 113),(R Z6480 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,Z3885,Z7757,Z285⟩,⟨(R u93 Z1293 93),Z4871,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z5555,Z2156,Z2156⟩,⟨Z2871,Z6837,Z2871,Z2871⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4256 u20 20) u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1420 60),Z5005,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2302 45),(R Z5666 u107 107),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7016,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4515,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u16 Z1612 16),(R (R Z5358 u20 20) u84 84),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2517 113),(R Z5802 u107 107),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3455,(R Z7289 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R Z7668 u88 88),(R u65 Z127 65)⟩,⟨Z1149,(R (R Z4784 u20 20) u84 84),Z1149,Z1149⟩,⟨(R u45 Z1880 45),(R Z5486 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2757,Z6584,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z328 79),Z4008,(R Z7796 u64 64),(R u79 Z328 79)⟩,⟨Z1333,(R (R Z4943 u20 20) u84 84),Z1333,Z1333⟩,⟨Z2183,Z5582,Z2183,Z2183⟩,⟨(R u60 Z2950 60),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4294 u20 20) u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u29 Z1469 29),(R (R Z5030 u103 103) u107 107),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),(R Z5693 u107 107),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3209,(R (R Z7117 u64 64) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4538,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5380 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R Z5841 u107 107),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,(R (R Z7370 u40 40) u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3586,Z7534,(R u65 Z27 65)⟩,⟨Z979,Z4595,Z979,Z979⟩,⟨Z1770,Z5418,Z1770,Z1770⟩,⟨(R u113 Z2602 113),Z6224,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3817,(R (R Z7710 u40 40) u104 104),(R Z188 u84 84)⟩,⟨(R Z1198 u88 88),Z4809,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1971 u104 104),Z5521,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2786,Z6696,Z2786,Z2786⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4060 u20 20) u84 84),(R (R (R Z7816 u40 40) u64 64) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1368,Z4968,Z1368,Z1368⟩,⟨Z2244,Z5618,Z2244,Z2244⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6952,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z580,Z4384,Z580,Z580⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R Z5321 u20 20) u84 84) u107 107),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2393 45),(R Z5730 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3325,(R Z7234 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R (R Z7589 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),(R Z4644 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1821,Z5438,Z1821,Z1821⟩,⟨Z2666,Z6396,Z2666,Z2666⟩⟩,⟨⟨Z247,Z3873,Z7735,Z247⟩,⟨(R Z1226 u20 20),Z4838,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u45 Z2089 45),Z5540,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6771 u40 40) u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z475,Z4095,Z475,Z475⟩,⟨Z1401,Z4986,Z1401,Z1401⟩,⟨(R u60 Z2262 60),Z5648,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3061 60),(R (R Z6993 u40 40) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4462,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5341 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z5770,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,(R (R Z7267 u40 40) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R (R (R Z7644 u40 40) u88 88) u104 104),(R u1 Z92 1)⟩,⟨Z1128,(R (R Z4735 u20 20) u84 84),Z1128,Z1128⟩,⟨Z1858,Z5466,Z1858,Z1858⟩,⟨(R u113 Z2726 113),(R (R Z6504 u40 40) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3976,(R (R Z7772 u40 40) u104 104),(R Z294 u78 78)⟩,⟨Z1309,(R Z4879 u103 103),Z1309,Z1309⟩,⟨Z2160,(R Z5561 u103 103),Z2160,Z2160⟩,⟨(R (R Z2890 u88 88) u104 104),Z6842,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4266 u20 20) u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1432 60),Z5010,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2313 109),Z5675,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7026 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4522 u103 103),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1639,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1639,Z1639⟩,⟨Z2522,Z5809,Z2522,Z2522⟩,⟨Z3470,(R (R Z7312 u40 40) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z139,Z3760,(R Z7676 u88 88),Z139⟩,⟨Z1160,(R (R Z4788 u20 20) u84 84),Z1160,Z1160⟩,⟨(R u109 Z1906 109),Z5492,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R (R Z6604 u40 40) u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z334 79),(R Z4019 u103 103),(R (R Z7800 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1342,(R (R Z4947 u20 20) u84 84),Z1342,Z1342⟩,⟨Z2187,Z5591,Z2187,Z2187⟩,⟨(R u60 Z2959 60),Z6872,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4300 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1477 29),(R Z5036 u107 107),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z5700,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7148 u40 40) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4548,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,(R (R Z5386 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z5853 u107 107),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3536,(R (R Z7375 u40 40) u104 104),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3548,(R (R Z7493 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R Z930 u84 84),Z4563,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1737,(R (R (R Z5393 u20 20) u84 84) u103 103),Z1737,Z1737⟩,⟨Z2575,(R Z6028 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z164 u20 20),Z3769,(R (R Z7686 u64 64) u88 88),(R Z164 u20 20)⟩,⟨Z1172,(R (R (R Z4793 u20 20) u84 84) u107 107),Z1172,Z1172⟩,⟨Z1942,Z5501,Z1942,Z1942⟩,⟨Z2774,(R (R Z6624 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u16 Z355 16),(R Z4027 u107 107),(R (R Z7805 u40 40) u104 104),(R u16 Z355 16)⟩,⟨Z1349,Z4954,Z1349,Z1349⟩,⟨Z2199,Z5598,Z2199,Z2199⟩,⟨Z2979,Z6881,Z2979,Z2979⟩⟩,⟨⟨Z568,Z4332,Z568,Z568⟩,⟨(R u93 Z1488 93),(R Z5043 u107 107),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5715,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3310,(R Z7169 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R (R Z7542 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R Z986 u84 84),Z4608,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1787,Z5424,Z1787,Z1787⟩,⟨(R u113 Z2613 113),Z6280,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3829,Z7716,(R Z193 u84 84)⟩,⟨Z1209,(R Z4818 u103 103),Z1209,Z1209⟩,⟨(R Z1976 u104 104),(R Z5526 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2801 63),Z6728,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4070,Z7828,(R u1 Z408 1)⟩,⟨Z1383,(R Z4973 u107 107),Z1383,Z1383⟩,⟨Z2249,(R Z5627 u103 103),Z2249,Z2249⟩,⟨(R u63 Z3018 63),(R Z6973 u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z593,Z4406,Z593,Z593⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5328 u20 20) u84 84),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5738 u107 107),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3335,Z7244,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R (R Z7608 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1102,Z4660,Z1102,Z1102⟩,⟨Z1832,(R Z5446 u103 103),Z1832,Z1832⟩,⟨(R (R Z2679 u84 84) u124 124),Z6432,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z264 14),Z3878,(R (R Z7744 u40 40) u104 104),(R u14 Z264 14)⟩,⟨(R u29 Z1261 29),Z4850,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2128 109),Z5546,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2847,(R (R (R Z6821 u40 40) u88 88) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z488,Z4101,Z488,Z488⟩,⟨Z1410,(R Z4996 u107 107),Z1410,Z1410⟩,⟨(R (R Z2289 u107 107) u124 124),(R Z5657 u107 107),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R u60 Z3072 60),Z7007,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4475,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u93 Z1580 93),(R (R Z5347 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z5784,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3413,Z7275,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,(R (R (R Z7660 u40 40) u88 88) u104 104),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),Z4742,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1866 u104 104),Z5474,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2742,Z6528,Z2742,Z2742⟩⟩,⟨⟨(R Z299 u78 78),Z3994,Z7778,(R Z299 u78 78)⟩,⟨Z1321,Z4899,Z1321,Z1321⟩,⟨Z2174,Z5568,Z2174,Z2174⟩,⟨(R u113 Z2921 113),Z6854,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4278 u20 20) u84 84),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1451,Z5019,Z1451,Z1451⟩,⟨(R u109 Z2319 109),(R Z5682 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3196,Z7034,Z3196,Z3196⟩⟩,⟨⟨(R u16 Z797 16),Z4528,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5371 u20 20) u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R (R Z5824 u103 103) u107 107),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3495,(R Z7341 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R Z7505 u88 88),(R u65 Z20 65)⟩,⟨Z934,Z4572,Z934,Z934⟩,⟨Z1756,(R (R Z5401 u20 20) u84 84),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z6084,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z172,Z3794,(R (R Z7697 u40 40) u104 104),Z172⟩,⟨Z1187,Z4799,Z1187,Z1187⟩,⟨(R Z1948 u40 40),Z5511,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2778,Z6648,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z361 16),Z4035,(R (R Z7809 u40 40) u104 104),(R u16 Z361 16)⟩,⟨Z1355,(R Z4958 u103 103),Z1355,Z1355⟩,⟨Z2211,Z5603,Z2211,Z2211⟩,⟨Z2991,(R (R Z6909 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z572 16),(R Z4347 u107 107),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1493 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z5720,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3314 u127 127),(R (R Z7180 u40 40) u104 104),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,Z7547,(R u1 Z37 1)⟩,⟨(R u29 Z1050 29),(R (R Z4626 u103 103) u107 107),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1812 u103 103) u107 107),Z5429,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2617 113),Z6364,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,Z7727,(R u65 Z221 65)⟩,⟨Z1216,Z4826,Z1216,Z1216⟩,⟨(R Z1999 u40 40),Z5532,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2810,(R Z6752 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z447 65),Z4080,Z7840,(R u65 Z447 65)⟩,⟨Z1388,Z4979,Z1388,Z1388⟩,⟨Z2253,Z5633,Z2253,Z2253⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z6978 u88 88),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z600,Z4416,Z600,Z600⟩,⟨(R u93 Z1528 93),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2484 u80 80),Z5745,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3351,Z7255,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,Z7614,(R u65 Z70 65)⟩,⟨Z1111,(R Z4679 u107 107),Z1111,Z1111⟩,⟨(R Z1840 u40 40),Z5454,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2687 49),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z276,Z3882,Z7748,Z276⟩,⟨(R u93 Z1286 93),Z4855,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,Z5552,Z2150,Z2150⟩,⟨(R (R Z2865 u40 40) u64 64),Z6832,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z500,Z4115,Z500,Z500⟩,⟨Z1414,Z5002,Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z5663,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7013 u40 40) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4492 u107 107),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5353 u20 20) u84 84),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2514 113),(R Z5794 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3451,(R Z7286 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R (R (R Z7664 u40 40) u88 88) u104 104),(R u65 Z118 65)⟩,⟨Z1146,Z4746,Z1146,Z1146⟩,⟨(R Z1870 u104 104),(R Z5481 u103 103),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2749,Z6564,Z2749,Z2749⟩⟩,⟨⟨(R Z321 u15 15),Z4005,(R Z7790 u64 64),(R Z321 u15 15)⟩,⟨Z1328,(R (R Z4940 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2178,(R Z5575 u107 107),Z2178,Z2178⟩,⟨Z2942,(R (R Z6859 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z538 u15 15),(R (R Z4288 u20 20) u84 84),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5025,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),Z5688,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,(R (R Z7099 u40 40) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4533,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5376 u20 20) u84 84) u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R Z5833 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3501,Z7351,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,Z7519,(R u65 Z24 65)⟩,⟨(R Z959 u20 20),Z4584,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1762,(R (R Z5408 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u49 Z2589 49),Z6180,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z180,Z3811,(R (R Z7707 u40 40) u104 104),Z180⟩,⟨(R Z1195 u88 88),Z4804,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1968,Z5516,Z1968,Z1968⟩,⟨Z2783,Z6668,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z370 16),Z4044,(R (R Z7813 u40 40) u104 104),(R u16 Z370 16)⟩,⟨Z1359,Z4962,Z1359,Z1359⟩,⟨Z2215,Z5612,Z2215,Z2215⟩,⟨(R Z2996 u124 124),(R (R Z6924 u40 40) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4364,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1500,(R (R Z5317 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R (R Z5726 u103 103) u107 107),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3319,(R (R Z7219 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R (R Z7577 u64 64) u88 88),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R Z4636 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5435 u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u60 Z2645 60),Z6384,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3864,(R Z7732 u64 64),(R u65 Z233 65)⟩,⟨(R Z1223 u20 20),Z4831,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2003,(R Z5536 u107 107),Z2003,Z2003⟩,⟨(R Z2835 u127 127),Z6759,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4091 u103 103),(R Z7851 u64 64),(R u14 Z465 14)⟩,⟨Z1394,(R Z4983 u103 103),Z1394,Z1394⟩,⟨(R u60 Z2258 60),(R Z5639 u107 107),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3055 60),Z6986,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z607,Z4444,Z607,Z607⟩,⟨(R u93 Z1535 93),(R (R Z5336 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),(R Z5764 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3361,Z7262,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R (R (R Z7635 u40 40) u88 88) u104 104),(R u1 Z89 1)⟩,⟨Z1119,Z4704,Z1119,Z1119⟩,⟨Z1852,(R Z5458 u107 107),Z1852,Z1852⟩,⟨(R u113 Z2714 113),(R Z6484 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z286,Z3886,(R (R Z7769 u40 40) u104 104),Z286⟩,⟨(R u93 Z1299 93),Z4872,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,Z5557,Z2157,Z2157⟩,⟨Z2877,Z6839,Z2877,Z2877⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4258 u20 20) u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1423 60),(R Z5006 u107 107),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2303 45),Z5667,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7017,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4516,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u16 Z1620 16),(R (R Z5359 u20 20) u84 84),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2518 113),(R Z5803 u107 107),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3456,Z7290,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7669 u88 88),(R u65 Z128 65)⟩,⟨Z1154,(R (R Z4785 u20 20) u84 84),Z1154,Z1154⟩,⟨(R u45 Z1885 45),(R Z5488 u107 107),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2762,Z6588,Z2762,Z2762⟩⟩,⟨⟨Z329,Z4012,(R (R Z7797 u40 40) u104 104),Z329⟩,⟨Z1335,(R (R (R Z4944 u20 20) u84 84) u103 103),Z1335,Z1335⟩,⟨Z2184,Z5587,Z2184,Z2184⟩,⟨Z2952,Z6863,Z2952,Z2952⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4295 u20 20) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u29 Z1470 29),(R Z5031 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R Z5694 u107 107),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7120 u40 40) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4539,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5383 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z5843,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,(R (R Z7371 u40 40) u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,Z7535,(R u65 Z28 65)⟩,⟨Z980,Z4596,Z980,Z980⟩,⟨Z1771,Z5419,Z1771,Z1771⟩,⟨(R u113 Z2603 113),(R Z6232 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z189,Z3823,(R (R (R Z7711 u40 40) u64 64) u104 104),Z189⟩,⟨(R Z1199 u88 88),Z4811,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1972 u104 104),Z5522,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4062,(R (R (R Z7817 u40 40) u64 64) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1369,Z4969,Z1369,Z1369⟩,⟨(R u60 Z2245 60),Z5620,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6956,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4391 u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1504 29),(R (R Z5322 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5732 u107 107),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3327,Z7239,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R (R Z7597 u40 40) u104 104),(R u65 Z62 65)⟩,⟨Z1091,(R Z4651 u107 107),Z1091,Z1091⟩,⟨Z1822,Z5439,Z1822,Z1822⟩,⟨(R Z2675 u124 124),(R Z6400 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u14 Z256 14),Z3874,Z7739,(R u14 Z256 14)⟩,⟨(R Z1227 u20 20),Z4840,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u45 Z2090 45),Z5542,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6772,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z476 14),Z4096,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1406,Z4989,Z1406,Z1406⟩,⟨Z2279,Z5653,Z2279,Z2279⟩,⟨(R u60 Z3062 60),Z6999,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4464,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5342 u20 20) u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2506 113),Z5772,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,(R (R Z7268 u40 40) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R (R (R Z7652 u40 40) u88 88) u104 104),(R u1 Z100 1)⟩,⟨Z1131,Z4737,Z1131,Z1131⟩,⟨Z1859,Z5468,Z1859,Z1859⟩,⟨Z2731,Z6508,Z2731,Z2731⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z3986 u20 20) u84 84),(R (R Z7773 u40 40) u104 104),(R Z295 u78 78)⟩,⟨Z1310,(R Z4881 u103 103),Z1310,Z1310⟩,⟨Z2162,(R Z5562 u103 103),Z2162,Z2162⟩,⟨(R (R Z2891 u88 88) u104 104),Z6846,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4270 u20 20) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1434 u20 20),Z5012,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2314 109),Z5676,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7028,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4523 u103 103),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1645,(R (R Z5366 u20 20) u84 84),Z1645,Z1645⟩,⟨(R u49 Z2523 49),(R (R Z5817 u103 103) u107 107),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3472,(R (R Z7324 u40 40) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R (R Z7681 u64 64) u88 88),Z141⟩,⟨Z1161,(R (R Z4789 u20 20) u84 84),Z1161,Z1161⟩,⟨(R u109 Z1917 109),(R Z5494 u107 107),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,(R (R Z6608 u40 40) u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u79 Z340 79),Z4022,(R (R Z7801 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1344,(R (R Z4948 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2188,(R Z5592 u107 107),Z2188,Z2188⟩,⟨(R u60 Z2962 60),(R Z6873 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z562 u107 107),(R (R Z4306 u20 20) u84 84),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5037,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2335 45),(R Z5709 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7150 u40 40) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z907 u20 20),Z4555,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1723,(R (R Z5388 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R Z5855 u107 107),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,(R (R (R Z7376 u40 40) u64 64) u104 104),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37322 ok37322)
