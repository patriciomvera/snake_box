import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s21963 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918813496337596432) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 1130531059214909452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 7305649321597894688782) (lf 57729259970569) (lf 57729259970569)) (lf 8389566549)) (node (node (lf 84122371432581) (lf 123157516910646) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154485265) (lf 138001863180320) (lf 3154485265) (lf 3154485265)) (node (lf 119311307415701) (lf 8781478923887937257494) (lf 119311307415701) (lf 119311307415701)) (lf 3187075)) (node (node (lf 270353) (lf 7822203208151649861676) (lf 270353) (lf 270353)) (node (lf 9076653869361651826838) (lf 1130534361507938372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054863) (lf 8560118002699601379364) (lf 6376054863) (lf 6376054863)) (lf 3277145)) (node (node (lf 48929945329673) (lf 954868679756595264) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228243487) (lf 7231862342004387381256) (lf 4228243487) (lf 4228243487)) (node (lf 16577781927) (lf 7969885260326791331908) (lf 16577781927) (lf 16577781927)) (lf 819749701120606252))) (node (node (node (lf 1597587) (lf 7527046284777389129752) (lf 1597587) (lf 1597587)) (node (lf 466981) (lf 1130512367651176462) (lf 466981) (lf 466981)) (node (lf 130306960629957) (lf 6051207677487115059220) (lf 130306960629957) (lf 130306960629957)) (lf 7986667575)) (node (node (lf 9887797105876965343236) (lf 13690847308) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282405043) (lf 1130512369127571492) (lf 12282405043) (lf 12282405043)) (node (lf 103367511405016791359471638) (lf 891802890870751264) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 94565516820524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466969) (lf 140754334302278) (lf 466969) (lf 466969)) (node (lf 140752589652184) (lf 8560262117887677497380) (lf 140752589652184) (lf 140752589652184)) (lf 3408249)) (node (node (lf 828746454143238280) (lf 123151745466440) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 7969876220142187741192) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726091) (lf 8560262136579375169606) (lf 15906726091) (lf 15906726091)) (lf 13087146062))) (node (node (node (lf 10000375941) (lf 10603905054) (lf 10000375941) (lf 10000375941)) (node (lf 4094009357) (lf 891797948303196180) (lf 4094009357) (lf 4094009357)) (node (lf 5302231057) (lf 7305793440084505690132) (lf 5302231057) (lf 5302231057)) (lf 7047159865)) (node (node (lf 43432789811215) (lf 16912449648) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025317) (lf 891803996086911014) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034163412) (lf 1098986069003108384) (lf 15034163412) (lf 15034163412)) (lf 3227943)) (node (node (lf 47830836387863) (lf 954858784151896110) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 1071986464089030764) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 8560172046994641551398) (lf 1925283) (lf 1925283)) (lf 10939924496)) (node (node (lf 999886538786652302) (lf 1130494775062216712) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115943859833552900) (lf 9003056017858387312648) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9298226494919463764140) (lf 9003056061838852423768) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 6346391609265000529936))) (node (node (node (lf 9597689991) (lf 11677532206) (lf 9597689991) (lf 9597689991)) (node (lf 7449468943) (lf 1130512368188047382) (lf 7449468943) (lf 7449468943)) (node (lf 5839167571) (lf 1071939182068498454) (lf 5839167571) (lf 5839167571)) (lf 141304224653501)) (node (node (lf 1187857) (lf 819741999371829278) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 1130512370469748792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056403) (lf 1108013059601661984) (lf 2056403) (lf 2056403)) (lf 3162439)) (node (node (lf 819738705199775878) (lf 1008905279020580916) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8389140541) (lf 7969660047360073564168) (lf 8389140541) (lf 8389140541)) (node (lf 16443547813) (lf 9076680890955053170744) (lf 16443547813) (lf 16443547813)) (lf 1597512)) (node (node (lf 1351843) (lf 1130538755527983112) (lf 1351843) (lf 1351843)) (node (lf 126457193447558) (lf 8707745985290935238668) (lf 126457193447558) (lf 126457193447558)) (lf 7584211049) (lf 783705505234534416)))) (node (node (node (node (lf 1106053) (lf 1134986279256981520) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 1130534357749841932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 9002749776382260445198) (lf 57730333745161) (lf 57730333745161)) (lf 134706483601589)) (node (node (lf 83572078723204) (lf 12885540928) (lf 83572078723204) (lf 83572078723204)) (node (lf 925743) (lf 138004279394336) (lf 925743) (lf 925743)) (node (lf 8117540287063797563540) (lf 9076689879462610255894) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3260675)) (node (node (lf 79724123619464) (lf 864785691690139692) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655861) (lf 972886381565771846) (lf 3825655861) (lf 3825655861)) (node (lf 6375989279) (lf 1153022670682914852) (lf 6375989279) (lf 6375989279)) (lf 3514795)) (node (node (lf 48932092911641) (lf 954868681635692608) (lf 48932092911641) (lf 48932092911641)) (node (lf 12953575599) (lf 9076536749378697986056) (lf 12953575599) (lf 12953575599)) (node (lf 7584161865) (lf 9076689904751377694788) (lf 7584161865) (lf 7584161865)) (lf 864786796906020910))) (node (node (node (lf 2483101701) (lf 7084360455804573614104) (lf 2483101701) (lf 2483101701)) (node (lf 466953) (lf 1062934733740933134) (lf 466953) (lf 466953)) (node (lf 990904631520952460) (lf 882786895388737556) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577872054)) (node (node (lf 112709673787531) (lf 14227767374) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953267) (lf 1062939682415673380) (lf 16308953267) (lf 16308953267)) (node (lf 5973401685) (lf 1107975676205760544) (lf 5973401685) (lf 5973401685)) (lf 3293455)) (node (node (lf 99516071190675) (lf 1008900880974135340) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703129) (lf 1130533263338471512) (lf 106115288703129) (lf 106115288703129)) (node (lf 106994141370981130044981282) (lf 9076770951952484466724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3219847)) (node (node (lf 972878684850651272) (lf 1008922871206690900) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 140750441906360) (lf 9076680864566774104072) (lf 140750441906360) (lf 140750441906360)) (node (lf 68727060930637) (lf 1153040265150922822) (lf 68727060930637) (lf 68727060930637)) (lf 86871082516496))) (node (node (node (lf 13221666949) (lf 95669054717996) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 1071941933398343700) (lf 130303739125901) (lf 130303739125901)) (node (lf 7584096335) (lf 9076689878363098628116) (lf 7584096335) (lf 7584096335)) (lf 1693418338057388088)) (node (node (lf 81605370723245044590043142) (lf 774706002561171486) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 6936804533563976614036) (lf 1044926383417786406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778323) (lf 1044943972181000224) (lf 778323) (lf 778323)) (lf 3522875)) (node (node (lf 84023517438318590189256710) (lf 95665028448302) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564843) (lf 1108015258624950299) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 9076689888258703278118) (lf 7047258181) (lf 7047258181)) (lf 79170608848912)) (node (node (lf 18144022437905) (lf 1130511267736879112) (lf 18144022437905) (lf 18144022437905)) (node (lf 954875284410613892) (lf 9076861008551869251592) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584210991) (lf 9076897081329353392216) (lf 7584210991) (lf 7584210991)) (lf 711647910793822224))) (node (node (node (lf 10134610055) (lf 11677859886) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971431) (lf 1062934734277804054) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 6789140491931134230550) (lf 64327403610181) (lf 64327403610181)) (lf 210014640652382)) (node (node (lf 1140973577) (lf 864777995645616158) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957927) (lf 1071957876786708536) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956932425629850) (lf 1108019656671526944) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293511)) (node (node (lf 18143619768341) (lf 864791191529979958) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559221) (lf 7231799291609604079624) (lf 12953559221) (lf 12953559221)) (node (lf 7047274535) (lf 1153030368606601272) (lf 7047274535) (lf 7047274535)) (lf 14228414548)) (node (node (lf 1351717) (lf 698140415009931276) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 6051198666989325418510) (lf 40136939708425) (lf 40136939708425)) (lf 7584194665) (lf 8264952072126085890064)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (node (lf 2617548809) (lf 85221680873486) (lf 2617548809) (lf 2617548809)) (node (lf 1679437) (lf 9076680867865308987406) (lf 1679437) (lf 1679437)) (lf 1135041812513980628)) (node (node (lf 1006739467) (lf 138551351017536) (lf 1006739467) (lf 1006739467)) (node (lf 368657) (lf 135250333057056) (lf 368657) (lf 368657)) (node (lf 9003002018649834291348) (lf 9076770944255903072278) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178761)) (node (node (lf 1204243) (lf 918828887084433452) (lf 1204243) (lf 1204243)) (node (lf 466999) (lf 1062958374113345606) (lf 466999) (lf 466999)) (node (lf 6510288929) (lf 8707745998485074772004) (lf 6510288929) (lf 6510288929)) (lf 3162479)) (node (node (lf 119307280507029) (lf 112155421147208) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819226783) (lf 8560036922513145774088) (lf 12819226783) (lf 12819226783)) (node (lf 15638249700) (lf 9076770969544670511172) (lf 15638249700) (lf 15638249700)) (lf 107214061289518))) (node (node (node (lf 4630618117) (lf 1134990677303214104) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 1107970730014720014) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097415308) (lf 1107966880112705556) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7986913369)) (node (node (lf 112711552868493) (lf 14227783764) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 1130537657895387172) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401673) (lf 891813885987192864) (lf 5973401673) (lf 5973401673)) (lf 3162391)) (node (node (lf 117108257235077) (lf 819750794927980590) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532897432) (lf 1062977065811017832) (lf 105565532897432) (lf 105565532897432)) (node (lf 1876163) (lf 9076843009546522525732) (lf 1876163) (lf 1876163)) (lf 3441021)) (node (node (lf 1269899) (lf 1130480481410842632) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 8707754990291166740488) (lf 1630403) (lf 1630403)) (node (lf 110016382146554406048989228) (lf 9076843028238220197958) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 100065222246416))) (node (node (node (lf 1543577607) (lf 112161729380396) (lf 1543577607) (lf 1543577607)) (node (lf 846771849111306380) (lf 738675561106538518) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167980561) (lf 9076861015148939018260) (lf 5167980561) (lf 5167980561)) (lf 2056427)) (node (node (lf 96216999387271) (lf 9297933719155262193694) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 1071947981182058534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 1107994367903711264) (lf 1810635) (lf 1810635)) (lf 3522881)) (node (node (lf 87421443301511) (lf 7084369478396991160372) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466523) (lf 1108016360619688046) (lf 1466523) (lf 1466523)) (node (lf 15906709733) (lf 8707908129171172032550) (lf 15906709733) (lf 15906709733)) (lf 10940039198)) (node (node (lf 53328528793617) (lf 1044920334828765192) (lf 53328528793617) (lf 53328528793617)) (node (lf 1630279) (lf 1107962482066194444) (lf 1630279) (lf 1630279)) (node (lf 16040935654) (lf 9076870068527682142312) (lf 16040935654) (lf 16040935654)) (lf 6420241635954756255760))) (node (node (node (lf 13355901063) (lf 116560312827956) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 140754333909014) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 8560027923010472411158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1720439936224313406)) (node (node (lf 139279) (lf 86867190546462) (lf 139279) (lf 139279)) (node (lf 101717107859607) (lf 1130512371275055172) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 8560036937906308562980) (lf 15101305045) (lf 15101305045)) (lf 3211601)) (node (node (lf 31338296188951) (lf 100063074910262) (lf 31338296188951) (lf 31338296188951)) (node (lf 16980091061) (lf 828737101985218568) (lf 16980091061) (lf 16980091061)) (node (lf 16040927463) (lf 9076770962947600744504) (lf 16040927463) (lf 16040927463)) (lf 15033983072)) (node (node (lf 125906229436549) (lf 1130493675819008012) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 8781325797102559870990) (lf 57730333745223) (lf 57730333745223)) (lf 16577896691) (lf 864770298527350800)))) (node (node (node (node (lf 1597575) (lf 116558433779736) (lf 1597575) (lf 1597575)) (node (lf 860199) (lf 828747553117241358) (lf 860199) (lf 860199)) (node (lf 59928551661581) (lf 8560262105793049591822) (lf 59928551661581) (lf 59928551661581)) (lf 1135041811574325428)) (node (node (lf 13624270987) (lf 704584) (lf 13624270987) (lf 13624270987)) (node (lf 532497) (lf 828752501791981604) (lf 532497) (lf 532497)) (node (lf 65426780905495) (lf 9076861016248450646038) (lf 65426780905495) (lf 65426780905495)) (lf 3178765)) (node (node (lf 14161191059) (lf 918828887218683948) (lf 14161191059) (lf 14161191059)) (node (lf 466997) (lf 1098987171132375110) (lf 466997) (lf 466997)) (node (lf 123709958095064) (lf 8781541981979301953572) (lf 123709958095064) (lf 123709958095064)) (lf 3342703)) (node (node (lf 101715094446217) (lf 123151745400904) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806208975238779568160) (lf 7305739390291907379208) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908966) (lf 9003056050843736145988) (lf 1908966) (lf 1908966)) (lf 105564055928896))) (node (node (node (lf 9463472261) (lf 10603790366) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 747682760227078164) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 7969732111551181389844) (lf 61028197523471) (lf 61028197523471)) (lf 7986683961)) (node (node (lf 918828891648401546) (lf 917590) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101716973740181) (lf 828753601303609382) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288921) (lf 140749836845088) (lf 6510288921) (lf 6510288921)) (lf 3440927)) (node (node (lf 954846693886673028) (lf 8265006131814288850990) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516147) (lf 1130537662458789992) (lf 516147) (lf 516147)) (node (lf 1892547) (lf 7231952430489609371686) (lf 1892547) (lf 1892547)) (lf 3441023)) (node (node (lf 86441664369572614550798350) (lf 85221278220296) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 8560262102494514708488) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135037413930598604) (lf 9076897071433748742214) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 9664315408))) (node (node (node (lf 2617368583) (lf 123156845821996) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763625100) (lf 1130504671606538262) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12396716463577138528272) (lf 891795194289324054) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 1711436585662906428)) (node (node (lf 783705509597364358) (lf 810734799177547806) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772698647) (lf 140754334040102) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 1098997064119549984) (lf 1827019) (lf 1827019)) (lf 3227973)) (node (node (lf 100615985488007) (lf 7822284277342989189172) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 666607513789169672) (lf 2056347) (lf 2056347)) (node (lf 16443613413) (lf 1153049059096592422) (lf 16443613413) (lf 16443613413)) (lf 12080930868)) (node (node (lf 53330676293657) (lf 1071941932593037320) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821735768159698950) (lf 8560027917512914272268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040902830) (lf 9076897092324469669996) (lf 16040902830) (lf 16040902830)) (lf 774698308261478416))) (node (node (node (lf 4899086345) (lf 138550545711156) (lf 4899086345) (lf 4899086345)) (node (lf 1071961176664227982) (lf 137999849668640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 8560036930209727168534) (lf 134704470319301) (lf 134704470319301)) (lf 141304157438144)) (node (node (lf 2214731789) (lf 954849988193189918) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 1130531062973005892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353237) (lf 1153012775078117412) (lf 16980353237) (lf 16980353237)) (lf 3424597)) (node (node (lf 18143619751945) (lf 100063075024950) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592287) (lf 1044909887320227848) (lf 4362592287) (lf 4362592287)) (node (lf 16577847527) (lf 9076843020541638803512) (lf 16577847527) (lf 16577847527)) (lf 783715955963707422)) (node (node (lf 1026919682161262724) (lf 882790748511567884) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028805) (lf 1107963581577822222) (lf 7047028805) (lf 7047028805)) (lf 16577880243) (lf 79170072281104))))) (node (node (node (node (node (lf 90119) (lf 9298077826646756917264) (lf 90119) (lf 90119)) (node (lf 100617059360903) (lf 1062934733606715404) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047159881) (lf 7969732108252646506510) (lf 7047159881) (lf 7047159881)) (lf 8389566517)) (node (node (lf 684626317392527492) (lf 12214730806) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7583686701) (lf 138001997414432) (lf 7583686701) (lf 7583686701)) (node (lf 134704738771093) (lf 7969885235038023893014) (lf 134704738771093) (lf 134704738771093)) (lf 3195139)) (node (node (lf 79724190736521) (lf 783720898934194220) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 1130537660042870852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 8707691955289546227748) (lf 778327) (lf 778327)) (lf 3318163)) (node (node (lf 48932092846101) (lf 1008911876090347584) (lf 48932092846101) (lf 48932092846101)) (node (lf 516143) (lf 7305649318299359805448) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 8560181070686570725444) (lf 15503777959) (lf 15503777959)) (lf 918841537910636588))) (node (node (node (lf 7158066364012550996100) (lf 9297933715856727310360) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303113) (lf 972862741193359374) (lf 303113) (lf 303113)) (node (lf 121509793800333) (lf 6789077440436839301140) (lf 121509793800333) (lf 121509793800333)) (lf 7986667575)) (node (node (lf 81000834017446539126980612) (lf 116561923440716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 1130522264732368932) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 972867685371379744) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211535)) (node (node (lf 1220629) (lf 1135001672419491884) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 1044953871208480856) (lf 106115288719541) (lf 106115288719541)) (node (lf 843877) (lf 8707836070477622345764) (lf 843877) (lf 843877)) (lf 3424633)) (node (node (lf 972861642219094152) (lf 123152819290184) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231151800) (lf 8560172030501967134728) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943819) (lf 8781623065464292442182) (lf 16040943819) (lf 16040943819)) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 123155906297886) (lf 11074117765) (lf 11074117765)) (node (lf 7315234829) (lf 1044920335634071572) (lf 7315234829) (lf 7315234829)) (node (lf 6510207049) (lf 8560172037099036901396) (lf 6510207049) (lf 6510207049)) (lf 1693418338862825560)) (node (node (lf 43433863667727) (lf 6715389548831227346974) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460773) (lf 1130512369261789222) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564360344) (lf 1107993268392067104) (lf 14564360344) (lf 14564360344)) (lf 3309863)) (node (node (lf 47832447000599) (lf 95663283568686) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548443) (lf 1130534364192292972) (lf 1548443) (lf 1548443)) (node (lf 1990851) (lf 8707745999584586399782) (lf 1990851) (lf 1990851)) (lf 774698305241579536)) (node (node (lf 999903581552459926) (lf 828747552714588168) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377247941) (lf 9076842994153359736840) (lf 125908377247941) (lf 125908377247941)) (node (lf 1135037413527748780) (lf 9076843038133824847960) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 6420178585559972954128))) (node (node (node (lf 10134560903) (lf 11677581358) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 972862741730230294) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 1107967979624333334) (lf 16309199059) (lf 16309199059)) (lf 9445872513900345000124)) (node (node (lf 18143082831885) (lf 819742001116659742) (lf 18143082831885) (lf 18143082831885)) (node (lf 93696104730989123407855638) (lf 1130522266074546232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 140753058463776) (lf 1728667) (lf 1728667)) (lf 3211591)) (node (node (lf 819742003801809030) (lf 8265096207105371308084) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4094074925) (lf 8559955857719852957704) (lf 4094074925) (lf 4094074925)) (node (lf 15369543845) (lf 7969885253729721565240) (lf 15369543845) (lf 15369543845)) (lf 13691805772)) (node (node (lf 1368227) (lf 140754333794312) (lf 1368227) (lf 1368227)) (node (lf 4899528773) (lf 7969885229540465754124) (lf 4899528773) (lf 4899528773)) (lf 7584211049) (lf 783705507516235792)))) (node (node (node (node (lf 1138821) (lf 86871619387416) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 1098963530625744908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772262603) (lf 9076536752677232869390) (lf 15772262603) (lf 15772262603)) (lf 139104664461525)) (node (node (lf 83572548509830) (lf 12885606464) (lf 83572548509830) (lf 83572548509830)) (node (lf 7583834159) (lf 129752774836256) (lf 7583834159) (lf 7583834159)) (node (lf 9003002018649834406036) (lf 1153030366324899862) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3449251)) (node (node (lf 9731948684) (lf 864785692227010604) (lf 9731948684) (lf 9731948684)) (node (lf 4362543159) (lf 1130522267014070342) (lf 4362543159) (lf 4362543159)) (node (lf 778271) (lf 7305793448880598712356) (lf 778271) (lf 778271)) (lf 3539297)) (node (node (lf 48932092846089) (lf 9298113881832055013440) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575583) (lf 1153011673687425032) (lf 12953575583) (lf 12953575583)) (node (lf 925801) (lf 1153030369411907652) (lf 925801) (lf 925801)) (lf 95668450951214))) (node (node (node (lf 4630585349) (lf 7084369463003828371480) (lf 4630585349) (lf 4630585349)) (node (lf 860217) (lf 1130533258372415502) (lf 860217) (lf 860217)) (node (lf 1062962225558880396) (lf 972858889278324756) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 135805928259766)) (node (node (lf 112711552835723) (lf 704590) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308920467) (lf 1130533259848810532) (lf 16308920467) (lf 16308920467)) (node (lf 48934106603545) (lf 140748494503968) (lf 48934106603545) (lf 48934106603545)) (lf 3326223)) (node (node (lf 117108257235091) (lf 94565516886060) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565532897460) (lf 1130537661385048152) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892581) (lf 8707908128071660404772) (lf 1892581) (lf 1892581)) (lf 3375485)) (node (node (lf 253979) (lf 9298167936022699835476) (lf 253979) (lf 253979)) (node (lf 565315) (lf 1153029265873731592) (lf 565315) (lf 565315)) (node (lf 68727060930605) (lf 8707908146763358076998) (lf 68727060930605) (lf 68727060930605)) (lf 94567664025616))) (node (node (node (lf 13221798021) (lf 98967589650476) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 140754333892628) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583948817) (lf 1153030366190682132) (lf 7583948817) (lf 7583948817)) (lf 1693417238545760312)) (node (node (lf 87420906365067) (lf 7822194193255813709854) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 1130531060959739942) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 680011) (lf 1062958370958917664) (lf 680011) (lf 680011)) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 954858786031042606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564827) (lf 1108015261108060268) (lf 1564827) (lf 1564827)) (node (lf 7315693637) (lf 1153030367398641702) (lf 7315693637) (lf 7315693637)) (lf 10939990040)) (node (node (lf 35736342749209) (lf 891797947497889800) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026932878448541828) (lf 6051171644292049518604) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856700463) (lf 1153056759033544792) (lf 62129856700463) (lf 62129856700463)) (lf 711647911196475408))) (node (node (node (lf 11208351879) (lf 105565196386356) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 1071941933532561430) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 7231862349700968775702) (lf 48933972254741) (lf 48933972254741)) (lf 210014640652350)) (node (node (lf 1140973577) (lf 8265006123018195828766) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957911) (lf 1130538758749208632) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402717) (lf 6789149506826970382372) (lf 8389402717) (lf 8389402717)) (lf 3342663)) (node (node (lf 13745439023113) (lf 918834384642572342) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 7305586267904576503816) (lf 12953559213) (lf 12953559213)) (node (lf 7449927751) (lf 8560262128882793775160) (lf 7449927751) (lf 7449927751)) (lf 1335382)) (node (node (lf 3557138469) (lf 85221546655756) (lf 3557138469) (lf 3557138469)) (node (lf 5973286983) (lf 8559955861018387841038) (lf 5973286983) (lf 5973286983)) (lf 925805) (lf 819734301850910736)))) (node (node (node (node (lf 1138823) (lf 10201137176) (lf 1138823) (lf 1138823)) (node (lf 7046750245) (lf 738675560569667598) (lf 7046750245) (lf 7046750245)) (node (lf 7315497029) (lf 7969885230639977381902) (lf 7315497029) (lf 7315497029)) (lf 1135041812513980596)) (node (node (lf 9597722763) (lf 13690830920) (lf 9597722763) (lf 9597722763)) (node (lf 925741) (lf 138005219033120) (lf 925741) (lf 925741)) (node (lf 65426915254343) (lf 8781695096670051434518) (lf 65426915254343) (lf 65426915254343)) (lf 3211529)) (node (node (lf 1543675923) (lf 954857684640268332) (lf 1543675923) (lf 1543675923)) (node (lf 3825655833) (lf 1130533262130511942) (lf 3825655833) (lf 3825655833)) (node (lf 12986944728738600517664) (lf 7969885242734605287460) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244399)) (node (node (lf 101715094462601) (lf 954875276826345544) (lf 101715094462601) (lf 101715094462601)) (node (lf 864796144030826654) (lf 9002758780282980319240) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638249700) (lf 1153040265016705092) (lf 15638249700) (lf 15638249700)) (lf 95668451278894))) (node (node (node (lf 2483200005) (lf 94568603549726) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 698140415546802196) (lf 15772000427) (lf 15772000427)) (node (lf 7449731143) (lf 6789140490831622602772) (lf 7449731143) (lf 7449731143)) (lf 7986913337)) (node (node (lf 112711552835717) (lf 14227996756) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 1107975678689460260) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973401625) (lf 972878680487821344) (lf 5973401625) (lf 5973401625)) (lf 3211543)) (node (node (lf 117110136316053) (lf 819750795464851502) (lf 117110136316053) (lf 117110136316053)) (node (lf 105565532881048) (lf 1130533264412213352) (lf 105565532881048) (lf 105565532881048)) (node (lf 1876131) (lf 1153049058962374692) (lf 1876131) (lf 1876131)) (lf 3359103)) (node (node (lf 1302559) (lf 698136016694919176) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 9002902895471056437256) (lf 1663171) (lf 1663171)) (node (lf 139104127639725) (lf 1153049061244076102) (lf 139104127639725) (lf 139104127639725)) (lf 105562780467216))) (node (node (node (lf 2617319431) (lf 11543363628) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674276) (lf 747682760361295894) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7584096329) (lf 738672804677025814) (lf 7584096329) (lf 7584096329)) (lf 2072701)) (node (node (lf 96217938927759) (lf 783713201413275678) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 1130534359494672422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 140750776483872) (lf 2056413) (lf 2056413)) (lf 3547567)) (node (node (lf 100615985504407) (lf 819754093462863924) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056371) (lf 140754334679156) (lf 2056371) (lf 2056371)) (node (lf 16443580645) (lf 8781695105466144456742) (lf 16443580645) (lf 16443580645)) (lf 11544059948)) (node (node (lf 53330676293663) (lf 1130531058946473992) (lf 53330676293663) (lf 53330676293663)) (node (lf 47834058006599) (lf 7231862344203410636812) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407344877742) (lf 9076897090125446414440) (lf 131407344877742) (lf 131407344877742)) (lf 7084324422609508073488))) (node (node (node (lf 13356032135) (lf 12080300084) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 90170355646496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 9002749780780306956310) (lf 119311307530437) (lf 119311307530437)) (lf 141304224555201)) (node (node (lf 1140957193) (lf 86868935376926) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 972885282054144068) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 8781397866791225835556) (lf 15101305037) (lf 15101305037)) (lf 3244369)) (node (node (lf 48930482233367) (lf 100061330128950) (lf 48930482233367) (lf 48930482233367)) (node (lf 16980091053) (lf 882780298318970888) (lf 16980091053) (lf 16980091053)) (node (lf 16577798375) (lf 8707908139066776682552) (lf 16577798375) (lf 16577798375)) (lf 1335408)) (node (node (lf 810742502000967812) (lf 747682759690207244) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 738668406630514702) (lf 48933166964745) (lf 48933166964745)) (lf 16443662547) (lf 864770299064221712)))) (node (node (node (node (lf 1204363) (lf 10201251864) (lf 1204363) (lf 1204363)) (node (lf 3825524745) (lf 882790748645785614) (lf 3825524745) (lf 3825524745)) (node (lf 130305886871749) (lf 8781623034677966864398) (lf 130305886871749) (lf 130305886871749)) (lf 2023543)) (node (node (lf 7453250302387237781643) (lf 15033172040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 925761) (lf 882795697320525860) (lf 925761) (lf 925761)) (node (lf 103367511432038939215151174) (lf 747687700647411744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195149)) (node (node (lf 12013723795) (lf 918828887755554860) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 1130537660177088582) (lf 3825639449) (lf 3825639449)) (node (lf 1153045214564942040) (lf 9002902910864219226148) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3482023)) (node (node (lf 119307280490633) (lf 7516831816) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197744825) (lf 7969822176946659196936) (lf 141300197744825) (lf 141300197744825)) (node (lf 1908964) (lf 9076843027138708570180) (lf 1908964) (lf 1908964)) (lf 5235081251))) (node (node (node (lf 10000343173) (lf 112160789856286) (lf 10000343173) (lf 10000343173)) (node (lf 3020251149) (lf 1130494775867523092) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644899552838074382) (lf 8560027921910960783380) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7852597337)) (node (node (lf 918828891447050372) (lf 16912449622) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 1130504672680280102) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973286937) (lf 891820483057057824) (lf 5973286937) (lf 5973286937)) (lf 3490079)) (node (node (lf 954862087049461892) (lf 864786793483468846) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11584834534455200006170) (lf 1108013062084804712) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892515) (lf 8560118003799113007142) (lf 1892515) (lf 1892515)) (lf 3473791)) (node (node (lf 86441664369572064459407374) (lf 738675560167014408) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926090784102505085681668) (lf 8707836055084459556872) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1135037413930598572) (lf 1153056757825585222) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 9664380944))) (node (node (node (lf 4764852231) (lf 11543642156) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 882790749182656534) (lf 1433647) (lf 1433647)) (node (lf 12396716473472877428752) (lf 972859988789952534) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 1711436585126035516)) (node (node (lf 783713206245908618) (lf 810734799580200990) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424767508519) (lf 882806692436803640) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 1108004263508508704) (lf 2056415) (lf 2056415)) (lf 3260741)) (node (node (lf 6715326495144419672198) (lf 9298023803242437673012) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150015983770) (lf 6789068426640514777096) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676933) (lf 9076861025044543668262) (lf 15906676933) (lf 15906676933)) (lf 12215148598)) (node (node (lf 10625756950164884619280) (lf 1130534357481406472) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15436669122) (lf 9076626823570268815372) (lf 15436669122) (lf 15436669122)) (node (lf 131407344877742) (lf 9076897093423981297774) (lf 131407344877742) (lf 131407344877742)) (lf 9297933711458680799248))) (node (node (node (lf 4899151881) (lf 105565330604086) (lf 4899151881) (lf 4899151881)) (node (lf 8781505959233624260750) (lf 101165472088096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007239381) (lf 8781397859094644441110) (lf 134705007239381) (lf 134705007239381)) (lf 141304157438144)) (node (node (lf 139277) (lf 86868935491614) (lf 139277) (lf 139277)) (node (lf 9076653869361651925158) (lf 1062957274601717828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353229) (lf 7231952429390097743908) (lf 16980353229) (lf 16980353229)) (lf 3359063)) (node (node (lf 31338296188949) (lf 105558351347776) (lf 31338296188949) (lf 31338296188949)) (node (lf 532543) (lf 1071931485487104008) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 9076861034940148318264) (lf 16040911047) (lf 16040911047)) (lf 810737553727979550)) (node (node (lf 8412526040113556504708) (lf 1130511268005314572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899512329) (lf 6125057700878335901710) (lf 4899512329) (lf 4899512329)) (lf 16309182643) (lf 79170609152016))))) (node (node (node (node (node (lf 155659) (lf 79170609201168) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 1130533258238197772) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973286921) (lf 8560027918612425900046) (lf 5973286921) (lf 5973286921)) (lf 7852433461)) (node (node (lf 684626317392527492) (lf 12885491776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 532527) (lf 118757658394656) (lf 532527) (lf 532527)) (node (lf 134704470204565) (lf 8560181045397803286550) (lf 134704470204565) (lf 134704470204565)) (lf 3219847)) (node (node (lf 79724123619464) (lf 783720900679024684) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515577) (lf 1130538759554515012) (lf 1515577) (lf 1515577)) (node (lf 6376054815) (lf 9002839860469435924516) (lf 6376054815) (lf 6376054815)) (lf 3375457)) (node (node (lf 31338296188937) (lf 105560633098304) (lf 31338296188937) (lf 31338296188937)) (node (lf 516127) (lf 8560027915313891016712) (lf 516127) (lf 516127)) (node (lf 9076870068535266164902) (lf 8707755023276515573828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 94568939438124))) (node (node (node (lf 1089541) (lf 783709903281045528) (lf 1089541) (lf 1089541)) (node (lf 860197) (lf 1044920335231418382) (lf 860197) (lf 860197)) (node (lf 130305886822541) (lf 738671705165398036) (lf 130305886822541) (lf 130305886822541)) (lf 16577872102)) (node (node (lf 9887797121270329483268) (lf 123158993305676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16308936883) (lf 1044925283906158628) (lf 16308936883) (lf 16308936883)) (node (lf 1777753) (lf 1044925280483049504) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 10182981044251920580612) (lf 954857686519414828) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107974297) (lf 1130531064315183192) (lf 101717107974297) (lf 101717107974297)) (node (lf 876645) (lf 8781623046772594769956) (lf 876645) (lf 876645)) (lf 3449251)) (node (node (lf 972878684850667668) (lf 112157702864972) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140750441922748) (lf 8707745983091911983112) (lf 140750441922748) (lf 140750441922748)) (node (lf 9224444023324234301610) (lf 9002983994349209714758) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 684626313432203280))) (node (node (node (lf 13221601413) (lf 10604118046) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 1130531059751780372) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583948873) (lf 9076680871163843870740) (lf 7583948873) (lf 7583948873)) (lf 1693418338862825528)) (node (node (lf 81605370651179753903570950) (lf 7084324430306089467934) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 134702859460757) (lf 972868789379727398) (lf 134702859460757) (lf 134702859460757)) (node (lf 15034163352) (lf 140750642249760) (lf 15034163352) (lf 15034163352)) (lf 3457327)) (node (node (lf 47832447049751) (lf 918829989012013102) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 1099008061853302892) (lf 2056381) (lf 2056381)) (node (lf 1990819) (lf 7969885243834116915238) (lf 1990819) (lf 1990819)) (lf 918841536031588368)) (node (node (lf 999903581552459918) (lf 1130504670667014152) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111747289221) (lf 1153049057083326472) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 9076861052532334362712) (lf 1957999) (lf 1957999)) (lf 6715326490739862650896))) (node (node (node (lf 11208302727) (lf 11677646894) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943849737030778894) (lf 1044920335768289302) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14295916691) (lf 140747554947094) (lf 14295916691) (lf 14295916691)) (lf 9445872513899808129212)) (node (node (lf 1140973581) (lf 9297978755151535980574) (lf 1140973581) (lf 1140973581)) (node (lf 93696104703966975552176150) (lf 1044936279022436408) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056395) (lf 1108015258624950304) (lf 2056395) (lf 2056395)) (lf 3227975)) (node (node (lf 819742003734659206) (lf 9298167918430513791028) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107765) (lf 675614713043927048) (lf 8389107765) (lf 8389107765)) (node (lf 1892455) (lf 8560181064089500958776) (lf 1892455) (lf 1892455)) (lf 1335374)) (node (node (lf 1400995) (lf 698136016963354636) (lf 1400995) (lf 1400995)) (node (lf 48933166964805) (lf 8707754992490189996044) (lf 48933166964805) (lf 48933166964805)) (lf 925807) (lf 810727102998806544)))) (node (node (node (node (lf 1204357) (lf 94568200896536) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 698140415144149006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 8560117990604973473806) (lf 13758980235) (lf 13758980235)) (lf 139104664330421)) (node (node (lf 83572548509828) (lf 123158187999296) (lf 83572548509828) (lf 83572548509828)) (node (lf 7583686673) (lf 138004547862560) (lf 7583686673) (lf 7583686673)) (node (lf 9002984002601856041108) (lf 8560262110191096102934) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3482023)) (node (node (lf 9731948680) (lf 8265006130714777223212) (lf 9731948680) (lf 9731948680)) (node (lf 35737953558553) (lf 1044943975603830854) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101321375) (lf 7969876235535350530084) (lf 15101321375) (lf 15101321375)) (lf 3162467)) (node (node (lf 84628054252200188107210772) (lf 1008911876090413120) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292335) (lf 6789149491433807593480) (lf 12819292335) (lf 12819292335)) (node (lf 7584161865) (lf 8560262135479863541828) (lf 7584161865) (lf 7584161865)) (lf 918841538044854318))) (node (node (node (lf 1409392645) (lf 83568118792216) (lf 1409392645) (lf 1409392645)) (node (lf 860169) (lf 1071941932995690510) (lf 860169) (lf 860169)) (node (lf 1062970472097464460) (lf 1044916484389994516) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577773750)) (node (node (lf 95117487743109) (lf 15033172046) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929043885775664726162) (lf 1071946881670430756) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348809) (lf 1044926379994693664) (lf 53332287348809) (lf 53332287348809)) (lf 3195157)) (node (node (lf 117110136283283) (lf 1135001672419557420) (lf 117110136283283) (lf 117110136283283)) (node (lf 864792845495992472) (lf 1130538760896692312) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925349) (lf 8781695104366632828964) (lf 1925349) (lf 1925349)) (lf 3391869)) (node (node (lf 1302683) (lf 1135023662652325972) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 7969885227341442498568) (lf 581699) (lf 581699)) (node (lf 62129722466349) (lf 8781695123058330501190) (lf 62129722466349) (lf 62129722466349)) (lf 95667175669776))) (node (node (node (lf 7231862348606289805445) (lf 105564659515436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 85222217744406) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510190665) (lf 8560262109091584475156) (lf 6510190665) (lf 6510190665)) (lf 2072827)) (node (node (lf 96216999387275) (lf 774706003098042398) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 1062940781927301158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 1071965570347876384) (lf 1827037) (lf 1827037)) (lf 3375425)) (node (node (lf 87421443301523) (lf 1008901980485763118) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056383) (lf 1130538762238869612) (lf 2056383) (lf 2056383)) (node (lf 7852564549) (lf 8560262118987189125158) (lf 7852564549) (lf 7852564549)) (lf 774708756306296856)) (node (node (lf 53328528793625) (lf 1130512367248523272) (lf 53328528793625) (lf 53328528793625)) (node (lf 1026937276495052932) (lf 6051207673089068548108) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449731119) (lf 8781713156148537688168) (lf 7449731119) (lf 7449731119)) (lf 8264852992934283558928))) (node (node (node (lf 13355835527) (lf 12080185396) (lf 13355835527) (lf 13355835527)) (node (lf 131404458746023) (lf 1130534358420930582) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610133) (lf 7305649325995941199894) (lf 64327403610133) (lf 64327403610133)) (lf 210014640521278)) (node (node (lf 2214731791) (lf 864777997390446622) (lf 2214731791) (lf 2214731791)) (node (lf 105015777091751) (lf 140754334187576) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369941) (lf 7305658340891777351716) (lf 8389369941) (lf 8389369941)) (lf 3457359)) (node (node (lf 48929945346069) (lf 100060793208886) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980123837) (lf 8781325793804024987656) (lf 16980123837) (lf 16980123837)) (node (lf 7986798663) (lf 8781623057767711047736) (lf 7986798663) (lf 7986798663)) (lf 1597526)) (node (node (lf 88255274414894044026257412) (lf 137998104789004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047028807) (lf 6051207674188580175886) (lf 7047028807) (lf 7047028807)) (lf 925801) (lf 8264961079325340647440)))) (node (node (node (node (lf 1204359) (lf 112160387203096) (lf 1204359) (lf 1204359)) (node (lf 466983) (lf 747682759824424974) (lf 466983) (lf 466983)) (node (lf 5167947789) (lf 8560181040999756775438) (lf 5167947789) (lf 5167947789)) (lf 1135041812513849524)) (node (node (lf 11476770955) (lf 639048) (lf 11476770955) (lf 11476770955)) (node (lf 4362444817) (lf 747687708499165220) (lf 4362444817) (lf 4362444817)) (node (lf 48934106488855) (lf 9076843001849941131286) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 10134659219) (lf 94563771940908) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 1071965573368102982) (lf 4362543157) (lf 4362543157)) (node (lf 141302345490649) (lf 8560181053094384680996) (lf 141302345490649) (lf 141302345490649)) (lf 3285391)) (node (node (lf 119307280507017) (lf 112157702848584) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581121) (lf 1153012773199069192) (lf 1581121) (lf 1581121)) (node (lf 15638249700) (lf 8707908145663846449220) (lf 15638249700) (lf 15638249700)) (lf 98966985883700))) (node (node (node (lf 4630683653) (lf 98966650126366) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 85222083526676) (lf 11745452171) (lf 11745452171)) (node (lf 5302181903) (lf 7231862348601457147924) (lf 5302181903) (lf 5302181903)) (lf 7986815065)) (node (node (lf 774698310208405636) (lf 138552693194836) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987297813) (lf 1130538757407031332) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385289) (lf 1044936275599491104) (lf 5973385289) (lf 5973385289)) (lf 3277079)) (node (node (lf 117110136283269) (lf 7527136368864564609070) (lf 117110136283269) (lf 117110136283269)) (node (lf 499763) (lf 1071984265065775208) (lf 499763) (lf 499763)) (node (lf 1925351) (lf 9076861023945032040484) (lf 1925351) (lf 1925351)) (lf 3383707)) (node (node (lf 18144022421519) (lf 698139315229851656) (lf 18144022421519) (lf 18144022421519)) (node (lf 1728707) (lf 9076689871766028861448) (lf 1728707) (lf 1728707)) (node (lf 139104127590573) (lf 9076861042636729712710) (lf 139104127590573) (lf 139104127590573)) (lf 9664266256))) (node (node (node (lf 4764803079) (lf 116559775957036) (lf 4764803079) (lf 4764803079)) (node (lf 1062944631225090188) (lf 1130494776001740822) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583899665) (lf 747680004065984534) (lf 7583899665) (lf 7583899665)) (lf 1711436585663037532)) (node (node (lf 6420178585566483398790) (lf 783713201815928862) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 1130537658029604902) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 1044953867785797664) (lf 1810587) (lf 1810587)) (lf 3178821)) (node (node (lf 100615582834823) (lf 7822239241346715402292) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400987) (lf 140754334695542) (lf 1400987) (lf 1400987)) (node (lf 15638241477) (lf 9003056034351061729318) (lf 15638241477) (lf 15638241477)) (lf 13087637548)) (node (node (lf 35736342700049) (lf 1062934733338279944) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217785703672605851654) (lf 7305649320498383061004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407344877742) (lf 1153056760107286632) (lf 131407344877742) (lf 131407344877742)) (lf 774698305577123856))) (node (node (node (lf 7305658333200028598407) (lf 123157382692916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071952929991475342) (lf 137999715434528) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771155) (lf 9076536757075279380502) (lf 134704738771155) (lf 134704738771155)) (lf 17249042656)) (node (node (lf 1140957193) (lf 86867190595614) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 1130522266879852612) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 9002758795676143108132) (lf 16980386013) (lf 16980386013)) (lf 3342673)) (node (node (lf 31337759301641) (lf 1008906378532208694) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 891787497707929608) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 8781695115361749106744) (lf 15638257863) (lf 15638257863)) (lf 16912769148)) (node (node (lf 1026919682631049378) (lf 1130494775330652172) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 1044913185855111182) (lf 57729259986953) (lf 57729259986953)) (lf 16443662515) (lf 8265006115321614434320)))) (node (node (node (node (lf 1335435) (lf 123155503644696) (lf 1335435) (lf 1335435)) (node (lf 7046897703) (lf 1130511268139532302) (lf 7046897703) (lf 7046897703)) (node (lf 112713566560397) (lf 9076861011850404134926) (lf 112713566560397) (lf 112713566560397)) (lf 974935)) (node (node (lf 1155085) (lf 917576) (lf 1155085) (lf 1155085)) (node (lf 925713) (lf 1130511269615927332) (lf 925713) (lf 925713)) (node (lf 103366625961301253300994070) (lf 828752495148040224) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3244301)) (node (node (lf 14161207443) (lf 918828889500385324) (lf 14161207443) (lf 14161207443)) (node (lf 532537) (lf 1107994370387132486) (lf 532537) (lf 532537)) (node (lf 140752589668572) (lf 9076689887159191650340) (lf 140752589668572) (lf 140752589668572)) (lf 3252619)) (node (node (lf 119309428007061) (lf 116554004594760) (lf 119309428007061) (lf 119309428007061)) (node (lf 141300197728441) (lf 8560117987306438590472) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449976939) (lf 9076861041537218084932) (lf 7449976939) (lf 7449976939)) (lf 10939383880))) (node (node (node (lf 11074084997) (lf 10603839518) (lf 11074084997) (lf 11074084997)) (node (lf 3020201997) (lf 828747553519894548) (lf 3020201997) (lf 3020201997)) (node (lf 5302231113) (lf 7969822183543728963604) (lf 5302231113) (lf 5302231113)) (lf 7852597305)) (node (node (lf 918828891648401540) (lf 15033303136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103916265447589) (lf 882796796832153638) (lf 103916265447589) (lf 103916265447589)) (node (lf 103971162662587912732344344) (lf 972885277557686304) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3277089)) (node (node (lf 1237015) (lf 918829986596061230) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 1130538761970434152) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 9002839861568947552294) (lf 1990891) (lf 1990891)) (lf 3506559)) (node (node (lf 105014031999119) (lf 1130493675550572552) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681079912863791333380) (lf 8781623031379431981064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1067481769849749676) (lf 8707908156658962727000) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 123154966773776))) (node (node (node (lf 4764917767) (lf 138550008840236) (lf 4764917767) (lf 4764917767)) (node (lf 3154436111) (lf 1130511268676403222) (lf 3154436111) (lf 3154436111)) (node (lf 12396716473472877395984) (lf 1044917583901622294) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 141304224719085)) (node (node (lf 783713206245908614) (lf 819741998432305182) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424767508503) (lf 1130511270958104632) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 140751984590880) (lf 1826971) (lf 1826971)) (lf 3293509)) (node (node (lf 711652314142883974) (lf 98961281581108) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548349) (lf 7231790284410349322248) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 7305793459875714990136) (lf 15906676901) (lf 15906676901)) (lf 12886237248)) (node (node (lf 303139) (lf 1130537656016338952) (lf 303139) (lf 303139)) (node (lf 13356253318) (lf 7305793435686459179020) (lf 13356253318) (lf 13356253318)) (node (lf 7584211053) (lf 1153056760509939822) (lf 7584211053) (lf 7584211053)) (lf 7084333429808762830864))) (node (node (node (lf 79791760533807327459983364) (lf 12214403126) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 385069) (lf 138001057775648) (lf 385069) (lf 385069)) (node (lf 121510599237781) (lf 9076545764274534137878) (lf 121510599237781) (lf 121510599237781)) (lf 17248813248)) (node (node (lf 2214731785) (lf 7527055302971760164908) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 1130533261996294212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 7305739405685070168100) (lf 1826911) (lf 1826911)) (lf 3424599)) (node (node (lf 48930482233365) (lf 918839882334961728) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228309023) (lf 1107960283042938888) (lf 4228309023) (lf 4228309023)) (node (lf 16040911015) (lf 9076870042139403075640) (lf 16040911015) (lf 16040911015)) (lf 864780749256523806)) (node (node (lf 1368103) (lf 891797947766325260) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 6789140487533087719438) (lf 57730333745221) (lf 57730333745221)) (lf 9224480056519836713138) (lf 1008885487811231760))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 79172354031632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 1071941932861472780) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028745) (lf 8781388847497343172622) (lf 7047028745) (lf 7047028745)) (lf 139104664576213)) (node (node (lf 79174032212100) (lf 112163071557696) (lf 79174032212100) (lf 79174032212100)) (node (lf 385041) (lf 127553751547936) (lf 385041) (lf 385041)) (node (lf 9003002018649834406084) (lf 8707754997987748134934) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227907)) (node (node (lf 79724123619464) (lf 7822230229749414133804) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655861) (lf 140754334285892) (lf 3825655861) (lf 3825655861)) (node (lf 778319) (lf 9076626836764408348708) (lf 778319) (lf 778319)) (lf 3408225)) (node (node (lf 48930482233353) (lf 8265096213702441074752) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575607) (lf 9002749773083725561864) (lf 12953575607) (lf 12953575607)) (node (lf 1908841) (lf 9002902928456405270596) (lf 1908841) (lf 1908841)) (lf 107213927137324))) (node (node (node (lf 872488965) (lf 6715425574329711493144) (lf 872488965) (lf 872488965)) (node (lf 7046733833) (lf 1130531059349127182) (lf 7046733833) (lf 7046733833)) (node (lf 1062970472097464516) (lf 828743699054985236) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 135805928259766)) (node (node (lf 95117487743115) (lf 13691125836) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 1130531060825522212) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 1098968476816801824) (lf 48934106603593) (lf 48934106603593)) (lf 3260687)) (node (node (lf 83418980840614172431630340) (lf 9298113870836938735660) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288719513) (lf 1062968269717995608) (lf 106115288719513) (lf 106115288719513)) (node (lf 843811) (lf 9002983975657512042532) (lf 843811) (lf 843811)) (lf 3187075)) (node (node (lf 972878684850667656) (lf 7516897358) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140750441922744) (lf 9002893888271801679880) (lf 140750441922744) (lf 140750441922744)) (node (lf 1941613) (lf 9076770970644182138950) (lf 1941613) (lf 1941613)) (lf 684626315713904656))) (node (node (node (lf 11074183301) (lf 138549069316126) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 1062934734143586324) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302198289) (lf 8560181044298291658772) (lf 5302198289) (lf 5302198289)) (lf 1693418338862694456)) (node (node (lf 81605370723237347941498886) (lf 774706002158518302) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702322458773) (lf 1130522264866586662) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 972886377069330464) (lf 761939) (lf 761939)) (lf 3424567)) (node (node (lf 84022336846697872777953286) (lf 95663283617838) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564851) (lf 1130537662727225452) (lf 1564851) (lf 1564851)) (node (lf 8929278100447367282850) (lf 8560181054193896308774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 107212048023568)) (node (node (lf 8191210140077751713934) (lf 882790748243132424) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276964839618) (lf 9003074032256896827400) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584211023) (lf 9076870059731589120088) (lf 7584211023) (lf 7584211023)) (lf 7084261372214724771856))) (node (node (node (lf 13355786375) (lf 123156980039726) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 1130531059885998102) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 6125057705276382412822) (lf 1744981) (lf 1744981)) (lf 9335178535360133824700)) (node (node (lf 1140973581) (lf 864777995108745246) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 1130531062167699512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1663131) (lf 1108016358136594464) (lf 1663131) (lf 1663131)) (lf 3260743)) (node (node (lf 1253401) (lf 8265006136212335362102) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 6789077433839769534472) (lf 8389107757) (lf 8389107757)) (node (lf 7047274567) (lf 9076689898154307928120) (lf 7047274567) (lf 7047274567)) (lf 1597518)) (node (node (lf 1466531) (lf 698139315498287116) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 9076861010750892507148) (lf 57729259987013) (lf 57729259987013)) (lf 7584194665) (lf 7822230214356251344912)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (node (lf 319525) (lf 1130485979371716622) (lf 319525) (lf 319525)) (node (lf 1053954476615417994) (lf 8781478919489890746382) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 134705544077493)) (node (node (lf 1138699) (lf 12885819456) (lf 1138699) (lf 1138699)) (node (lf 532525) (lf 130852286480416) (lf 532525) (lf 532525)) (node (lf 9003002017000365523092) (lf 8781623039076013375510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3547567)) (node (node (lf 9731932296) (lf 864785693971841068) (lf 9731932296) (lf 9731932296)) (node (lf 4362543159) (lf 1130531063107223622) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 8560172045895129923620) (lf 1843297) (lf 1843297)) (lf 3244397)) (node (node (lf 84122774184073) (lf 105560633163840) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 7231871349203642138632) (lf 12819292319) (lf 12819292319)) (node (lf 860233) (lf 9002983993249698086980) (lf 860233) (lf 860233)) (lf 95668451000366))) (node (node (node (lf 2483134469) (lf 1134990677303164952) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 1130534357884059662) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 1098959680723746836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986913385)) (node (node (lf 112709673787525) (lf 917582) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 1130534359360454692) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 1107976775717404704) (lf 6510288983) (lf 6510288983)) (lf 3277077)) (node (node (lf 99516071190661) (lf 7084369475098456277038) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717040857240) (lf 140754334449752) (lf 101717040857240) (lf 101717040857240)) (node (lf 1990885) (lf 9003056033251550101540) (lf 1990885) (lf 1990885)) (lf 3416479)) (node (node (lf 1269907) (lf 698134917183275016) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 8560181037701221892104) (lf 1614019) (lf 1614019)) (node (lf 68726792233005) (lf 9003056051943247773766) (lf 68726792233005) (lf 68726792233005)) (lf 98965710602256))) (node (node (node (lf 1105927) (lf 11543314476) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 137998775877654) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583932489) (lf 9076843000750429503508) (lf 7583932489) (lf 7583932489)) (lf 2056435)) (node (node (lf 87420906365063) (lf 774706004842872862) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002839869819446395028) (lf 1130533259983028262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 1098987168514752544) (lf 1810643) (lf 1810643)) (lf 3408193)) (node (node (lf 100615582834835) (lf 95665028513838) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466539) (lf 1099009161364930670) (lf 1466539) (lf 1466539)) (node (lf 6778560549) (lf 9002983976757023670310) (lf 6778560549) (lf 6778560549)) (lf 783715955561054232)) (node (node (lf 35736342749201) (lf 1130522262853320712) (lf 35736342749201) (lf 35736342749201)) (node (lf 8412670172895966150788) (lf 738667307118886924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110620845065368920025317422) (lf 9076861061328427384936) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 711647913478176784))) (node (node (node (lf 11208417415) (lf 12080234548) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 1107970730551590934) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 7969732112650693017622) (lf 64327135043605) (lf 64327135043605)) (lf 210014103650366)) (node (node (lf 2214731791) (lf 86866653675550) (lf 2214731791) (lf 2214731791)) (node (lf 135802505339063) (lf 891820488761327684) (lf 135802505339063) (lf 135802505339063)) (node (lf 8389369933) (lf 7969741127546529169444) (lf 8389369933) (lf 8389369933)) (lf 3178833)) (node (node (lf 18143619768329) (lf 100061330079798) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685058221) (lf 747672307484590088) (lf 12685058221) (lf 12685058221)) (node (lf 6912794663) (lf 9002983986652628320312) (lf 6912794663) (lf 6912794663)) (lf 15033720928)) (node (node (lf 99517413499013) (lf 738675560435449868) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528713) (lf 6124994650483552600078) (lf 4899528713) (lf 4899528713)) (lf 7986913395) (lf 864770298124697616)))) (node (node (node (node (lf 1335431) (lf 10201186328) (lf 1335431) (lf 1335431)) (node (lf 319497) (lf 1130494775464869902) (lf 319497) (lf 319497)) (node (lf 7315496973) (lf 8707754993589701623822) (lf 7315496973) (lf 7315496973)) (lf 1103514964915290292)) (node (node (lf 13624254603) (lf 14227767368) (lf 13624254603) (lf 13624254603)) (node (lf 7583834157) (lf 1130494776941264932) (lf 7583834157) (lf 7583834157)) (node (lf 65426915254295) (lf 1153049058022850582) (lf 65426915254295) (lf 65426915254295)) (lf 3326217)) (node (node (lf 12013707411) (lf 94565516771372) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 1130534361642156102) (lf 3825639449) (lf 3825639449)) (node (lf 141302345474265) (lf 8707755005684329529380) (lf 141302345474265) (lf 141302345474265)) (lf 3309935)) (node (node (lf 119309428007063) (lf 5772001352) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543137) (lf 7231952413996934955016) (lf 4362543137) (lf 4362543137)) (node (lf 15638249700) (lf 8781695121958818873412) (lf 15638249700) (lf 15638249700)) (lf 100066497577014))) (node (node (node (lf 4630814725) (lf 105563719991326) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 738675560972320788) (lf 15772016811) (lf 15772016811)) (node (lf 7449731087) (lf 7305649324896429572116) (lf 7449731087) (lf 7449731087)) (lf 7986815033)) (node (node (lf 918813498284261508) (lf 15033172054) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740197) (lf 140754334023716) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385241) (lf 1107986671322202144) (lf 5973385241) (lf 5973385241)) (lf 3424537)) (node (node (lf 810731505810817156) (lf 864786791201767470) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499755) (lf 1130534363923857512) (lf 499755) (lf 499755)) (node (lf 1990887) (lf 1153055656032239652) (lf 1990887) (lf 1990887)) (lf 3408255)) (node (node (lf 86441664369572614550798358) (lf 698140414741495816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 1153030365385375752) (lf 1613893) (lf 1613893)) (node (lf 139104127393965) (lf 1153052359779008582) (lf 139104127393965) (lf 139104127393965)) (lf 112159850332176))) (node (node (node (lf 1543626759) (lf 11543429164) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674252) (lf 828747553654112278) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396644405983100600336) (lf 828744798566613014) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 1711436585663037500)) (node (node (lf 711647915559436422) (lf 783713204097630238) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339772796951) (lf 1107976778201088038) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827027) (lf 1071975465952673824) (lf 1827027) (lf 1827027)) (lf 3195205)) (node (node (lf 100615985488019) (lf 7527136372163099492404) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056363) (lf 8559919828922833928200) (lf 2056363) (lf 2056363)) (node (lf 15638241445) (lf 9076843010646034153510) (lf 15638241445) (lf 15638241445)) (lf 11678277678)) (node (node (lf 53328528744465) (lf 1130533257969762312) (lf 53328528744465) (lf 53328528744465)) (node (lf 98531217821732469624815622) (lf 7969732107153134878732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040935598) (lf 9076870070726705397868) (lf 16040935598) (lf 16040935598)) (lf 7527046280379342618640))) (node (node (node (lf 1122313) (lf 12080513076) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 91269867290656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530389) (lf 7969741119849947774998) (lf 119311307530389) (lf 119311307530389)) (lf 17249042624)) (node (node (lf 2214731789) (lf 86868935426078) (lf 2214731789) (lf 2214731789)) (node (lf 135801968320663) (lf 1044942876092203076) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 9076545771971115532324) (lf 14832804045) (lf 14832804045)) (lf 3375445)) (node (node (lf 48929945346057) (lf 1008906378532274230) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592311) (lf 972852292208558088) (lf 4362592311) (lf 4362592311)) (node (lf 15638257831) (lf 9003056044246666379320) (lf 15638257831) (lf 15638257831)) (lf 774708756708950046)) (node (node (lf 1026915284114751620) (lf 828747552983023628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286981) (lf 1071934784021987342) (lf 5973286981) (lf 5973286981)) (lf 16577880275) (lf 864770300809052176)))) (node (node (node (node (lf 1335443) (lf 10201464856) (lf 1335443) (lf 1335443)) (node (lf 7046750217) (lf 891797947900542990) (lf 7046750217) (lf 7046750217)) (node (lf 130305886871693) (lf 9003083042754686468110) (lf 130305886871693) (lf 130305886871693)) (lf 974903)) (node (node (lf 9887652990688889487364) (lf 16912449608) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 891802896575283236) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 882795691481792544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260685)) (node (node (lf 14161436819) (lf 94563771990060) (lf 14161436819) (lf 14161436819)) (node (lf 4362543129) (lf 1130538759688732742) (lf 4362543129) (lf 4362543129)) (node (lf 140752589668568) (lf 1153030367264423972) (lf 140752589668568) (lf 140752589668568)) (lf 3375481)) (node (node (lf 119309428007049) (lf 116555749425224) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115624304824) (lf 7305793433487435923464) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040960235) (lf 1153056757691367492) (lf 16040960235) (lf 16040960235)) (lf 112163273179212))) (node (node (node (lf 13221568645) (lf 116558836432926) (lf 13221568645) (lf 13221568645)) (node (lf 7315234853) (lf 882790749048438804) (lf 7315234853) (lf 7315234853)) (node (lf 7583948877) (lf 8560117993903508357140) (lf 7583948877) (lf 7583948877)) (lf 7852466233)) (node (node (lf 1171471) (lf 138553498501216) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 1130511269750145062) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622493337) (lf 1044942872669356064) (lf 123709622493337) (lf 123709622493337)) (lf 3309861)) (node (node (lf 30238650343447) (lf 95662746697774) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 140754334580840) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 9076626837863919976486) (lf 1925315) (lf 1925315)) (lf 3539327)) (node (node (lf 855771350710796430) (lf 747682759421771784) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 8707908112678497615880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135037413930401964) (lf 8781695132953935151192) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 9664593936))) (node (node (node (lf 4765048839) (lf 105564793733166) (lf 4765048839) (lf 4765048839)) (node (lf 7449468967) (lf 891797948437413910) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473472743178256) (lf 1062931982679539734) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 141304224653533)) (node (node (lf 783713206178758790) (lf 819741998834958366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 891813891691561016) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 1099005860212703264) (lf 1728715) (lf 1728715)) (lf 3342661)) (node (node (lf 819742003801809042) (lf 98961818452020) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4362575925) (lf 7305577260705321746440) (lf 4362575925) (lf 4362575925)) (node (lf 16443547845) (lf 8560172056890246201400) (lf 16443547845) (lf 16443547845)) (lf 1335368)) (node (node (lf 319523) (lf 1107970729612066824) (lf 319523) (lf 319523)) (node (lf 126457193447558) (lf 8560172032700990390284) (lf 126457193447558) (lf 126457193447558)) (lf 7584211053) (lf 783705504831881232))) (node (node (node (lf 84122371432583) (lf 12214517814) (lf 84122371432583) (lf 84122371432583)) (node (lf 4362461229) (lf 107762541953056) (lf 4362461229) (lf 4362461229)) (node (lf 134704738771141) (lf 8560117995003019984918) (lf 134704738771141) (lf 134704738771141)) (lf 3162371)) (node (node (lf 139273) (lf 783720898397323308) (lf 139273) (lf 139273)) (node (lf 9076626847213796245654) (lf 1071964473856475204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794719) (lf 7969822192339821985828) (lf 794719) (lf 794719)) (lf 3490135)) (node (node (lf 31337759285257) (lf 8265060184905422045248) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 6125057697579801018376) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 9076897063737167347768) (lf 16577781959) (lf 16577781959)) (lf 783720904101576748)) (node (node (lf 3691372583) (lf 1044920335097200652) (lf 3691372583) (lf 3691372583)) (node (lf 48933166948361) (lf 7231862345302922264590) (lf 48933166948361) (lf 48933166948361)) (lf 2007157) (lf 79172353982480))))))
set_option maxRecDepth 524288 in
private def p21963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fde1c68bf684db06d4062420b80ca078c735857d04d209b41054eeb80ca3a52105c20b1dd30ba41ad4ee78af21892756c03f1d1938b637286a501910bde0f182f71c5908360f1820d037d081e0f182f30b02081a74ac1e31d5915261d585491d293b962c082f31c713a6e74d8624877f0eac1df4ee3890206742614ee180da388a756c5811d593b7e02480bc9dbb06647694edb80e238da23bc47709d13b6627b848a8e3315d4180c3b106011c4e12e856f03be0eb421c8ed90e261c6438e86cb0dca1b0435583d9040205140644ed9887216742ef85ce8d431c9c3504ed78e3a1c4a76ac19b1da700ec0444ea78aaa12047534ed188d600d40934ecf8aa2167c2de4ecd856611bc0934ecb8ad610e41ea418b83c6062a722c18f011112460f18e44891b123426784909d9300c4089846b02490f361d783cc9d8f0f54762c0c70d4a1b92761c34104e13b062cb852f0c491ac62bb8eb2829700d42358113077e052c36a87270d61108e1d784228b6316742d84ebf88ca13a275ec5390a76008a211c045084a0f2a20ec423083a13a275dc0551d453ae632e86769d6f078c1054eb58aea3ace2aa85969d631ba42e787030e2d3abe12f85ce9d5b0bcc1054ea7875e3a9a755c23706b53aa62f886249d4f01241e64ea58aee391a751c3ad0ada124c1eb4ea1801200642af847f07993a7e36b86e29d3b13642134e9b8a7a174a74cc5bb0a7a184274bc0731c413a5623583be9d27157c23f86be8baf0ebc2eb4e9185a61b9a747c56d09320f5a746c1950df7018c04443df8afe0c0603383de85ff0bfc1a383008d4b1c7435246b5801205721edc3b107b50b4e38a86b4859f0b4c19f82ce831701cc37d418182c6309c0c08cb282c705fc0c58c2a82bf058c00a815e8c33078402181f28c2b0c8418e88288b87186429786148b7f170c29685be9317180c302898a9d1719dc28f4e898b3e174a743c093016908361c7839104193a1608a815c9d0714ac29685d29be7156c21285c28da7024c06a462d8c9a19e2314c6290a6e18b2364c1ad1be613a2290c3891c4907460e88e828a3f1484266851e86771cfc19d86d30d911c9617187390d8f1c943634e83903a07244214e818a56174a73fc50d0a3139f673e81d5039e202a73ec811039220da73dc093016d39e623185fc9cef024c06b42b9857204da73ac1e50462008a739c5710ba137261c4839e9aff15bc1eac3ad07a935c66bf863d0c7635c26bfcd7f0c823722738c3ad00be0f5a724c1951c9118c631986311ad539be0f1857d0a8d39b6085808a9cd715f403282089cd30224733c08b00c2042a39ac4730d7d1cce72f86ee8dc31b8439386908def1ccc39a86f69ccb101c1f689cc9cc708bc1384e61886a1fe237cc7250df11afe1d7803f079917de2a3864f0bee13a20f6c1dd0d7e07b2391c7310c8e1a2e3458722877b0eac1de4e5f8e4e1b8272ece5d195a083c6524e5d844a086464d4e5b89aa139c2144e59910a20e40e58812984705e40b78185184528ce5438a4302f205a44e8806314c926d651989b702d226d2519c17902de28ca72bc3650cad39562b885908be7193c2f94a8595222a1431a8a869ca70eac2a483f9077917ce2f984e89ca3183433140bd822a04e205cc0b9001602f2347c38f0d1d182e0d5837d027e06da303c60b0c0e151a727c3670b5e196a0e1c1ad0385393624f8e4b8dba1ae20ebc81f039221120e8c1d703a2202a332c4fb0cc9000600280010753105405043a783c200f42b082c103f102361d4833d074d022e046800901153926031808a8d0b01241e44683800e1a1434143e180e20f82382cde70e091ade39286b687c30ec42bf83e09c8f078c178820a9c8b15dc1054e4385520d6a720c01b02b938fe1d781e10096008a71ec22f04a11ab639486ac8e231c9c3884a2d945e28b42744e3b8ac6012c1e54e398be218aa71bc5751c4538d608b835a9c67008c04dc1b101351c0638a870087bb0ec41ee4e318af6160c1394e2f8b3e1742716c581041538ae0f1820c9c5304ac09880229c4f14f43094e25845e09da711c3b107c138861d8858307c11a7638e869c9c3f1b6c357c7150d5d1c3e38e870e9c3b17c4308470989e610a237fc64d0cc91b5e39486d68df7160c10546ed8e6a1bea346c68d0dd91bf638486fe8dbb1a2c37e46bf8dba1c0c35f4e1b86d637e270cc1ad0362035a70bc60306ca196270ac59f0b75384e182839e9c2308bc1394e0f8ae61642706c52b0c4d382e31c8ce08b3718d465b45998b3214ac2cd4e098a6e14f42e84e078a5614b42e84e058a0e37ba701c5710b3119a628385c70cd138061b5839e9bff0ca46f14dfd866a0b8a6fdc1e503ce0d6a6fcc22f04ad37de32683730b6e199a6fac061010e002c06b46cf8d9e0e626f9c11d03850ed61d983b509d12fde150870c8e370d8444f470d845e0dbc1ad46cf8e5a1b3a368c13303511a3e0d68153038517662a985908baf157c1e640dd818603722e5c5d70a6a176206ec5cb17ed036e06d801301b91a0634786d08a531a0438685288d8b1c6c3624df18a1619ba6f7c5c70cdd37b61c486768e5f045401141c5835a0712396c72f0e5937ae28481ab0b8e0e1433781b91bd31cf435dc7090d75379e39a87329bcb0cfc17d4de386d20e7a6f0c7330e6a1b326efc40b084d16962d2835509d1) (ReplayFast.packedGroup 6 0x9b2365c9991ec623ba22fc4f30852115e26c851884db3d74169879d00022f3c22b80570d9600ec22f84351ca209b222fcd0b1a2a2f547af8f230062394c36c869b0e4e117a365c00105a61e747ae8bcf08ae015c3658d131a1a34845eb8c39075a10d40188e530122044c3cd8f428d9739446858d1517aa328461b80311ca6387c3654e51886a12544cb4bcd892a125c68e4457979a314c6378c7118da31ac2888435082a00c4729845718671a6c36c426d9a1a34845eb8ca304da00c477a8e528f3b39440338e37186634341fc8d2085a70b4c3ce8f0d0336067c7498be917fa3a3e60482cf1d1d3c36000879d05a6300c7868c050ff7300c0008bed0e32300424a8bcf02161fea786cbed007e059c3fc8c0100ba12542b383d70dce1c043fe8e338a222fca3fec4bd0c76119c78647f987be18d4605479d85a600fc1d780011eba1ff40cd819f1d262f3c1678f19086a1fe43ce895d00fe308471988ef08ba06d47b24e338382135c7194c21984231a41598c729ecb30941598ca69e333c6467e4f1b87960f242af848a99ff3c6c67f47fd9eba0b4c00087fd1ec63d9421a8c6d194206d441c4f65979e042c3fc4f638a1a07023fecbcf05a6042c3fe426d97ae31bc048826c9ec33454689864119f9398628889a08ffb1ff47308f5f9a261444650421d99fe348410e8cee9a3310dc21a8d189ebb019c1ee42d38b320b4a7adc4350f713d662b88eb29c6706fc0e08347069213640908e328f9b1f2c22187cc8f9f1f2c22287ce9eaf33f41f58cfe9eab31bc1f58c6c85a700047aa806700ca3ccc1698f1e9eab00fc08580869ea73014796819f1d262ff431e8c089ea334546978c3b086a0acc46d4aa1953e2a842744f4f98e20fb463642d382da067c79a819b02ce3d141d683ed00b631c45ec8cf118760b6408981b5012200b40ef814705a6001a7a6cc71036a32927a5cd2f05661f927a2c16d1a2a3cd47498f3f8c7a346a792cc67036a326a22ecc69036a3272000c45d007200047364f03882a0ef2735c3bd0a460f52000ce6b00c6000471b845d00723c0a735c063000238dc22e803f001a39440ca815d02c20e3c73581c49e0b33b410a8cfc804b30041f18bfe8003117401f800d00c63c9479f8f0502ba0584045838f1e8a000417b82f1004a30147a4c22b17f9009621a8d151a3a18dc67e400181c200e401f802500022f2c5ff8415038a133426c8f478852224a000c4351a2a2f546858ced01220eac72981df00b21b5436c867f0d3a00027a2c45d007e3c9444a4f438cfe1b5278ecf1d19f93d0668a821919d93c1679f845d007e00e47928f0381022f3c3fc8f0517e610d46504bcf9e062fcc0738bce9e4b018c7924f3f80c60f72792c3dd1e0f3c9468a83f91a1530ce20183f71a1d11762cc806307ba3c1c04380891d1a03840c9818f02da33fc5fe8d0119fa3274619851100b6159c21a83d50dc61b9436b869b0a92117422b8cfb0bce10447908d029e7b03bc3fc4f3b8396205a79cc7331afd3cde2b383d49e6b34041f68cfc9e6730141f68c009e6330141fc8bfe9e5f159c2f683d50e671ccc22e4f2d9806100c6024f2b8bda17946964f298aa21642793c2151935394e20a8e529e4b0fb41f18d0e858b0b142434f238822105420b8d0b1a2e3c862ad83ca8e53159c2f687289e3f32941f68ca09e2f328c1f58ca09e0f018c1ee8e8d1e2e166478389971d920bdc78e822b1a42124c6984f1d8456345278dc22b1a413c6618282cf186e3a3c68d4f1782da39443588f0b9e160fac10a8cee9e1708546764f079e163c1a78ace091dcd3c4e1c78f118a1a0712787c5711c5d3c361e6855f18113c2e21a8f09980619046024f079a26190468a4f058f6a3c0e07780f91795301e21a8433180d05b60b68d1307da3482764c22b042a33c274dc57d04113a3e159886c9ca3394468983e31a1939461fb83eb1a151ca61ea86e50d36117428784c48e4f17b468a471d98760fb461b47158d5e001a0b6c40307d634520a5c16d02951c4e0308e228e070164389420d835a0832379c5791d351b2e0be8ec88b4b19442d24631875a3a3a15cc11705710616317863082c706140b141b98c9a39420d5c1ab03710eee1d583ba87830eac1e041bb835606ea0dbc1ab036d08060ef820087af0eb41eb43d9875a0f622a4c3fd0a911aae36586aa8d2f1b2c34b46e98e061ba2354c7030d511af638a86bc8d371c7437946898e521a6a33fc7270cfd001e34480068d0f1a1c003467f8cfe001a74cc65d0ab23a62780c53d0b753bfe2b7805f086a0f52765c05b1d953bf60cf808a9d770fcc75d4e798c9e39e26bfc05f1afd199632686648d0b0ebc34245fd87123802090c1af0241103e32785fc8413078c10443b38766103a0fdc1e103f507e60f081f883eb07840fa41f783c207da102c1e304090f261d783c8879f0ebc1e746638c9a198a156c1e7055907ce0f081f2838306b40e041c7835a071a0dfc1ad037d199e326866687970ebc1e543c7875e0f1a17bc06f05ed3a960378ea49c770ebc71d4df789f637da77dc05b00be2fea77cc34f06920bea77bc32f06d20cc20a6c14d00453bd635086d48a4b032c01142598a4a173a12ac25506820962779c1230349152601a85489de3019c777c57b1c450f7e1d883de9ddb167c2dc44238ab6108a735c50d0989)) (q (ReplayFast.packedGroup 6 0x397c73546f580b63b2c1308ec48dcf160410446c1846e151a35ec12100451aae0da849911e91a9e74f8eca8d4319842df45f9890a0f3a2b4c5350b71032602b80c88a9330cc1eb405984ba03c402c80910062105406386a30d421a2437780a305261162064c1b501911316652864119390ea601a80ef01220ea222ec55b079d0b4e1758160804b13c424440018002019401282d288b711bc4ce444d825a04821ebc0311ca5076e2a683be8003166400040a1814223c409f896e8143050c0a088dc800300045fd82191809000600080a11eba113402b8025011603847a08e5d086a20b40da817303b633c43948cee83b710d402b83d68143076c05085991e66301479883df1d26302c3178c0883b700940ed806505a7022401c8e6c856700fc2aa83ca83b716647ae8001004a02847648f351e9e3c7c0ed84350b1e345210ec4d90a39076e0da808b01c20acc16980571e0e3a4c0ed821d08463d0412e8219019234ac35287030dca1b0469683d90402126416a845b1a61076e0da80571e0e024406286a70d7a1314771850f0e3a05a40ed445b8af23bdc1978ee30c5617e416842d38ad215bc68a42b399da0fb4678421d97b20fb45ea40a1804a08740508f2d18061c641f58c00843b1e7401f820d80ca0222050c02500023d740b6808b01c21e7401f8555079610447aa8f170216108c05083eb19de348c3818e551a4902860da805719da3d7c68b825d0bd6028472a8d188143032422d86ab0de90096012821d0336067c0508be917fa08347a48c050aee1764747420d97fa08545fd40a1843a067c0cd8f5d004a028401c80010a920b4c07086e7086a1c042bb820d0bb20b3c3cd88ef036a3094653895d056611723cdc2cf18422572380c05b086a1c04675845d07ad1c0638082151e491c0647781bf071e0e2c4b6830b12f51b9e6368c37194233f40da8f050aee08342ec82cf1a360acc46c42d3833e1f3c16984351e7a3c9c64e42d398da328467e8ced01de06d416c87c905a61faa2a4c19f1e3a10d42a480650d5a1b9c22e88ee8dcf1ab4477822b1e991ab60df838f072208122a4c19f04d912f61c581be843b166410e43d79dfe0974716421d9eba0094050803902ce000410e854917da30146018c010ace125402e83d70dce1c0471987fd097a2ffc23486350c8230246058ee517f9152610e8f5d004a00042a48eeb0d5a10d44cb879b1ca21264694479b98de124c63a46ad98da344c6508f5f179a06d44d08f6311e115262a48f611ca233fa2a4cc69045631c210ecf5d004a028401c8167000208740cc86ad17da2fa45f98c0517f6300c600856900be125428883d70dc61b9c36b87010a921ff45ff46ad9eba00940008f41089a39440a3444d98ce0864638421d843a3c245fe421d9eba0094000821c85a70e3c0df421d9e3a08747648e5118d1070604b80b6828f348410c8cee804b02840b3800105a61e740cd819f1eba3c1c012879b00ae1fc40da87e9038201942bb820d1d6e176416a82cf089a10d46858c371a36044c01a82b308de051c09386ad0d65113618c88da83831e740cf819b1eba1fa43cd80250fe206d478380390f9a01fc22687e51e0e0704260c5731d8107063f4879b004a1fc40da82ff0fce07047b184d7099a123c260444d8bb214e429d85710ae6346417f87e703823d8c26b844c8fd333f41f18cfa889b1f9c0df8347067a0e2c09082c9004602a43f4844d12c20c1c4ba47e9863a25f23f3c31111bd1f363cd80250f3a1fc40da80ef1e0e067c0cd87cd059e1ee422184351a1630dc67e8d1b056611bc3f384bf0fd11f363e687e5886a3c123e6c8050f9606fc1a3833d07161f3416487e50c3a341a3f8cc9f07c63282169c00105a62fb43f88f3318020fac601819b033e3a4c3588be917fa30241678bfb05660b647ac8c0712a51fc60338e371ea51fb64a3814512611f3e03280868f9b15cc75442d381420ebc01c8f5d05a6066c0cc816d1eae15541e683cb026604ac3e6807f01523c2c0f180228f9b00047aa8f17036a03bc3e781bf1ec60e3c1c586290fd90836032857704190b4e7ae80a100720004169819f1d260b3c3f88555079a1cd425f86b113321f346508c25193a326c653843505b20acc4a9c95305fe2f2e2b98eb28f9b15544cc803907960f3427b8423075e06d43e6807f0152165c29d8571004634640908347037e20f23e6c1b501de0b3c3e681bf067a0e3c1c586670c5219e43f68d08933331a463986330b2e15cc63a47f185a6067c74982cf1eba3c7c79a80ef0fe201fc7a283ed086a3d2c61d47f185a63a4c0008f5d033e0b3c79a8f4f1e3e06d44cc81bf07220e3c1028ec88fdb1f9422184350fda0b7468e47e58fca0c543f849999ea20fb479f499383c615f475b80230ff70a9c09042d39eba16640b6426d9d92340410c8cea8143059c00082d304da066c5e780a102161ed23fcc46f13251a7e29183bc81432f3c0508f310e320092050cf5d0f36015c34f83e3086a2f4c61a8c9f012200b40da80c50d461a9c34486bd014211340ed469f80ae342c5ea8ca10062105404881b501421a6434f86a10d7a031422181da8f3731b41f18c6a84db0b4c000879d04da2f2c5ff8bed18061e6c600805d092a1fe4602879d0ff51fe601885671ca63a7c1eb479b80ce38dc3fc8c048e4f137c214426d8b32) (q (ReplayFast.packedGroup 6 0xa2443042658a160e1419a8265064e227422b866f0cda171c30f896c88af19cc19a8265064e0ca444e83050e721a2c44f887d10da187c3018c3484cb22742fe850b070a099460e866e84cb115c2e4826488af17f443042658ce6099444f433788ae10b2132c6550e761b1439b872d070a0dac61c839f068e0d241c3825710fa169c61b810b066e02fc0ff82648cab1cdc396836b073e0d1c32a8893016230e261bc65b0cae13b42ff8603186d30e614687b48cab13bc2d48e170caa17fc3008c37912e21b409982cc986b162c3224c2180d6008a60ec5c90b8e24fa29ec52f0a79302e03080de866b204c0b381cd1816307472c8335016222741c2850b1842042c05f866f0e7a1aec0dd8141113130ce44f8c2589da385a19ac89311362274610850b070a19bc39b87390e7a1cb436386bb066a02341cf8673070e227c43e84ef0b5204fc189861f1bfa196a19ac385060a3094339889f09de16a470b865b10da0cd44a9887d027e187c1714c258a160e141d28bed070e218443e813f0376030c44a4c218b8e225260ec1c90f69302e1b58e588d1f14343474c0986da2fb25e4c391179130161c2866d1bd206aa601c57f07b530062e6866e97f72fec4574bff89da180432c4bfd8c3e37725fdc5cd10d12fde3238bf38d161ce25f6c38907492fa61c4827688eb11d42744be787a6128a5ebc6230cd92f3e2838bcd86fe187c3364bc981a63c425a6c0d304ed2d2e2d788c08dfb1bf439e4b498ac207d24d0c7310d16192a4cccc1919aa06d4646497b876613a24bac251046616e24b0c48b090e25760248f208a7b14f42dc4953870e0c8c6f14917808e07ca478c55703e9237e03883dc87470e1c19383a291bb063c74248d98aae20b601e81f68e5f01a4397471d80d61c72412c06d1ddd076e23781da88fb01ac23e4821808607da3a1c5630e851b0e02386c28277010409d480580de391a3fec0470ac20b1c0fc47f5808a0f223f9c56300960f3a3f5c53d0a5a185a3a1c04b07991b862088e3a8d87155c354c2bf03f11a662a78f0284030a8417e402d840200b46e7424b8aea165a016c24b1a6a155c0168bc9042e356c33fc5770b2d092e016822317910806016822d179103d62c18208819315ac02a8027086603d41ea86e100f9016615e824a805b016401c802d0fd635ec0cf808901163a34027806700ca01840708c991b6a356c60e8ce50ade09741078219086a34d46e780c90aae1aa4352859703ee1b0c3728571048a08041ec827502862092218c19f0111016601687eb1af6067c02c803f1cd101665f380fb086232646ce83ab006210543a18c1d0122015c33f806700ca36d46ad83e3086a016233fc43119322f9c01687eb1af6067c76e808918a200f40898d3503ba08f433f869901451d0e01687eb1af6067c2188c9900c23b740448ce518a200f40b487431a6910c60168e8d007a10c469a47f18206021a3f5c7eb044234d23f5c7eb169a2d2c3ea82151ab51fbe01e80868fd708ac6e747e980c2040c0ca80848f3715840fc46cb85420e3417e402d805a019c3658d35007a1e6c0fc87e78a56388a3cdc02d00ce1e6c6e786cb1a6a00f4044822b043235ec6ad832503151e6e38c802c8a2302c4215402d8f3636d46e283eb16962d343658d350faa356c01e802d183a01840448511042a35ea288cdb51b8a064c64c8495113100b65a58b4d0d9634d43ea8d5b0aae36d401680e11b8a10d467285111e7217942ca85711bad1f5601e806505ad1e762ab81f68f37373c3658d351b8a18ec6ec8641074e35ea365cdc5005a1b2c08181e904aa2f9c11e879d0faa1e6a3cec0611dde38dc6eb85e51b9e100c48b46cb8d961e6e2188c988d9730746e28ce50f3a373c3f386cb07d61e6a365c511036a04f436547e7886a1e6a3cec02d01c2307402b8dc519ca14440da813d08061f9c6da80670d9610dc3ce47e7886a3cba3eacdc51b6a12541f589148e93135c28c47439b3a07a45f38255085608f420a8820895b064c37d402d895a00b21dfc46b077d1ca60318086895b018c5a68b4b086234d401e87cd1af608ac10a84ac8863089410782211b9e356c7528d7a805b00b45f3803908621ca46da424b849607ca218c7431b8a326460e843119c91d0e0168be7007212f60308086805b371401684bd183919ae01e8254897b018404e8087007e00f46ce8d3504aa08f41fb87d501ee3392256cdcf05ae356a19dc1b50f510b5e2bb855704833adc10481f917ee07da04fc56303f100b604580e5017e027464c8dc5005a314401d819919ca35ec1cb81b5095a1f1c04f823b86d60e7c092c34904ad027e0728c9919ca06d41cb87c7024a34d405f8b49013e090411d82d71bfe07ca16bc37507120e1c3e187c504c20b5c19d866a895b06fc7b1838b0fde1fd425687f2824b039405f809d03d208f412a809f8fa612f43e0402d82ce03940488c9900ae0274089802d1de6049469a825503ba08f43a1809f0d3a1a1a092cc990226371401e83a7010e3764033846d1b6a04941d684950e921c523f2c56303ed1f36031819301051f2601e81f28f3b3bbc6eb479b8e3236d2394c067010d10c60778435092a2012215c42b09a210c238ec26f0afa38aa292c1150a4a3a1223ec26f1d3511de23e84768e070c9c1cf43a1870e0e82380c031082a116437886ef0dae) (ReplayFast.packedGroup 6 0x6c46fe84590dde397c1ea856b1d3638fc7878aac9bfb0a4c10b823d035e06c421984351d3638fc54a8aad1bfa09bc5094e9b89ce135421488a694932ab457486c314913a3e4ff89d1161a3a3c1f784e7035e13540d88223154a38fc7a34e8f835e06c420a8af71c7e3a161118aa49cb3388472c4e6d80a205ac03e8693014b1a240524e6b84a216fa734c26513d5398611e89109cb338dc6f88ae593a2085c56447f784522b923eec027005627e23e8c7d10fba1f4c14187f68fbb09fc14587d88fa31f443ee87e29c4f389c2dd47dd852e1f72729c22304522a62014c029004e27ba727c9cb07ce271a6f8cdf1035e06c47278e3f080e0fe44e34e4f9be2101c6f74df1845a393c4ec85e31be2271c4d783d7082a03ec36c869b08b210dc4d9810f1c311bd604880e508721bd2727c4190b3e08644df8e338afa17426f8c1af036238fc6f7c225137536d60d78047027135ee2cf8e6e94ff0bcc3134a5b83de0942505c4150ec5241e0d781b11d791d561aa834b036206b42b8857704e6037a2e0c5350b8110be79484198eaa0d0c1aa825709ce135420c8a03120e10bc57d8a0b13aa00f46bd8a5b162210541f1891094b710643aa890715f628fc71b83f9166128fe0d682651515282e20c8a0b045a2cc2505c2231552155c10b867f1599241e025803f1552203611189d48b4b024407280a288330d0c1aa82570eaa10646da89070486139c26a880d085a105c07d85a4901b241c121803f0076282c6f88a3f14fe03dc3d58081101a083c110822502d22af456d8af71d4a296a505c4d509ce00fc2178dee920f26bc01f803d007635ec4f7822513fe15c42ec89e713de27e41a184d506a2138c50582d1091e241a6dacdb5083208b44ff857113fe088c4f785570b25378e0d881ad01be09bc10b89f29b6b105c27384d5085a03cc121807706860d5412b85a5821e1f5a20cc755001e00441a1835504ae139c26e834b09aa138c2d2841904e6378c111822d045236d41a884e313de27fc4fb85570aee3a547294db589aa139c3aa84dd09c616941aa834b083209cc6f18223045a08a4727842f0686095c6da8e329ca7151c6ad840e9c9f003c008835109c6012c5528e531531378e1aa834b083209cc26a84dd09ce138c2d28755001e00441a88e4f1bc60edc6f88225044227444e18e538aee155474a85470bb2103a6f1ce4f135e090c1a1835504ae139c26a842f1bc6271a727c34306aa095c3aa84e709aa00fc01e842f1af636d4428490788de0ad44834df19be2012c01f89ba9be3271c01e8a9a91fb06bc0d6816702fe05ac54c8a5105e2056a20ccdf1083223f46fe4e2d809228da6fec9bb1b8a08b41048577154923f620c8df11b8a088c11282090aee274220ccdf1083227bc112820f13fe38ac4f9441989aa139c3aa803f085e0d0c1aa82571be238b46bd803f083237f454d4419807e089410788fd08322bdc7158abc9c5b2ab4112820f1c59391e06f8a2c9be30d0c1aa825709ce06bc26a81b11c7e10bc6f88aff1bde281a719c24310a138b65688b351c5715dc1044df189aa139c0d881af1c7e10bc3aa803d06860d5412b8df1135e085c4f982090aee08b44ff4df1848637c46fec41911fb23f42e689189be3271c10b8abd041215dc1168af69bdf090c6f1c41910a135ee6f18d7b1405378e11e8243155137666ec826104ba2b426ecc4e709ba13542718a151baf097c5164dcf836206b406f4783835e06c46e747558f060d0c1aa8257035e06c43aa823f048627bc6e7c1f703c214c4011475586860d5412b81af03621d4c3aa80229b8b37141078223137d371654a8217137536766ce822504322a526cecaa5041e2b223c1c1af0362280c3c1802303c22aa411e834306aa095c3a9478386860d5412b8783159a36741078aa89b3b14c40fb4783835e06c40f180230a621e0c5018d9d03ee2aa26cec23d0ea91e0e6ce84d509ce0ebc217823f0f0636d620b841313f136762988d9d04861d526cec1f713dd35ee11f89ee837313e41b881b89ab70b040fa4d358ab615642434d2983ca078c1384d25846a09da691c38f02a606fa68dc3e307f62e6213cc5a1076509d613c834904e932862828ca08d8b19b45f983150d890996132889c8cb713d432d4d19871209ca689c36d0ce60e8a680c36d0ce60e9267dc50b070a188c67d426584ca3402686c06b040934261c28df09a030a4c4274cff8aba07da37fc3891bfd196e33986fe89df13bc32d4cfd8c8e2fcc3364cfb828a19c46f481ba99d701bc10246f989de393a238c6f908e13396040810e994f0dec22bc50308ad32961bd866c84cb099441c4703870e1c0a37bc4610952187423886f70cd932861c28456993f13cc28c4c99815a326264ecde7193714241c28dee9933029c0114c73816216dc19b4c6d8ab60f32635c50b179931a6058810e98cf157c1e54c5180d609da60ecbf30c8909961328c1d110930ee23281209873080c0688270986f0a144304c1d8536227222bc61d0cd90cd628480c303750b8e128855d03f10996132889d0bfa115a132c335064e21f419a8329060a227413282e292df0dac5f642e38a160e14436829f0b16187c33687390d8e1a2c1718649028a3982362c6050c8d0996132889c85c30a7c30f81ff05c21b1c39c8bcc8cab187430f896e84cb0dac1328bed08af)))) (q (q (ReplayFast.packedGroup 6 0x14c0f185db07760ea405283ed07f22bba052c3a90776014c052857d0412096c07880fb0b8a00a40f185db03fa0f5c57786950ace016c04884351d8d0f5e0d881af00a6078c1eb8023014a11f407880fb09ce135401485db08521054085874487af0ea41dd85ed0832014c01481e30bb60294787847d01e203ec01e842f082a0f5c36c869b08b208945098435153d0ea61dd841900a600a40f185db014a3c3c23e80f1035e06c41d88023007a00ec21783d70db21a741128a13146e0ea4539442f807a1a5a1ddc41900a6139c26a802903c6176c21480a51e1e11f40788355035e0d0c0d88af7082a0eec1d88023007a0944552823d10a10eee51285db15ee2c341f18435132103c6052841901e23c3c4ff40f180a6029423e89e501e200a40f181af03620eec01e8023076227f421a810b0e8d0eee11289ee814b00a402981e30bb606bc0d880a5007a008c1d8842f0a9210541dd87668a930ec42a48766885f139c26a84290ec502960148053085e02940f185db06aa0d0c1288e2109ce1354214867f12321a5c20a86308d2f2bdc1128a9a8cff0eec2a4841512220f8c1fc8b0c8a932bbc2198afe814b08e405281e9807a1e0a052c1e30bb607a405283f913fe08f455240a583c6152471080a48a93176c0f485490c6327bc11289fe8a9303ec11e8415154a2ab42a4869083d307a44fc400388661054001442f80a615dc21745d594e6088453d40a589ce137426a84e313fa08f45504053814a014c6ce84e709ba13542718e370ba9176e0d781b1075e00fc01145d59582083c55040a580a618c41a583550cfe09c427380a50686014c128802909aa17542ed84290d2e105473080fb152a3bec509856f086a024412e8ec68bb70d2c1aa82710baa06bc0d8803f120e008c2a0878b0bb637622eac1af03620f8c34b803f120e008c2a085d51bb21dfc3c7823d180d1a5e54d8a1b157a08f421a825d11fd19fe0298d9d0832154434f463193e6083c4f742598ab600fc1e540a5814a0d0c1aa805304a2106427384d5075e10a41a58dcf04b209ca0f4c23d153502961a1835500a6094420c84e709aa0ebc214834b04e202940f48dd904b33b3c6ce41e98f1a1e4420a8435143502964f989e5086a09743c84053836206bc71f84e709aa10a40f08029007a008c0298419035a02944fc83e31cd102960d881af03c200f401189071c7e15745058abd0432165c57b4053876227f45058aee8063078401e80228053014c01480311be23964747841904b207a4318841513fa02941dd463195de10cc21a8aff1436167c2b885d504de085c55e41e98062014c0148259082237c472c8e8f0832139c1aa81af0686137426a84e3036238fc1288ecf0c6210cc0f443bb877627f2014c1af036200a471f87dc84b3014c72c825913fa0fbc07f84191be23a3c33f85650ad638bc503467f80aa0f5410b822304521bac4f989ef13ee1a5c3618ea500fa279c0b589e884b337c472c8e8f0062105412c867f00a603fc20c8df11cb23a3c2a8880702121a7e3aa85928cff10642f28f0f15fd09660298031082237c472c8e8f08320d540d78343036238fc1288ecf115e17940f4c2231559014e01884111be23964747841906aa06bc1a181b1135e272c20a89c71c7e09444dd8ecf047a27642f28433124100c620c8df11cb23a3c0d781b100a626bc0f489bb1c7e271c787825880070f8c01884590e021bc40018689014509664e583e3006203ec0d881ad13b21794219856b0dea1a444d986f10dde037c36b871104b609641de41e980a626bc72c89cb1be23a3c20c8355068607a411e8251044237144e18ea51d2a26dc4ef84991e1e247c21989d880a7396427381af09ba135427181b100a60fbc1fd8aef1c7e18c61118aa080a710646f88e591d1e154402982170cfe27ca1ddc433140d029621a8de313c9014e02980a506860d540f48251109d0296029802701fe37c472c8e8f09ce0d540d7834309ba135427181b1014a0944550805504523714729863103c63a9474a86eb14a22acc34b849900fa1e1c48d88fd004638b472d40a580a603fc6f88e591d1e0294013821704522b0456f8ea50d86297c7368a40814b014c01380ff07760294371469595fe1a5450d43bb80a603fc6f88e591d1e106411483ba8d2b11f455e43bb80aa06c40d78e3f004e0eec34a85230dbe35fc1ea869f15791b7e21984351e1e139c1aa84dd0696135427181b1035a09cc72346958d86015436f869700fa085c2918167035e06b451c816b02ba294a291c5510cfd0eee02a81b1035e38fc0138adb042e2ae429186930de201f41dd86d90d3a169450c847d15d21a462f2843308b10eee0b381b1035e38fc56d81ad0776119c6da8a3d02ba05ac52b45238dae1a241de85a50a4628641ea847d08662ba2029c02701fe10646f88e591d1e154427381af09aa06c411c823d00a61a4c34886950dae397c34d82290c6238fc2148ecf036206bc71f8783008e29242f2845908662b7c5778a411ab6076c58c4a4995fe292457481db1ab62d3a318c4e709ba13542718aa1153201546e28ea51d2a29443188ab280a737c472c8e8f1bfa015402980511582297c752822915bd37f611e802701fe37c472c8e8f00fa085c1148dfd15822a7c56f8ea50d86297c0b58a409bfb0a4c11e80ff1be239647478419035e) (q (ReplayFast.packedGroup 6 0x2f5a217c4ff0a25108672681b6883714140a081b6881f144c382866c86a3054c1c782f886970714132433984e609dc0498c2085cf0d845ff42e58b6e19920fdc043049e07ea103c41b084213a20e6c2e706720b92024c0490bf101ce0d781b100e504260e687bc81d30fd42008aee81cf01a406f40c780c21a5a03ac0b10b7101ce0f08043004500c6073802780ea00c41dd80910bb600a40398075006202442ed8029085e0eec035806f06aa0d2c1168b0d14ca289406380270baa09dc59a8b3b04c21a52063c435161902461168e84806301d401880f713a2176c6f740278b3e01d41a884e3077615f42178805045a088c5868a2514ca2a941d6805501d215742ed802913fe00640048027012239bc0fc81f7057e0b0411c8a43081e044c103825b018e1a8c35286890d061b942d285270212104471d8af6885f08b43fb407580ea00c429185db01ee00a4037807100d23c3c22c860b085e085c560460b842e2852217c02900d20d2c037835504e2039421c8dd9020a1f8203ac5230bb600a40188355069606b479485750aee15c403a8273085d176e02185da8a4700c42918dc48bab0d541a5820718a23a52185c435132d03ce2f0899a81e303cc07889d0820f010408341e98b1e0992079c0f31592084455240f3843e089c54a40f1937e084c4dd40ef961a0fa457b40ed831e020a018c5d500620d541a581ad01e207a4030806504e218c403f80ef14ae286455c80ed036a09743e140ef83d218c403f803106a20d2c078806505f201842ea8343073e03cc30581ad036a03bc3e3830b0f89182e10a8a148bb7157412781f683d300a401c80a5120e07a40d781b10bb6008c0f185951b39176e2ea81ad076209942ed876d07a61d9a2edc0310c162b7a078c5d5035e06c40318029007207a434f8d9d03c6176c01183b10df606b40ca80f08d3f018c0148039014a241c2cb45d58d3e29dc0328031005207a42ea469f8062085453d460b89ce137426a84e3005208840f48aa081e708545294031835a18c40cf80f30062078c74a85db0a4638840298265150900c6305871901e6182c1d880311b39182e079860b1c321a5e08180288c1703cc318860b0d2e02044838f288d2f1b8c043460b8c620f5c0cf80f3035e06c40d686ab04ca014c71f80010c160fac34f40f38c62064c0cf81ad00c2019403380f307ae099434b8a6307d6297a34bc631033e064c030806500ce03cc03f80090332135427180530d2e31b41d3848a8d5706b453b8ac915822b141f8826481e70d541a58351035a15447878e0f04f60c0c07986f114ee2b5c50a8ac115a210e435546f18de2287c58e8b151612098c16f849712651bc626e84e709aa138c0d686f116a22a3c51682df093206d447046f1835a1bc45118a31092a0b7c49985cd12e51bc613184390ddf1fb446a40f386aa0d2c13d8a63141a294c52f8a6b14de124c13180f283d3093c0f446318c621bae00486e3807200a236fce7d0f4502960d781b101491a5e37181ad0d2e1bac36f860b15811bae512821314291b8e26e84e709aa138c0d68aa1142629cc36fc435036a03bc3e5469f9646084c562469794ee084c54346318c62022403285991b391a5624c89468c6315740fb824f1cce00a2305cb0d04262a7a05bc355068606c405b80b90086094a084c3e907a9039e0d68a8b04ca18c451480e7162210d434b869502122aa41a18351035a0fb41f58b31164e3a4c7538b4505a2291c15a88db0f2a06d42ed806314d1039e34a80e71406011434b80670c151a5e318810901ce280c1aa834304a6043420c469582122aa40738a0309ce1354213880d06aa0d0c0d8803904a602ea318c1091552039c50183550686094c20c81031019106627384d5036202e405a8045084d042651f810913aa0fbc2038b111662155c12541098212039c501804306860d440338b1107da0f8c1f58b3115f62c9c2ab879d05663a9c75081f901623bf4166410981ce280c02181e1035e06c471f802307622bec1f18b1081cf02740738a290832042410b89d488332b3403580288213039c514809d083100c60d781b10061039e07389d5021210dc21a8b411de22c42084c0e713aa139c26a809d085a04240338b110c622bec0338b11035a2a2c13282b307da2cc2318c41507c62642084c0e713aa139c26a809d085a042457d8415114104263b285da81cf039c05f809d00ee18c4014810900e63d6c588467f80de0bc41024631842e2b32305c9071c45159e0d688891e7620f20d5c50b0355106603084188a93002406f4459842e2b42217c10f01b507663ae874b03b21dba07ac07301e90f5e543821914ed0eee10b822d15910cee2858c6b1bd2182a07bc029001203dc4d9806b07760d0c1aa833b04ae1e746e2433b877600a407b89b300da01ac0348551137e0d541a58f0f13b209cc12f8e0f06750eee01480f7136601ac1d4c9bf0432274219dc9b7137e272c1a5835113be0c0c24c82df126507f638a812681ef00a407b806f136e02fc07281ad020a0cec4dc40fd9c9e274207bc0bf06aa0d2c4df827104ba039408287ac81e710e44a340e581ca00a407e80f701da26bc03089e481cb00a44f580e501e6284403089b881e30994029c0f100a60f9c1fe8b0881e32bbc57b83f115e5014e0298b0c814b14c4299802280a70f9459140298052) (ReplayFast.packedGroup 6 0x2026328864f03c20ebc2b185469007190431a8aea900318dc596442f86da10ba3f7c0650fdd16be40188090b5e2002401c5ad0b56200a393c4f70e4e123a083c03b020d103e1bd84eb081d29960e1826493d30c3c4f446078a1a0e2c0e140218546119400f8021091e04842b086070be907b62a781ec93b30b044ec4a6380c600ec722470b8e16362c1fb8da88e170fac1f18d928adf15bc738470789ee121a0f6c1ed078119660328208885f19cc331440f86c210bc20787070e161cb434086590c660e62391c7230cb1297e1b587028cfb15d41ed42e58cfa0b920ddc3850375295e30e84a28fef14143fb441b8396106a24fc37d093d1ca61c187288a3713c428d492186aa00c42d3834304ad0ce649083388def140c37b452580d214920a5c3ab02951b161bd86c4855706bc1554a5397420fe45dc485f867a0bf2402c013001202ea3e2c7c51a72085c5cb47c584521f123e3c4811009106e1bc841a80e301c471147c18026002405a469f8b06151a304c4250d3d10061fa8ba108022ee2165c347067a0b2a287c1e10f8107be1b7825303de095a084c50f02110a8e23282a2854b0a9430444ab835a12aa3c5c78b045208b457343f587ea36341f48da08f830794129440187ce2eb21fac3f50802360214ac7c705321f02140c28105322132140c2950502217a342cd0d0dce08021e3ce3b078e1a142af82ce94a3154c2ab82ca8fe715541e647a38fe60b2a084c1d10212143c0e887a8821304243d144ff8c3e21fa207c4ff081d1f2e3e58a51043208ac5c64a518f962e4410a8b9c89f713ec2134a498912122c30783ca889b02bc01142a3854611322e0c52b0b8111ee71d847a8f831f0414787c68c13182473c4a478a4e11ee24482c7090d11d623d847494870d1c09046f580821bd2520c55b078d1a7e2ad869e947f0a8c1684a3d80760b4235ec19903261af251cc0670fdd0af601e84bc856f0af415b4a37869e0d041684a31854604a40904a2d80d201ac3c746f19bf61bc41ad48dd80ce0432462c5370a561842367c2e706c21b3a3e3c8c505221f1a382c8dd0e09127e282814503750c1e24f8e1685c30c1c17042e986b60ba413849ab83d634124b2c5610c25258e4b189ab12c9258e301896281ab018406a808491c3002c4704a298326070a512c03d0105288e5f98648943f0c9c0464a1b828a116250cc30707060b824b1c60112c528562d58a148bef15fc2fb4a158c06195a46dc38511b6115a2cfce150b3e3a02172c37305c9284e1b9835a942315742dc49ab8c0a26aa2fac5f50c2528361c8853b0a82174449042ab8c9e0aac1ad4a0b8a7615042e84a078cea25ba277c36509dd280e15382fc93ff0e2c1b583a48e4b0dec39249fd8d9a379c22b49c38682270a4fcc5750a8d1c9618a83988c47119423182ac88b30dfc311872508b11e1e2ac8e2686a3348c0a9878706a127de2ae89ea93e70a9c1ad49ef845e37e412980430c1527ae01e81f893d30ddc1cc49e7807604da4f2c52b0c25027e025809e93bf095c12989d980861e6a4eac8bd089622b24e2c60d026627144dd49cb86f638124e3c59f1c6527162ed82ce938709dc139806b1ced26fe2858385036d26ee1b8860d09f2199a4dbc03f085526ce48f803d0591131e2c584c717fd26be30885370b2526861b48dc8898f12dc30089a0893f131c24f449180ca12424cdc5590b7524ce1e98d62924307940f18272923f0b2446e81f69237194475541598a6a16ea0abc15902ae008a48cc8ff00de09c2488c61f110123fe13b827111fb15f475b48e1801203622f8c5f11c1a184235bc6fd0935063635c86b70319208646e882105912376164856105991a26038816089570a8434444218a0a12ac210436786ce2ffa46dc73d0d76106a406c06902b5201627b84268fef188423084a9028a127a3f6c38b1bfd1e1e3c382fc8fcb138426984888fbb018403282708a7f14e429f85d08f9708a411682171a751f1610a8b8e8843118421047c3978a08945c54795900a1aac0df41ab870a06aa3c8cb9504322f123c7c2a105f11e3601c80828f17271411589d28f0f1604035820881ab002c06a47158a0a0e1422c81450e291e0e1c184568eab018c0b041ab845e09c470880bf0b8a1d540d5477f84ee09c42be876380ca3ada3aacde91a110c361bb830d073107360a18623039919661b086588e8f0e3413b474582660b3a394c50718011a5634a873e8e2b37a40db415183ce1bc20a6c15102991c460d4872903491c360d782a30e1907be0f78e7a8e0b184416646c1869e0d041aa86c08e0314cc298834f068208d416682cb008e1bd609480228de30a8c01146e384e61aac13b441989aa139c20c842c8d8337ec360835a8d5701ac75b469786de1a5a351c1c3038a01a406c469f808a0f3a34cc06504091a5e12982b7856e0d6a34ac68107311a261c7835a8ccb137c21344ef8b5213ba0e4c4f518e504260e4810881d303a4727465b8a163012064c3ef019100be0178698877f00d41df42d382360b4a271c50b09c511661bf845883b700d40ed463180c62372305c55703f1016602180588bbf0e2c78845cf8872177c2b582610b3a173a2fccd710c5e18dc31a8d6e83f715740fd40498abe0122293c04b0fc9148e1b6865a8a37143425f851a8a2738ec211825089c70e1433644598a06))) (q (ReplayFast.packedGroup 6 0x29940c58415149e25ac53c82df152514a601e801909b60d347468a65151a176c4f6427b81ea0ec408480190ca20d5c327834d03c22ccc57c85db0aba280434f8547082a2b2c2bd8b3704e6097c49e40f5803203d413d8529166e136c1a6882506962a22294c01909b60d342948b01104a2a2a2b5c06707be0224746819f05f914a629480671c4114a620983b102120064328864f03c214a42bd85470ac2086456a856b0c762b1a2b5cad500ce134c2708ed51476123c3fc452984322b4a13dc0f50762194432781e113a6276c2bd85470ac227740f7c62f153e278207ac27b1392104c4e985dd0b8a04241ab834d03de251407a82730f1601b474a896514ce278213dc5dd0212006401e827b0a5215aa07ac5c506ae0d3413b80f5128a09843c6456b8bba17141ab834d0ad61ba413b80f504322afa2b5c5a706ae0d1412b89fb082e090c48e45298826265213dc5dd15f2104c08480191329098e12d8b1683bf15942b885730aee2c5c58f8ac30b3a17bc0ef852881db018c076425b807a171400c835709b60d343f784bd010e2b0c510827b00c6098c49f87df038e030446941ef84b6097c07a89c081e73bac1d38a98813b2bf42ae8aa9151d013e32880f31ce603cc027809d0826105408485b916661e843f2409d821200642dc809d0ad62cca04ec1090b7203cc00c8357068a1f943d0809d04ae07bc01e8e0703ed07be0f786a88fcb19441ab834d0ba2172c2be82708f4311f43d08043043208b44e080610fe11e8610c89f48f1b289c10c8a168e2f00f4374c1031cf503ce079804f021200642dc8b43082615ae2f5899483df179c4ca40f38212013c0f78433003215ac2dc80f31665173e081878c8b7319443268a1083df10cc328864f03c2155c0f785470bca1e820f7c5570866194432685770b7215ac1ab834d04e607ba2b5c4130bba26920f7cacf0bca097c4a4415384be24fa027c1090ca219343f28af90aae013c2dc8afc809f1f9457c8651009e1774410404f83de2c0421981ef160215ac2e787e515f2042400c899110f6105c38b89fb0dd2024c6bf83d5157e013c02a805d0aee1aac4e48a5d020628940a980d683df173c2d387e515f2155c32883570c9e0d140f085710a8e00440fb82570fca2be42ab81e10c9e19442b88547002207e40fb847d157e04241ab82171392040c0f7487b8fca2be42ab81e110f615942b8857716022afc2ce8eae90f7194432787a10a8d173e3f28af90032287421a887b0b9e1b9243dc05b0c9e0f542b2856d0c4a2c122e7c6511dae173c410ce7316011f96115822d04322b744e48abf00ca3a543f247e780b610d479b47e595522c12354c22d13ad0b76327858114fd07462b081d085b3011c35441d18c9e19343fe87e50c2100662cc80188213139426984290bb6109a00cc10900320b7454a89d282130b7400c8e648037074408487bc8033006c03082dd00c6019400c865106ae193c1a6835303c209c44108a6b05b228845618a61161e09742ab8e0f0a8e0c0c58f857105be24c458b42d980360b744108a6b0032194432781e105b2155c3f3854690430b7400d88090fcf0d341ab806100ca09c403185cb104228845618b17086e1f9a410c34d06ae09c42e583ed0dde2954507843914d91f9e2f2825d12911bbe1a6835704e2172c3778a1715a610d43c7c5e504c22522377c4db0b960d340e386ef145e179412f843312911bbe2e5834d06a6097421c8b370ae610d418186ee8873097421c85e512911a1652a821514b1006e01e82dd0112006c1d785310a7207e41a2835314f629ac3f385d9161e0b661f18af8803700f4044834506a6006c55c8ac1013d006e01e8087158a006c04482dd068a0d4c0f08a7b1daa067c16c8c99104207ca16cc03d01120b742728357010e2b1453d819f1d1a0d141a6809b019a0e7c53786850f1e21ec1f18ac315c22a0c16c8a6090f70d141a6839f15022afc56e8a5d05b30e5c16c887a958b00f41a984e103c2008c4e78ab985ba166455c840307d62c3a55ccb0b07da2c9253dca7b07ee0f8c5854a7b95e20fac57a4a6f86ae0d140f981f90aba095a4e7ce8d1daa048216ec2dd1572273c55e803d00ce02245628a7b033e0f7c5374ac585ba2ae44e78abd007a019c044834506a607842b1809f0d3e2b042018219158d2b0674987e6957b27e41ab834d03c22be42b188090d3e15ec5658b3704e6097c2f2886895730b744fc840715f22ace4fc81e10ac61a7c556c21715952aa631b862f15ba259458149cf83c20b744e4856309b60ec4269865109ca0d642fb89e113f2274c3a18403139e11fc533c62f13b90b761fc82dc925f08644e047e79daa067c16642dd93f20fec4e980670fce27e41fd89d300ce00f404483b10ca21394327835909b60d34269835303c21a7c2fb8547167a15ec1fb8b251d1a067c53382fd15ce0b7449749f983c2155c4fc4aa59d2e0c0a34fc6510c9e0ec434f4a9f8c9e15fc3124a9b8c5e00b254ccb1b0c5e2c7a4b2c64f0c9a0b044b24a9587de2c3a4fcc6510c9e0ec44fc4a8f8ca213941ac84db09a62c1457883b10bed2a2e1a58a80950b19341cf867694f7100c1fc8af494df2c1431b8adc94d70fb41fc8af090032004571492f95960d5c1a68273166e097c4974931886e24c2497cae7068a0d341cf8a89072e24ba534c52b0c49) (q (ReplayFast.packedGroup 6 0x382c65a40558456166a019ccd5045632ca010c007019201940f18103007206540cf816d0d5a029c13280f30002074430c852f0a561d8c10486250d95001e0108039000e3a340c98054800f00840ee80c908ce059c081803901c207bc02d819f02da3a5c0478153075a001c0a4805d018a06d465a8033185903160ee8c0d17d600ce1588033022607f2003c0c5000e05261108c7e818b088461f400780ba0eb40ee803302261a1c34180070d4a1acc3578149024e0f4c15880c51819054e1108d6480b707bc01080c902ce040c0d28eeb1d2e054c0e3805b1b4208041fb84231b05016e1f58c19189a32346e1805b086a044c24c856d02923a441ec420180ca040c3568dab1b4232146d885eb092e23ea0f7c225004105b603281e3004611944e78993068e0d3c1538277040900860818001004205b40efce3b0162149a0b6c19300723a340328073002203240f1848d0f360aec2b082c30c1a247c12080a7048a32642c186f1029e08146f6870a8043032403281e3007207442b18561091a067c032803903c6074429582090ac60324010816c83a307dc0fc82a3193105b603281e3020605b41178c9904ee1194521416d80ca00e40fb86190a561c043a38762804300e403280c900e600442be8763041209041c6852f0042133c4c980a702d9008601c801100ca01cc2be82410a5a14bc3b18209071a03240f18021193205b630c86250401032603281e3020600e40cd818f033238a409986ad014e07cc06481d11d2e05b20e8c265098a328a064c0650206063c3568199033603220e3c1c703a2100c64281b51829074664181b51825071e1f583ed1331054e041810988060fac66440f589e21462064c0f304ca015674b80c9044a0152079c225044232d2064c22504420fac6b24083844a335202ac2211ad5013e2c5858f1345006627a842e8023004404f852700960d141a9804f0106006474984811c760b340cf808901160184058810a803300640088809019203cc2c0805481e70064064880300322004064c083009e00442b184d309c20e9c0ef40838022158c35f804e80ab08641158aba8033013c02a80111012027c0258019069a0d4c3a1808301922c3c57085710ae615dc58b8b1f05f62b0c2f282db12e10326064813314c6022403080650dde1a12064c34506a60b34749859915ce2c9410a8acb0b0218e459e408380221d0c71d804f00aa158c0258357069a13841d382d91db2067c044806100ca09c43f2859915962c3c5138439166d015600883b71579013e008804f00aa020c559801110122c3c2bb821a813b0bc46864083845a0156008809f00aa0b0402789cd13ba27e40f789d280ab013c008856303c201544e689f901050156027801100aa2acc1148ae080ab161c3c5404f8022202402a85770f1600442b182d9013a19441d7864f00aa39bc404857701e6013c5998b37148a2a242ed817901922802079c22d013b194400883af0c9e158c02a8e6f101215dc02789d713a6276c2ed85ed086626c407d810f100d015600c80111012027407980550ae22ab202ac0ff00aa004440485650032085c569843307aa1b9434d86e10d2103ce1ab834d1382274c2b8827313b610cc0a9409d845a24ba041c1d113a5013e04e804f0106274c497804f013a020c4e980110a4e169c1ab834504ae20242c089e10f1627645334083809e004429385a706ae0d1412b880904f603cc2be808301ea2c3a041c0f30022149c2d38357068a095c04188090afa013c08484350f190426008880901e615e42be85270b4e0d5c1a28257009e012c00c808304c60d3426d834b038e1f3408441c7869a136c1a981c706060d62079c0110a4e169c1ab834504ae013c079825b01060eac45740838022027c02583af06a613840f0808284b7004429385a706ae0d1412b827b04b62c5a13dc0110a4e28e4131c0b11c75096e2d380110a4e0d5c1a2825b04ad020e0308103012639dc0418e3f029a1bd4090425b8022149c71d80b11472096a027c0110a4e169c1ab834504ae027440485650096006426d834d06a627e42b885730aee17ac139827b056602c40558087057a013c03181c706060d6413183ab886a10cc5174359932e25b438a88ee84f727344ed89c10b3a10cc12f8eb11afd086e10b8ac283bf0b64245410994fa2a4c31b8a8881e7179c2ee8b36813b004427285a71c76149c269842d0162006407f85eb0ffd013e35182648023004474b809d002227e41168aac8023013c0088b0f045a0272008c09d009e2bc401580190aae0d64589854b08260ef436c870f002208e40798e55162d03ce2ee85b08023013c57883591626104c04e802b0032152c1de86d50aae0eac328864f03c223c43ce80110a8e15dc0ef8ac31636086c1608ae0813b0424027801906ae0d140f0809d0aae27e457889cd11b203cc1ac8b1304ae104c2948b1713221c5c13d45298ca2193c2b8879f0a8d0d6608485b881e7013c04e89f9021217ac2dc8b12813b013c04e89cd009e2c3c07980f484f710dc51040f3809e2c3c079822b15c103ce02780f281eb0864561409d83c203d413d809d13ae15740e8c69f125d027602781e1013a14a408481d106b218ec2dc8b4686b30ec432884e506b2136c26981e116522cac2ae862f0bee2cb2294c03d0212006426d834d06a60f7c2b585291d1a) (ReplayFast.packedGroup 6 0x96c21683b1020634a401082dd8ef209f43bb425b89a6138478d41d3878200fc06a835709b60d34044819f1452074c74b83d904b609c477782dc87b3100c56341d389a6136c28c834516662a2411f81d30e06083c0c58aca85bb17b41ec890512920b7411f843714550f6627284db09a6138412e8dd684b70d5c1a6882504e60f642f6825a87b3136c1a6810307b1096e27284d3085a096c48e890504be2d0c20b8a08878300fc00884e509b6134c2708aa707822a841df840315460f5654f8e93156a18bc55843bf8022136c1a683be8783004426d834d07da0efe2568a6514e904262cc83bf021208941dfc011154e08b44de425b8022096c1df8aaa84b708fc11e8a0481ab00441ab834504a2108c12d40858b3200441ea8aa7010a0354084c22313a503561ab83450022094455383f5013b083c56540858b320f5457c8011154e0f0427284db069a134c326809d07c60fec1fb8b0f13a62c94033819f0212167c1ff808500e2070c06a8103140210a411e841510a1021627284d30c9a14ec2e0808508510ffe59b8a27086e1e3a084c357069a042413b8d29085e0ffa084c357069a209413985830e2502762cc801107aa2a9c1e084db069a083c1118acb13a610240cf8a89011609941a58a6502120272204c011154e088c4e9820f159601645228af909a61384592848908d6244c1498b250ca2134c32684e10b76266c69a8b3908d2267a1ffc01106ae13941a284d30c9a10e21eac3c107aa10241ff4439885239aa217c42f0fca0216062803906a6138408180930d7a0212217c0610fc910261fc801106ae13941a284db069a134c326822504322a5c7758ab50c6a2a8c2048a75085209441328a650b820bc43ca44098072004426d834d14ea0d2c3f48a6487ff08b4008822513790ff60088219044a2a5a1fac0c500720d4c27081e300b201943e784ad024232621ecc08514521b4a1eac011044a2a721e0c59900220f0454e822515f10f0626984e5084e16641e083d50bd2104c1fc899487ab00441ab834504a62a9c11f84130bd624721e0c0111556089459943bf848627c21acc3590b9a171c4a74359928e17244d342dd80222abc11f8b4280bf004455b83f516420ff459f83c114960ffc583854f08122cbc1f283bf0daa397c16e8ad900be3a8c1ea8b5485bb0f641fa8b2107fa2cfc2048b2f0782292c0088ab707fe2c1c2a783e5077e1b5472f82dd13c611ac27084d309123a947758a7106b2267216ec011156e084475d8ad905ba2d52204c011156e102411189e288130ff459f83d907fe0f040088ab709a613840cf820f15b215dc2ec848f09850ffe1fe8b3f00222adc7598577041e2b621eac64f07a90ff60088225156d0fd60088ab707fa2cfc10983f487fb0f045258a9f16aa004455b8345069a134c1a984e10aea17645a982d1056a3acc583848f08de3b6c30f8aa512a90fd674b8ad887b32bb40088221156d0f562b9862481db00ec07643c180222adc1e0822115d90f060088ab70446083c4f1805915b10ed61a783410591074e0e9885887630314054844c826f04dc62b8b7102d6309a09bcc2316b605a45b34107820e04da1d7c0c50aba35ea039c0c500e600a21d6c00d0d690bae0d482eb03450af615e8b79042e32b215ec22d04322dba0e9c83303a62132131c499198d03ce30e86c4818b1db413187710a72150c31280f307621d843b3861d07a60af458e8b1f01890eae0698d228743180427686f686b312645aa430b87222d3217bc3fb07c62dd2176c3891c2109b613682db844208941078d3a84b70d5c12d42c387da101c5cf42bd8a7e0ec46ee84331b750aee05884288563088c10782251721082e1b5820a84030da4100427b9a66086467c410981a60422131c76708861d82077c263006103a607480ee84c717a4543425b8022094a105c16d041617f2077c0ef01f9095e0088357068a094a120c4f7091d086e5b583e316d107f61bd81fc84030c8c1d041fd86be27f439241ef863226aa0f6cde70cd1077602d8c5a83a30a7c50d41c7844a083c6a640f381e61d820b6c3891cc503ce0e8816d01e6071a0e8c3f702d9071e1d883af07d6100c6c1416d8a7214c41d8816d038e165c6d041c7876205b41d783f91b0105b629c85310b2e0ebc1f683e31b19054e1fa83f308120ffc6c1414d87ca0fc45d14037806e07b20a4c3fd175d04261c881c481e714e4298859681930e440e140c58a2e14541da409586d20e92047c46f0781020e1768ee880bb14ac29a85bc80b3019476e4021838e042466a83ed198d001e0818193033e001c74b80650d5a099476e8eeb0072008402c800100b626741128c2d08da11ac66f85d7197d016e02d8c59092e334202cceeb00ca3b74008874300e601641d3820b0066267c4ce805b19921784666405b892a124c6314033806630a42348c2e806711b42358cc08043020c6638ca31856336c62d8743074e126465e845b19b1001e03281030192001c010803303261ab4132805b0106328c0ef83a70919016e00380331dd6064c74b806502061ab4132805b199218d4668405b80ca016c03286ad04ca318c7288bf880b71ab413284930c6a0c2c5fa40338042032403281030072069401981e3029a348c04a8205072223fa019c0210192069417b800704ca00ca02ac48918ce122a019c03300aa))))) (q (q (q (ReplayFast.packedGroup 6 0xe34174407586c62852013c011056d007e1ab83fe802f1d4c0138016803b0c2406e4017803a005c3a981d500ea007c16e8756803f007c3ab41d583c6079419e81d50ead007e506801e803b1d4c0ec801d0eb9009e1b9802703cd007e236801f0ef9079e0f281e7069a10820ecc36b081e0a3200bc753053e076400b836b0eae0a3603a8741051a1dca210c64d14250e6625f8e8a85bb078c50582ec853f1d4c2a0853b03c607642e882ec83b31d7400b801e81bb0a7c22c40758a8214cc0f281e104a201d42874017802e103c3ae839905ba076200ec28b0ee5005e2a0853b03c6174400b8275017e1dcc3b28deb0ea1005e00b801d01be150429d85d101b90d3629d8533069a164c13dc1e304f60ff610782251ab10d3622584d3067a103c1cc853b0a6615142c9834d05ba0e3c1fe8627066211c4210434d83c614ec29985930896134c19e840f0a820d34207853b0a66164c2a281e10c4e0cc42578217041e08646988b850326067c6388d2105be125c3cb44af83c2078c72e853b002e11c4678822d16fe067c1328cef07e2388c676447183c6079c0f082250562355c0cc8193033e0b4463c81c70cba125c2878539047e1e12225c4d3081e150429d853303c6164c195834d871a174c1fe8421044a0d346a943fd8a8214ec2e981e1041e086469683fd04be0a6c3c944218a8214ec2e981e303c233cc67883fd0bc60a143c9440f8a7614cc0f181e1081e164c210839b04d91086326817d82fa003a207c36d074a30241c385450a76189c2a085d3069a2ff43ad439987321d021fec7990b921e221ccc77308961d921a6c7570b921dca06ec7730eae1d4406e8764813b143c794809c859310d41a64027804e143a0eaca0b04e5056e28681c2803f0e543ba8361003e1d2c18f815b06f61dac22b873d0e7e1aec340841b07321d440ea874117920766142875682b71dd400f874b072a07640ad876e803f1dd4164875b061e1dac31083750ed2079c0f0801f0ede13ac25784210e461d642ff813305a20dbc147875286eb13b430084a90e45007e164853b0a8a18ac25f82e1003e1d42170c4bf09e239fa00fc75b0ed6188400b801f036605140b28c9109621d7a164c76b0a66151416483250c261d64272853b0a66151431285970ebe18742c78dd2859314cc0f1854503c20b243098759062a139469e820f1a090b263ba85330a8a078416487690c2213b423082e70c0212a41678731024611c2164c53b03c615140f381e102660b2419e862505f50b760f181e5072214fa0adc4b9081d003e2a2800f070e14ec313837505c20e241c58017003e0ff4194815b05ba078c0f0861f09c21d3c09f8c75041e31f2270c1e304fa07fc3a6813f18f90ff60078545070e14ec313837503c6078430f83111a7e083c6834375801e0e1c3ad42e1801e0e2c3a8800f05c20e243ab434b8b9a030c67d42e18eb2142c007838706ea0b8413e8780816b11cc20e400f8a4a003c04ec1e303c20ff404e8aa6801f003c0f2801703ce13841b6835b016a150c2a3839e816b13840f281e706da0d6c26a80310b4e199c29d85d909c2003c00e801703ca079c1b6835b005202ec05a875303c607846e281e1006215741b6839f09aa169c33380170052139c26e81ad0a76040c27d8e930696388c2a58193004200040f5877a89c314c427087728abb08fc539454b801e005c0444547865202222a1c1e103c6371229fc0d304e114c629d85330b2e00c46fd84d3073a14c43a981eb04f7078c0f0827a8a73078c0f08d2b041e3542298c3690eb114a613685258a7614cc2cb44e58c061dd205ac00f002e007405a802882fb07940f3836b0a1e009c1ad416382c605f40c3818916b5058e0b18b9b02f62d820b1c16302f230f20eac1d50eb90cde279833689c31dd42d5875289a714ec29981e303c21654136418d8a0a05040c644c5898a0fbc1fd8c40898b2d7c1f18b5c88db1d740e7874088d716bc3eb87d90b521f6a234c18b05d9116e0a68b9e875f0e2c68042cd85420c9416641bf8722034c0df41b7845e38941388df9075e09420c6c1cb06f206340db44218c060c54391424d82821082123c247049a0d6a062c09300820312226c06d07b903ae5fc80eb16f910e60a7815507610f3e0228609079e157c333442f8b42025e04b83b2818b03143974151818a0542204c0c50de1055e062815687ff03143604339818a0ce21fac0c51c510f660628c9887ab031429243c1818a39d21dfc0c51cdd0d4e062854680470314011434d87da1ccc3f343459992333c31e8cb085af011c16b425b807e0f220e9c6e705fa081202fc4bd0001001e02f834d000e0d1454241098aa216ea06ac0651da9021647185ab11c9001e2cc805f0c9e136c1a684d30c9a13840428109007e001c2ad8c6d01aa074c03280590112067c28c848b0c2637fc31641d38022139426d84d309c20274553840307da2a8c1ea8aa081ab16640428109007e136c1a684ad077e29941128a88800f03140428109007e166427284d301aa074c1a987cf00b202240cf8007085a096a1a9c599010a042404e83c083a7166404281090782019404ec225013903562cc8085021203541e0806700ca083c1a940d58b32021408481d301a90d4e56583ed1585035601f80d509ca136c1a684d306a613842568edd0112021c090819f1452) (ReplayFast.packedGroup 6 0x1a5465244af85420b42256c3730b6a154c33344ab9c463b8446e449d889a127216bc22f071a0b5a22dc40102a6116a24ec57b1d2e09d2238c3190c2911b6188882a88d3205440f843f102d082e105852083ab142c0ea428185021f4222cc36f0955112e29a86e288770a6c45c40d381a624640df402f8c5200ba21cc0cd01a2005a18bc3170c2910c6085810d007202ea217c5ad1695107e1b28834881f171c46a4181806a3b320b1c163030102f61c780bc877f01842e7408f8a9a023a12bc5fd045e0e24490836b077d08ce12b8696846308c411983b287eb201c2e487e087e717244c24027804e268205bc031016e24821ecc5f91b810f5671d851304a508b611682171ab1088e11682231a650f0e27b83c309110f061e0825084070e1c10143d18cbe16cc4bd40b78b4e02da1dfc02704a10ef62668e9c87630cbc1cf42e3807e00ec2444183845e0dac1718e1a830306045ac8b7103062dda1b1c52b0ad10d86412846886a706bc71a435192ea0952154c38906d614840b682a91c12381c48d83be85530e2411788ff0a42005415443098612338a189c4cf0cc90b7630782dc86130f9c66942f58146122a174c5a301320eca08ac2f5022a0ba217ac115063e0c5441342e990560c6c4a842e79316256c300895885bb0f0c38342d7854e108216ac7bf0f6e10fc3dc407d80fa33e2162c50b14310ade25a86050c950aa670482ac851b187c4bc427b8a5e3c02122c58b0632192a11cc7bb1156111c44c42299bce272c45542038c9e390a0f3c9cb11e90796090801683c7187c4b941e18b121922019c03312ed076e150835081270e3c05e80931e2100ae0f98b49005507561b08bcd1bc227a2019c6290065071e06780cb002d07160518017078a12220dbc60d1bed063e725849c82ff01142eb404b85aa18a4025417d8c3a1adc22b4175861e1b3a0abc1b50875051e0e38146829709140134115861e0c4c1848828820f13d433340bd8a1a02f40e140ff842e088c67b40fb8ab21684011400f801e080a076c00f0519031600780c481d7003c21c40d5801e0ec205ec00f02ad028e00783f4813b003c1ec4057801e0f52011c00f06a5005e011800f83c60784294800f0146005c1498798801f14ec007836b013a015c1cd817c81470a3c00b407d84462e5203bc2171715015e292827a80a311dc261404b8c42000a023c4bf01e900ce30f8002805f1874001402d85ce1cac6f38ca68057149c023848c800b187422b84b31445000e0018ce10096330c1fc8363000633840028225195100160158005195e01940018ce1009600f411582e9196e336c1d384ad00b2016c2468033133900ae1548005800608646704003800632bc20f802b005a2df40258cc30aae00f438c8cd1000a336c0288c31005e067c1d380890b2e33a4030857103b62fe43538ce680a3000c65786c305ad00160168b7d0e3233440ea82af11b208e401e802b000632bc0258cc3005e1b0c1d38c3119d200d40ed86d50db21b6c72f869d0d5e15bc77f805b17f21f3408180e117a21054051800509663b42017ccb700060854657402b805632a42ab802f04963342017c04b056d00b600182dc8057103c001c00316fa00b40158228805b03fc5be402b80062df47528c6300a2012c66183fb005a00ac61880350aee01f434986d703b602f2016c00316fa00ac618817f02d632dc7528c628007012c661802b186200d454881e5195200b40018bf917a2012c6618415047a1694085869d04421b6465b802f1dfa0fdc66d4003805a2f4454881e51952019423e8ce7047a012c66180fb0bca000c02b402d807200b408187ce805b2fe401c806500ee00b402bce3719a100b663180570096330c54881e51952153c2bb876305aa01940158c3107a20f8c06a8cdb086200b206ac05b029500b654881e5005a32a205ec5d919d101de54881e519523a94016c221196d00ae2bb81e300962a4454981b700562df406a80650ec600ec38c8cdb1c560e3402d8115031e03b431882f500460f540e2823509ae13341ad8107058a02f2015c04b19862a4403b802b07f60fcc6318051044632a436181e70ffa32dc0358ce902ea03ac2a6807d0d261b5c1de8413082a00b42ed8bd087e73a9411441b7836e0fcc02c8b7c87e706dc3618223195106de0db8b7d045308a465b41b794c6019471585770ec60e3436582fd0076078c03285770ec60a9c0118e2b1522079465480d519b6012c66187cf019a06dc1f983e512be07ac48a441f841e32a2207c20f195d0ffe01f834d833e0832154ce97195d012e2cc8ce107fe32a40258363069a2fe403082a905d308ac17442a98b3233841b18cdb07fe32a415483a7081d0aa61548ce0881f18ec674436386c62df21a6c34d19520ffe2cc822519c10fce74b8cd0869b02fc1b18b7d07e60d343f743f38b32338410c8cae86c716641168ce085530aa466d434d83be042a174c431196d0b7610b8cae85af085465b42b787c6330a154c641196d0a7e193862882c300340048160851b06bc1ec8920836f0e3419f82a705520f640db4203871a08bc13882030c9a0dcc14683d9035e27ca146c3730c9a0e3411789211c8606da123c50314ad0046008824683cf004416b408f806a023a0a6c3f3029906ee28581ba803f0d2400f41e580221f520ecc41f085d07562ab89ea81bb)) (q (ReplayFast.packedGroup 6 0x24413986e300d6062c483857700e600a4375804500a6099417c409181220eec1938329035a1c7441280e904ca1664029809f1b3903a62cc804f150d02461dd83270b3203a4048871d07ad024607483bb0b3203bc1938355071209cc2ea80910006187c4b840e9835a03c4132405380a6067c07440918776166419381af03620242078c3bb0b320c9c0d781b101e20246035818b002e00a403986eb008a024407e40f18776166419383290b72067c07885c106c201b42938e228b8303c404f80e88b73137426a851887770e241a1839e8753371430583bb075114ce2f585e50bda37320f2c19303c9110e66a8da10a663632104c07f0411012e221804a8067110c01942c988860b22027c443009d16d622189628b67110c4d445b18886259a2d7c443130d16b622189288b57110c45b45a9888626322d2c4431085168e22188ea8b3f110c4bf459d888620722c4c443121914fe221889a89ef110c3de4451888622b2220c443129910ee2218938862b04cc306848a861f113c22288a085d7223c0e5884485ab0b541758893088e2282175c4510882225215dc00b00120b5c06f42b78d721b741234125867a0492153c44311010a3e22188be8517110c433426399662dc462b81a702ee11a2114c00f038b110c4464155854e011c27b84d702aa0712007c28f001d079e02d8263000503ce459830f1105034e27982ba801f003c06981e701e622ec079828b04521caa145c443116e30941cc88b081e70c541af837b0c3a140c22b80f30e6e1ce4396868b0516110c45a8399117d0a2e30186570bd219120f3c44310ea003c4398879005a0e6443840d381a6078622188bc83a3110c43a40d390ee003c45c850301e60e64459400f8a7e003c43b886f088a21b2007c0d308760c540f3837b0c3a07f422b87390d1607842218315009612fc42281d111060a9c1428869001e10e4068808101da0baa0f3c28b11320a2c45c858903ce0adc2e388aa856f0c542d28d0883cf162418a88f903ce2fcc15b428b862a0dec30e850303fa115c07987390d1622cc0f0c1e104c9034e06985a3051622e42ce88b90b120c541bd859f1c0a169639c868b056e22c2145c31506f61874281845701e61ce434588b303c20a2c4a045a388860b84025459f8516251a2cec28b128514fe42584430096167429f8bc90b3e168a2cec443009613d425f8e7f0b39168e495828b1205167e28180f3124a0a2c480459d86f6167446688cf0c3a115c18a87390d160784463459d90ae0c5430e81fd1942099439c885b0d16078229fc59d119a140c29f459d8a16215407988568a7f233407988ca810b021446143d9830a0f642fc8d770c72374a0c2c5ff030a17e46e1863f1af10b9629f82e5080e0fec6c6459b888627522cbc4431221164e221898286eb0dd42c945958b4e02c470d45939276171c49b45878d761cf422b4583865e0232061c7b901861eb227fc61d09fd152e031815c8a8b0cfc42f4513909a07ac43545018b6e144227bc1a5034e01fc051440f8a8a103c46b42eb845e0e340078421019a034405182ea81e712a4079442d89ee10b21d5c5010a2500ae523802a826b183c09a42d7815a152a0edc3ab03b50ab60d782d6823f047c15643d18c9a0f422c0c6190f92043a2bdc34117d1103e2a2840e8af31cac61945478a8e06a22b9c33d13850a9e0a782a68893326c45544438892227422188ae8ae3163c41c456f8f5e07f43d9456d88ca3b621fac3f50b9a171c3f1456b863230d214bc285052d15a604d854901a2035467280168acb0a3c14d885a8ac70a3c3d54181811e387c0c0427184e2262204dc235019a1034054809a88b7043408780d101a910063ee808883e31dfc08641539bbe17420a6c2930fa500be0178238826b04d40f88a368293100422d8153029a05222aece311dc115661f78da08aa70efc4db454f9baa36cc24c8c968447088c3e1454d807a28f2116c22d0f2109c62e38980803f3a5c13a82711c12381c2bd801e8a9708bc1b78a5a8a930434085807f01a904be040812e8a8f03140d345458b9a172447b4543821e14de08580610111114e0858c0b021d1126224845311290a5e424829710d10fce29b89e4855b17ec15643758b9a0fca187c30f06e90a3630e828c86eb18841ba454180723a1a1c0c49919a50c1e30186470e3e1c84376872d060d0cd61c08334838b13dc0e241e5810206640f243a7829e280a10fc3a7170e34bc10f8cf48a7f0b9452945278a5607d21d3c3a70426089c5c943a79aaa08445e042f9950e26e41138a7285cb0fdc20184051745039e0348e4101cd08ee00585488097149c025823b05c9074e0e982f884ab05540a7809c847716dc05882551bee08ec1d3810e8a7714ac70386e28a73000c6d88d9b0a670f8c132406f80de069a172c52705ca012a298cc1d09c509361c2861d049914a60668d24854f0a9c0958c3a885b03542164527917a0a4c42c45258c321f24082451389622f9a287c58b0009078625881e0885b10ac21683c5081a005a0edc325071e076a27dc7f71c96127a276c61d17ee1e0a025c04b1149034e11780d2809713b445e40339102012c01944ed887e22b2069c3ab0722034a097c07f002d04a6094812f002d13ae1b2880e89cb0274335810e83af075c3d344e18c52000c269c61d1035127624e83da8973) (q (ReplayFast.packedGroup 6 0x35408c812d071213c403b8d01000a327c26d8353073a03a46f98787090d03a631483bd090a16641ec40958712025407480d10fba0412074c095071200140748ed3021d05ce059813184ca02840b940e9825604c421c88fe812b0e240028041100a02ec06688fe80ef02341c480e90a3e067c086809512de160400280770d5615dc11140778712025403b417398a6089462e40fd807e1002074c005071203f2059c4ff0755020e27f8002805314bc53440058712020c07485fd005202cc680800512a616040d581730c0623020d5c3f31d5105ce0f780d682ab180c30289ac81d305541938305010600a45e4895301d10556041802907123404460402981060e246808005035600a41798f1505da0a4c42e402982e6020c04d81ab01660e246808bc9000a186c2fe826f0cd21ce4345829311a2162c18c856b0c921814252892702aa00a4411417382e606ac1938469060a0e240418d011792001430d858b108e138c39c868b0c9212ec44f41ab800a06c41b5822f0bfa0eec17980ed035506c605983190106001430d8bc9016606c4271866905f506c630187390d1630d20d5c38904e6080c77340b392a621dc05981738bfa0f5a059c95310ee162c002861b01062f2441a84e30e721a2c18283270c92203c25d886c8107020c07a83a8810702cc06b4005800a012c041828e800b0e246808083000a2302014c405125900160148083071234045e48327060a162c0b98847070a001445d4173871234044178445106101f627a804a80ef08b4478807d041e01da07ac653140d03760d8801b0861020e0148327060a254c0df8bc901d2020c06e817301ea107c263883e82e71cdc39c872d0d1605cc06b81ab0c0613bc6128e570b2a228a0d5c8710b1612dc300864a82e701d41b3887081eb0e14702886f11520d9426340dd97922064275880b17fe1cac64e88168107254c0148305064e06fc5e480e9077e180c04184d31016162c2984083837e254c0148305064e2f2417e80e9073a0e3430182451082162c14980d7045e0eec07684190c96129407a84db08920374041873d017e06ac35d8173037510665e488410e3e379c22442458966180c2c58293048a035c390822f0e5a395c2d389df13de18746e940e990ee211440f88b9028203a2202c3850a1d0bf60df8bc900520c9c182895305fa0efe41a880f070a21cc002858f10d90bf64a981bf12de160428f838d074a0d041dd8bc905f90db61d6808885fb0bf406b430b87e6176217ec6030ca607ac6558d3707e6170c711847f04ca176478341bf80520bf409e81bf064e16942ce81410b550bf60148327060a254c2ce81d101d216aa014c38d005237242fe833f06820bf41858be9027a02fc06b8293108a06ec35d873d194222e217dc293119109be149892284d308841128d5e805309a41dd838d1b920cfc17d82fd04de00a4086810b007203ac044402992a60e346e4833f05f609bc1b5852506da16fc0148e03077d00a66e4836d06d600a41ebc29301ad0efe1df8221045634aa1dfcd73044a340a1ddc38d187109a61348ef887570eac1f683e31b350eae6c483f91b610ea6025828e87330bac1f68bb885d70b9c20183eb175d0b9e20384050ab1089e1758189087e0636173883a831320f40e5888880b7016c0c6417799ae2dec0bb8c60830f06240c38b6d02e62ef20c3c16f030e31bc108822718ee1ac4646417182e2062620781cb06e905c61cc818902e2323a1cccd6d02e6320208bc049022e0a8c3d14107891611740834379899e1d221b0cc6d066d0d2e199832386de12ba18dc2d105420cc2183c4811dbd0be67498df68587124c24a8c94843b08741fc82c285e32d741fc8b6285cf072c44342bf856a21da123cbdb082a358210ec21d07f60f8c5d7421d97460fbc6c1417d92762614476898f069625a20a1c1c71ec503ce268821c816f003c173402d911e22e40a180b701e60e5401681e109ea12fc007831509ae011a0a1c0b7103d03ce459889d06f6140c07984a908c205f2079c3d3115d00b646081e1103e0c741ca800f01e60c940a1802d1165050e09984bf035222744578f5d096224ca079c395073203ca05bc143016e21120a1c1e102860e3c0ad82bf027a0dec25984570dfa091a0a1c88306f6050c30e84570e72227436e83ab115d0afe45783d311390af61bd84b883c70c6c07441db847e035a0acc15902d5075e33a809482b31114228404f82b2076c0258675143e023414f804f03ad076e0ac822902b2012c33d81db009e18a40ebc5970b3237520b5c53f02b30a2407841538c3a078a07ec0950b0503de022810e81e32f24431844510c103a6281861d09660c1a072c1030a8d035e42d884f088a214a05bc3790b0e106a037c76300de3ada059c29303c10246295815880a738bc0a9402990b610bc453401b80a606bc1a181ad0712006c21c80d1018e00a41cf804101aa11a4039880d06460bc40484073936a28d44dc816b1499006e1a18389073e00c42d3805306aa06bc1a18389003602dc490825301660efc039833900d201ac04882bf01ae3d6457282bd006206b44da85e703ad035e01885a709ce1354213401b836206b406b80530062169c03580610f8203dc00d852301ca00c42d3841908d5006e0d6801b042e29da048cdc507520024039405387760c9c1aa81ad0712) (ReplayFast.packedGroup 6 0x16a083c547021d0126024810e80b738f411d404980fa01246fb8373079e02b40b5804b003204341bc810700b610e4156812b025a0cb202dc10d00920dcc0b58df7015a01f40258379020e03143338249049e0f3c0538e7f0b4e00c400c80df00da016c099800f111e05cc21f812282e70a2449a4123851224da02dc5cb02460c1423482b908420e4c177818702ee0dd41ac805b081d05ae03e83730cce169c01886631bee012c28a810f014e0f3c23983d0809301f41b9804908fe31a41e7810e809301f41b9810f01620f3c024860d02d605cc0d18255065505ce199816b809619cc28f416585ca00720afc01d0b320b920aac44f003904e617b8138829311942474083803a020c71b84c4827b00741848cc482770f4c00e413996e60fbc65d41358c3a1eea098c321063a11b208fcd1b172e0fbc6ae407b80f6007204ac095003904265e4815903c1041610e801c81fb0ee400e40fb8946132425040ef851609fc06b40e989760072068c61d0471020e17883fb080e310a00ec53f003a227c041889d0ce60a6c442408381d220e4132853f003a227c06888850106344c40988db1131020e074808281a303a413280fb01de034207dc0e904ca21b40fe889881df03a4132831d197220e400e889f03720c9444b8813049a2262074c53f003a227c07483af01de2212074c16b11390076074888501f620e41c5801d10da03f444c810512a621f444e837f0a1d04161b48e1281fb03ec41c80e9110a007443687ed1025007607488850a7e03ec41c8607027a226407e88130d1e007443e40fd81d2221429f80fb1072181c09e81e3113103ee44c81b304ca03ec38a887c81f706cc132889901d22214329853f070a328446d861d0e6e1cf46f388130e5a1aec19389bf000604f407d8897097e069c0d283df026621b40d5860319b2125466740fb9132187400180290ca6119c1d0857917fe3874091886d06ba0b32074c0e901df0a643da40e98a7e03bc44c80e91026194c38d85030c3a0c7c15e40e98a7e03a443e868f1072142c13286530e36226430e831d057903a629f80e901df09945e48c3681d314fc329871b03aa20e45e4886101d2204c18686cd1bce1ca444a40e986ee14fc1708175112d03760e587a881a318a432a80028143058c36884688067297c01980a1020213da059c59b09ed0286025867506d62fb4145836b07460a9c046832913fe074416285a48137055443b4085853213da022c2a703fe0a2a013c33d04ed008e14c81c4803f0e54007401b845e00141c48007003e1bfc00d80270efd006e03b8007003e1bfc1c48005045e14ec2fe836b002e2f24086801b01a20d6c08f8023008a068c08d8164808b0d4c16c813b04a1008e066822f0a2a145c08784e901620ba422583b2803f0e24002822f0a7617f400b8d01065e1c3416b8257027210e405883390efe24642348eed00e608ca00bc0050712005c11785fd000e007c25f832f0e1a0b5c21c81f0803f005c1178389003e01140118007002e17f4117836b000a0e2419785990e1a095c04e80b10fba0f540a440458046005c2cc86ff000e011c04a84dd0416009e04081030305008e1c48017045e008c680836b0dfe001429d8629097e13c45e4800704ca1664001828d01de0d6c15486230bea033406882f480470014011401f8aba007a011cbc902be099427080a1004617ac2f685e518be31747878c60802f0e246808bc9000a009c11b809b02be005c13284e10142008c2f585ed18be042462e402384ca25c419d88f2802f01147ae80770712009c1a0839f002e01142cc8515000a026c314823506ae0d54011810b086200e41a682751c0e02cc39a841c8047166413582670c5208dc1a78bc90b0a021421c832f054a04d4011408582be18a461d84810165011600b80051792026c0af8027069e0434087849d0b3208742408045187610e2015cccd07de2dea010cb6507de316200bc09b004e2f240028017021a099c24e80210b320252010c15f04ca13840508b65042e315200bc37909e200145e4809b0712009c1a0839f046a08dc68082e302be0cbc01582a30872005c218801f00ca166416e85bb0042099472e40218c5200842c7814707d6351c6d88dab190a0b7c042409b8712009c1a0839f046a0d3c5e48005097e0de404d807f03c9026e24e85990106025617582e707322eb2041c62904ca020a013c09509e20e246808005004e1bfc25f8379091612241f9855f0c2638243714027812a0e245e4800502be009c15180e8804f026c06e8005071214ec07d802703e903ee0028bc902be026c23483890c5203ec087810b0aba10e401f859902e503ee0028bc902be026c1c4880511fe15740818439008a041204dc0050c5202541c48d011792026c37f82a502be0a8c07d80af01aa10e43ee810c81f713c408787dd01fa10b42148727012203ea04dc131012a13c403b83891a0212fc2b48379091606bc003809b0786184c19b82ab1c120e740728276826302541c48d010262116c3ee80fd01aa10b43c38726826300145e4815f012a0e24074cc3b067e0ec204dc7871db2090428a8206812b0254074809b07121f7401d80a3011103a604a810d021e034406a812d122e025408780e9021a03441c484810136028c2ae80c5000a2f24082c599043a04c413284e081d3025408680d1021e)))) (q (q (ReplayFast.packedGroup 6 0xadc0dd40c18182098412e8c7a81832fbc12f8bf0810b047c3244049823e008c0cf829f1eba16640c98327023203b445c8177037e054c6d840238046064c0cf8199009216640608085033e15c466a81ad11f60a6c47440c1818202140cf88891eba222c0d6813b198d03067ae80c1010a038c3148325003e15bc11c40e3810a064c0cf811b000608e4007832509fd03060708239010a0c140cf850503263d7408d861b0c52196c15e832501820d7c43740859eba038c011819f03320de404280b7807e01541e44085833e021405b82390b3206b40a640b781c6008c0c9819f0332020408a801f03ca0de47ae8055016e096c2e181e702ee05ac6c741e79b4a048c6c3405589e201520f2c0210b32062c3e48f5d03ba04640148f150796078c0f281eb12ae055443b41e5921e24242e3813b1b59078e6908d1502e2343a0eec98f0526242a0c5c58b005904560cf80231eba0c9404080e3010a06641bc811504b6166431484ff005a162c29c414d8886060c0d88d80822b13c452440e38046064c0cf819901c6020403f8114828f0d8422f4115993e135c74580ef01aa28c43fd832a81df147c64f84d709e6117c19b865d091631b2071c19f004603bc07181150f7e051c19b85b71d15051e2b1814c822b073c14e888e81c702140cf8df5022a20f407782391eba04ec0d68be301c6304a08ac0850f5103be04280ef0f5208e40cf80ef0f7200e40c98f5d035a04ec08a81b5190503be01c819f01de073c44480c10472045625e8f5d035a04ec60940ef810a067c01180ef09e60c1428c84fd0472187408a82951bee17fc67e864706f61c7c47381ed111d04560d6823881df067c7458022810b06640cf8193004601260248f63097a06640cf81930046012428681c3072223847b140498a1a070c1a38f630102071c1bc81208047008c193808500460c9419382288047067c01184f70096012401983290f9204542e185b5023e051c6e0849101dd051e0dc81ad0b65045601184f700920ca4019819f03320454246818b1eba051c1598bcb1db211942b4859703ba06b4228813b1b4d07762d6827d0881062e0cc819f091a01fc040820511fa1d8c1c4852b0a520f2c2b6812e828f1f240c5814683ab351c1078d14822b012401983290f92008c27b804b07e61d8c185819f028e38e403f8e230326058c08c85aa81df349c1078d4e80fb35041078d0e80930cac01184f701de012c03f80810326067c0cc836f009201f41518a3f1eba175c08a4049833e064c01184f70096012415187431eba045633c86290b2e36ec6e581711b3d012601184f7010201fc0778049022903be2b280ee831706b42d540ef8656008c27b80ef0212012c0408193033e22442d885890b46047c0c581d5017e10e415185a909f616ba0eac5b10212168c1be82750b261714284866f0e6e1cb41b386f90b5e167c151854883173bac248818b023216a2077c0ef0b1209f421d402383aa008a042c08503890756148803301ad00762c6801c80f301e400e41c9888e00720dfc445003906f621e801c837312d400e41b788aa00720d9c3fb003906c61fc801c835b12c400e41a5894e00720c8c3f10039061e1f7801c83070fb400e417787d600720bac3e9003905ce1f3801c82e30f9400e416b87c600720b2c4070039058e201801c823f163c00e4119823e046204cc5ed0131056e27c8314820f059c08341598206150209cc191060d04de2aa86be81e303c40ac412d9eba19f40b2412b818a279a091c3f70039047e1618c8d0932370a08dc1e703b904666428da1092e36c208bce3b078e1d1423c860f07960b8c368411585160a140e24107835a037673e80dd0f65018e031836c81db13fc6e140cf80c61d54789815c819706a40b18468818b003400a80888093027421c810a80430084024830f003902662f28d7480fb02741e0404980920086010804b03920be428040578132042a024c8a7003a10f445740218092057c010810c8057047c00e40218042012424e805a80430124280804b00fa193402b84bf089a041425685910a6a008403480e70a1a032c0de810f07661b2404e40218096015c00e80490a0212fc234802b075e00640108483098a05a40bc821a805701f40248105095a012c02b85910a6a140432680c501da00ac28680cb0386043c1d98347013a11dc61d402b803a12fc0158468818b01240258057003a140425f8469019e00ae05e80218b9600ac01080ad881e05041ac406d8272007202bc057014e043a02bc05701be01b405640bd844e11a2056c04900b71664082405780921404025807d06e619340d683af0a1a032c067810f0a3a027405680bd00ae016c1a381bd018a199c12783d102320b44083832d001e013c4474107834211a408a8136818b01f41b9864d0cba094c2b080c509d217cc08c8617058206842348131026d031626f83b302420b1c3f5405b835a012c210811b02b5015e1a482310d910126024816b08fe016a024c0490142015c08640a1809619cc046405780ae016e087807d06e602c41e74057809601f473f80570576015c4dd804b0092041c0db860d00fa39fc1b9864d021e169c0188469014e176c12480a10596031408b8409145a10e409885cb02e2098a02bc04b0092041c03e8e7f06e6027c02d810f016211a40b1831700ae089c131405b815a) (q (ReplayFast.packedGroup 6 0x27600d809c822f0dac010853d0b320154061810504aa067c70083470e0a27dc136409d81860414261809d021608ec044409d8b4e00c40ec8ebf013900562cc80cb00aa030c02581050b4e00c410e8257046a001c009801500120184032807f04f2050c0858469098613a42318805044e055c717862501de047c1ac80ff9b5a05ac6cb40ef81da103c2b88dd11b5a126464940ed8282030443181bf10d1032e14282d480ab1664065812d00a9039608a8054819738ec2ad842301960394126839d06a216fa072ca4104a2099414381708197257412c80ca81bf162c0c740dd872e3572061c0f71e4102fe07f82b11711015602a822e816f037436f40a78146029c09d8db6814f028c2e3818e814705343dc409981ae0a0c3d6406f8bda17ac6de405582c605dc0918d82808f030c3d44033837e07243df402784f213a2007c07f008e093c02480550b3202fc0138049001e039403f83dd0b3206ec02a85c5006601bc2e28099086e2612037c57b1b9100ce02a85c50092003c0728275006602040fc87c90a5638941c6806e8067009c024800f01ca01fc02383dd0b3206ec02a85c5049e133426b8033045e028c13080b70bb614cc1de847b014e26840cc898e814f0d640d2894a80670124072808100fe108c08b81df0a6602c405480d502a204a451889b3076a03ac19e836904ee05f2013c59900aa1714024800f01ca01fc02383dd099a135c040801f014e077c0198117016202a406a8151025228c44d983b501d6009c67540a7809608bc1cb80a2806701542e28049001e039413a80470b3201fc1ee84d70102037c01980a7052d037e02a85c50092003c072827501620a5a051c177045101562cc807f07ba0154024800f01ca01fc02383dd049e020406f80210142172c7038f15105a03b41c683a70a920f2c051818b138a14e400f861d03b903b647e826c81bf012400780e5048a01fc2e581e30ced03360c18da6801f042c00780cd00fe011c1ee824f0092172c2cc8055017f0d6420781ad023e35ac10a8385038a3534373818480ab01540b181831b4501566df81771b5900ce0198055014708bc0d681b91161003e023807f049e042c06f8081001e051c00b80be813302641108f2a80ab028c02a400f80fe011c26b8033001e093c08580df0092020407689a102a204a4132802106e2247a076c01f01ea01fc1ee80490b32028400d822f0b7e1f240ff82070a65003e023807f049e042c06f83dd0092020400785990142005c37f80050c520a3404d85c3028e01d40a28db8801f020403f800f028e02fe05180ef04c9003e097810b017e011c12784d7010201fc447800f025228c402a814f117222bc422888301da22ca0ccc1a504e1011e115828b046e08cc0238049095615fc0cc428b8e3208aa142c21d095508ae1158285008e01d42cc822f845e36040c18d8c845f05ac0d88da0845705dc11741e39b92001447e81ce816f088411581e2806702dc019405580aa00ca012c0250065033e067803281df03bc0194147828e00ca00dc01b0065005e00b803280ef01dc0194143828600ca079c0f300650a1e1bc8032808f011c01940d381a600ca049c09300650a1664f803284ff0cdc019427d8c0e00ca00cc019006509ce680803284df177c019426b8a3600ca133c52300650996745803284c71a3c019425f9ec600ca12ec7090065095e28a803284ab12fc019425189e200ca127c50d006509363398032848b147c01942418a3a00ca11bc519006508d628b8032846713d4019423189e600ca117c033193e011c091807502c616646c140f581ea229c0de89848453048c6ae42239e52087602e802106c5086e23883330131082e40d813b102d081e23e82da840b08140d981b1178508166cd81651751080e07b810482db0e1c6f2870281ef00fc07b41578a42271c0b640858642021433640fb870a141433887390e761b74346849b01f6132c0ab41ff82c6048c687418f831e1efa022c603008907f61cb8d6883eb07d40d8816b1b5507d66ca81831b0906d60da883e83e301f40b581d48397222c0e5884083df0c6c19941eb96e606c45bc41e796c6060c5af41e183c206cc0d88b9c83c32e5c0b28d5e83af06cc65f41a391be068a0e8c1d102d6061c5d541d1976e06cc6c541cd83662efa0e2c61d08ae2fcc32141718cba258205bc25b014602da0aac1551b0e061c5d34155836605c207ac1bf02aa25f2059c575095501d63fa825b021d012e0258cbf02d63322025c1b1030632ea022c11f0c9500ce01981c505360782019c1eb054e0c4402581eb054e11442838bcd0e721b1c03a80330b3a01140e685aa80eb012c0f3828a8097012c03a872b1bce07ac1538bcf08a1012e025828e80eb01d407a80d680eb194c1c481e100ea075c0e840858e721a2c07480848097012c05941ed881a114a0f5c0b3009600141478953051616ac0e883190c0606b427641e784fa035a0f2c817037e207a0e7c33d1d8506ee0dd816302ee30520ddcc13030630620ccc8c507b1064e70383cc831f223c0e7884482e72ea40b58bb482e305ac5d9414d907a073c444411b87be046a0a2c145032205c46cd41459b8605cc6c84101853a0a1c1488904805f0404070802e82373a5c17f411980120f3208acf5d089a0432076c509034a11840a2813b031e127a071c4370866) (ReplayFast.packedGroup 6 0x7cc00e84250fe605fc1e68267014a14ac355809b043d0076054819f021e02bc058832903e60a7c19380350b3204141028e97051a007403e40a9833e043c0548423017102a60cf810f015e095404787f3014302dc0164035876e00d4047c19f017100d61db8035011e10ac05780a90626144408a81b302d602845cc80bd076e1e7408240a183360654081812f024228c419f834703e6007c1cf85130001023e0478035022a0edc2cc80a103e902f61108b82814317ac453408f84aa00d408a816b0826105407e801519962f940ca8103190e097c0da8c16806b0454050810f018610440d9816b076e059c05e815501962d7c01a808f08de1b6c35780cd032e2dac0898127055e0ad40fd8b82819b2d7c086810f0822059c0d08b9900d2060408880d4819702841db80bd02aa06cc0b5819d17320edc08285511c1e18cc02b40bd81420edc061810f0162095474c81d08143030c20881b102d60edc12a8167033e066c0ca81150b3201bc6428d650226060404e80bd011a028413e8e990b8602c437f81ed01a502f62cc80bd036205ac6b280cb1b623ae43198dae819706c40b58f151b5a179401640c38016088c08a80bd836205ac6d940b98b320202052c0a50b3202de299810d104a04142cc853301ee064a052c0a50bd616640fa8ef10a65029609b8533007e064a00ac599002a02945d88183177d02960b281871b5500562cc8015014a02dc74b80b9042e354205cceb51d2e029405b8d951a86092c2ab82111a2102de0528ba51d6a2efa052c165174a02940b18bba814b01dc23f8bc718062a6a042c25500ef0f6c1ee852b023101c603d81e7007e01be037818303623102037cc4702d6310a02cc05900de06c40c18d8880df016407480cd00de0164749807100ee36e4042863d1acd02163a183ff1a3a084c6a4407783060162038c00300b21204038806f02d2060c7568c8880e3060c624406f80b201ae0c18165176901660748dc31b6201645e181751b36000c0b78179192a04e4627406384ae006202ccdb102d6366c01f80e91b86059c02c8c4f09021d0c698820d041e355a02cc059192a05a4001405981d2370c0b58ead1b35015e0b981b3030e3622026cbb1047e2e0a022cdb302ca2eda010c021008a003c074804c804301147ae8599004200fc00780571b42083410c8d4480af16640228f5d00ae040c0dd8021084601bc21a88ae80af0114010803f001e14da02ac1af08ca1072026c1ad1035011608a8599012900862cc80e480370d0c1aa80a504a6201200cc01900aa006c13983870c5213fc02c4019848a095402a801b04e60e1c314801908fe120c0f2811509fe000c0b48c4902d6311200dc0211156008445d824504aa006c02a81e500422104046830500ee129443287290e721cf434586bb066a04fc43f8201008a21ca010c055048a09540f2807704a2090427e801b00ae008446a838300990086122825500aa07940a080570036008403b8063070e0e9419f811f192e13041818e2b00d601940864059848a095400d80550042045402c4063848a095400d805500420454314815300b332240c1824504aa006c02a80210b32325202bc2450276095400d805500420794046811500ae322c0b78169176e312c02c84811a96362c0d88db30d86083c68f405580e2091412a801b00aa018c0e5805680c7015412282550036015c0c4805d00c50156122805504aa2042038c055048a095400d883680c7091425281410c3a038c07d405d839604ec0c44057822a015a02ac11500aa015e66981830b32338a02ac24504aa045425280550416206c0fe861d194e0e5c6dd87390c520bcc3458d4b0432192202ac39504a2090427e824504aa006c0e5837b009b1874042402180ee039c031810c8037093c122824104a2130a00ac1b10399004600684e48017001c2d38055046a095c00a800b1e420b5410e8599006201c40828021032a13a408e80bc8017005402a800b049a16fc1b1836b0b3201c40088e49020a38ec2ad842306a1004600a800b049a0d8c03885990b7e030c008801b007a1964013c05703e1002e00a800b05aa030c10e859900e2012a005c01500aa002c0ca82d50023004400a400b802a032c0058011843a166403882028017032c00a800b12ba237c02d400b819611a4004801500aa095c11a80070b32004400581e102f6020a005c00700aa08d412b8469020e002c5208473004d00462348107001a02dc05c804d0012003471d810500e21a2402e82d3071e0042026c04d1482156c23f847309d205842d0834b0b7902e621180b90492041434484590665032e2cc801500aa001c26183ad02c2022c2d38031007600f412b821d02123a240108475005a086c15083230d42153205ec0cf038e152a04ec09d036205ac6d7409d9b0e060c6cc4081822a041202bc183036208946854051847a035a00ac2d500aa00842cc80cb018604142d3803104ae001c00a819b00a100860ec805704f100562cc80cb00aa030c0258105043a095c11a80150b7e093432e86611c5e008405e8081033e33fc167801f01e9008612f81c3068e0e3c010804f0102067c48f801f111d00863148103098605240e3803d0a9a086c0f78131114e0a3412340158042005413e8676802b008433b80150b32032c02a80c3020a087412b8235000e006c04e8209022d))) (q (ReplayFast.packedGroup 6 0x17c03283fc8027004c00cc005001d004e1228013002a08e412a859900320f7c37980290d7e029c09e40198b32005401182390036046c00c401b8b32005401182390d3209b451c8019823e153a009c24f048208c416a40078026001a00ac01500661ee40db88ae802b001400a401784c618a200ac015001e00643df80170e060dac1eb4017802a003c00c801b04720fd400b80150092003c00c801b0f7e0e2c1cf836b0131006e00a8019009217f406b800f05261efa00cc019046208dc00d836b0e0600ba00dc1010712006400a8049073e17f44d0808d049e08c4007824d004a05642b981cf1e2a15f47038e0900a6184c00d40258712006400a8049073e0d042fe89a1011a1364126825d04fe156c70a878704f6024468c862500371ac41ec4019802a003c16a40158042166400d801902be005404f802f0c5204d405f401b8b323a5c04a40158652005200cc599064e069c04a83e11d2e05b200ac9a10029005e3d887a9008e33ea00ac01712a600bc01080d1065200843f680db011a09344a985cb002a00642f88047181e307c31f8c1a803337fc1a38329011a09342e58369002a371c6be86410c7e37446ed8a51135d005e5fd85c70b92218a00ac0170266095400d80190092005200dc255050e056a00cc13304aa06a419486770b320954010813304d608e400d83290092068c00c401b84aa008411c826b0b321b447ae808d0033006466e8ce30322334a00cc02101be028c09d81ad1b41005e12a8133050e009200ac021035200fc38840118022000a009c0850025002e005818702ca3322004c00903d500461c08c64801b31640c18c5c800f01ac5e181871b6100062618255001a001c000808b0022004e33e8c030409004600382550002022c08284c100ad003600080d0801305940eb400780020b540038079000e000412a803300f61e92003c00904ae000400383c50b320954045811f13a22de4006803316ae03e43dc400d88e6094427480b50381002e5bc818316e900262cc800104aa022c0048e97045900260228009030e2f12004c18300890006004806304aa001c08a800b021a042c01c80890162019400680b5002233fc000859900e900460318009000e002c085800d016a043401c82550112019405881150022082c40d861d023e16640ea8db1005207da008c5990216043401c80c5019e050c009808900ca012c0088059005220b401540138216043401c80c5019e050c044806503ca005c2e585990a66004c08f80ad01fd004e060894f01da235a006c00b0216043401c82550112002427380310b4e1f1c0f28599023e28ca005c00904aa002c0d784e70062031c2d387c7085a01a403981e480170024003811500320954005824d002e1664009810f0a8603dc01d803d0aa608ec12e872704fa0e2c205899b1c0219fc013400b80160024003811504aa1664009810f0a86018407b803b0096003414d802c801b16640f2807102d200340f4805d02ba3212009c063020602d4082400d911e0a24078400b822a001c004806304aa0034062854300aa016a004c0190016001c0318251006a00242398e3b01ee0f2c296801b012e13a2004c115003200242cc800b04aa11a40fa801312a618a402c85eb0519004e004803500321664082803904aa022400980bb06d601940628103019e09bc02580170016099c234812b00de05ec0b4801d065e0e6c00a81f91d0600a429980c101de253a00ac1050002094c1a7830303561bcc04e8533057d002612a8035001200542cc808900ce031437d814308d2012c0c681bd0ace0224033807d0096019400980c50df6050c081846901760c8400e833300220164177814b005701d40004015822a002401a825508d2041403684c100ae0c8401583310126004630e81ca801300d400c800b04aa11a42338009002200e402080430106005402880b300da05e40bd802b06660abc01b81db170100de00a816b0826013401b8b8280a3045410140358032002c12a810f0216150c030803d01ee0044028808f00fe045401a407f80fe0202047c0f70032002c08a81f481032f640d88bd280a30064005810f0216018412a8543002203dc01e80b3006a014403f8bd302d62f5203fc24301ad0146688816b1a2d00d607b810f0032002c0858061002201440ed803480fb0cc4098801c80eb08940f8403597c205ac5f2401d80fa05ac0d88d64800b1664002801d04aa020403f80350e861afc2958eb704d900d604081950336007401a8075011e040c215811503ea17ac453841717be060c5ee408f806a007400280810336065403a811501c207d42f58629051a30446cd82c91b1101d603a810b0bb609a400040758206023c005821d011a0c04025807501e9023e08a825d00fa137c206812f024228c419f834713ee0e7c0c5808e8103020412a801d000a043404d852b0d561f2a04dc0f70799023e1108d0e80fb357c0c18d5c80eb03741cb81831abd00162cc801d006a023c3818387000a0cfc03a807d00fe06540e940758e06095403a80f7079a00a42a2819501d6043a047c01d04aa023c07b8c6d0142007e12a80f718da175c3a1819b059e007c052888e811f007401a807d032a046c025818b1abe360c1cb888b0276222203ec1051d2e1f1200ec255003a01d4047401d833e043c0868255016202bc0548329064e) (q (ReplayFast.packedGroup 3 0x40104003804216640018255000a002c03b8008800b001400680050472000c30e8006801b005c0064003832a000a006c0150045000e00c800f1eba006c7ae80150032067c12a800f026e1afc7498023001a3d7409b80150472008c00880290005004624c8344801f0054008800f009e067c2cc8115111e007c02583970039004612780c9002a0a0416a824f04be01840e180c9002a004406c80ab024a16dc33b40118026004412780c88023006412282550022096c7ae801b8b320092008c24504aa005400c82391eba006c35f802300520042012c0150096008e01980a2803708c407984290072109c2cc85db010e) (ReplayFast.packedGroup 0 0x222bc0db8002800300040194003800200cc3dc40018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21963 : (runProg 6 (evenMask 217) (s21963,get4 s21963 0) p21963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h40 h60 h63 h64 h78 h80 h84 h88 h100 h103 h104 h107 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s21963 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4872 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z962,Z6080,Z962,Z962⟩,⟨Z1834,Z7086,Z1834,Z1834⟩,(R u60 Z2958 60)⟩,⟨⟨Z178,(R (R Z5133 u14 14) u78 78),Z178,Z178⟩,⟨(R u24 Z1204 24),(R Z6312 u80 80),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2177,Z7349,Z2177,Z2177⟩,Z3318⟩,⟨⟨(R u40 (R u24 Z373 24) 40),Z5424,(R u40 (R u24 Z373 24) 40),(R u40 (R u24 Z373 24) 40)⟩,⟨Z1411,Z6556,Z1411,Z1411⟩,⟨(R u45 Z2393 45),Z7516,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3729⟩,⟨⟨Z580,(R Z5725 u103 103),Z580,Z580⟩,⟨(R u29 Z1567 29),Z6796,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2616 113),Z7734,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4957,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z6136,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1967,Z7174,Z1967,Z1967⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z269 u14 14),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1281 93),Z6368,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2213,(R Z7402 u80 80),Z2213,Z2213⟩,Z3382⟩,⟨⟨Z455,(R (R Z5484 u103 103) u120 120),Z455,Z455⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6600 u64 64),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7546,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3859⟩,⟨⟨(R Z612 u80 80),(R (R Z5774 u100 100) u107 107),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1654 u88 88),Z6841,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2713 113),Z7776,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4636 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5067 u14 14) u78 78) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1109 24),Z6198,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u40 Z2034 40),Z7248,(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u60 Z3072 60)⟩,⟨⟨Z309,(R (R (R Z5188 u14 14) u78 78) u120 120),Z309,Z309⟩,⟨Z1348,Z6414,Z1348,Z1348⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),(R Z7450 u80 80),(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3501⟩,⟨⟨Z519,(R Z5544 u100 100),Z519,Z519⟩,⟨(R u93 Z1486 93),Z6674,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),Z7591,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3978 u14 14) u78 78)⟩,⟨⟨(R Z772 u80 80),Z5980,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1737,Z6871,Z1737,Z1737⟩,⟨Z2785,Z7820,Z2785,Z2785⟩,Z4769⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5105 u14 14) u78 78) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1158 24),Z6260,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2084 45),(R Z7303 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3199⟩,⟨⟨Z353,(R Z5252 u107 107),Z353,Z353⟩,⟨Z1382,Z6500,Z1382,Z1382⟩,⟨(R u109 Z2323 109),(R Z7477 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3642⟩,⟨⟨(R Z562 u107 107),(R Z5627 u103 103),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u29 Z1504 29),Z6757,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2557 113),Z7695,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R (R (R Z4152 u14 14) u78 78) u100 100)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6024,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6996,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u40 Z2846 40),(R Z4818 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4899 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z985 u84 84),Z6088,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1838,Z7092,Z1838,Z1838⟩,Z2982⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z5140 u14 14) u78 78) u103 103),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z6328 u80 80),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2184,Z7368,Z2184,Z2184⟩,Z3323⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5456 u103 103),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u60 Z1417 60),Z6574,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2397 45),(R Z7521 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3763⟩,⟨⟨Z584,(R Z5734 u120 120),Z584,Z584⟩,⟨(R u93 Z1581 93),Z6804,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u60 Z2645 60),Z7739,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z4378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4980,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z6150,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R Z1972 u104 104),(R Z7192 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R (R Z3048 u107 107) u124 124) u127 127)⟩,⟨⟨Z277,(R (R (R Z5165 u14 14) u78 78) u103 103),Z277,Z277⟩,⟨(R u93 Z1293 93),Z6382,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 Z2245 60),(R Z7409 u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3388⟩,⟨⟨Z488,(R Z5494 u107 107),Z488,Z488⟩,⟨Z1451,Z6636,Z1451,Z1451⟩,⟨(R u49 Z2505 49),Z7550,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3868⟩,⟨⟨(R Z617 u80 80),(R Z5838 u107 107),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6846,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2748,(R Z7781 u64 64),Z2748,Z2748⟩,(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5088 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1131,Z6218,Z1131,Z1131⟩,⟨(R u40 Z2038 40),Z7263,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z325,(R Z5214 u103 103),Z325,Z325⟩,⟨Z1354,Z6426,Z1354,Z1354⟩,⟨(R u45 Z2302 45),(R Z7455 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3596⟩,⟨⟨Z534,(R (R Z5562 u103 103) u120 120),Z534,Z534⟩,⟨(R u93 Z1490 93),Z6681,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),Z7603,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z4025 u107 107)⟩,⟨⟨Z782,Z5992,Z782,Z782⟩,⟨(R Z1760 u100 100),Z6876,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2796 63),Z7830,(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R Z4774 u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5111 u14 14) u78 78) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1187,Z6274,Z1187,Z1187⟩,⟨Z2150,Z7309,Z2150,Z2150⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u24 Z359 24),(R Z5262 u107 107),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1388,Z6518,Z1388,Z1388⟩,⟨(R u109 Z2328 109),(R Z7486 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3649⟩,⟨⟨Z566,(R Z5659 u120 120),Z566,Z566⟩,⟨(R u93 Z1527 93),Z6769,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2579 49),(R Z7704 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R Z4162 u14 14) u78 78)⟩,⟨⟨Z883,Z6038,Z883,Z883⟩,⟨Z1822,Z7039,Z1822,Z1822⟩,(R u24 Z2853 24),Z4833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4910 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z992 20),(R Z6110 u80 80),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1924,Z7135,Z1924,Z1924⟩,(R Z2993 u124 124)⟩,⟨⟨(R u1 Z195 1),(R (R Z5146 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R u20 Z1213 20) 24),(R Z6342 u80 80),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2188,Z7381,Z2188,Z2188⟩,Z3351⟩,⟨⟨Z406,(R Z5464 u100 100),Z406,Z406⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6582,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u40 Z2453 40),Z7526,(R u40 Z2453 40),(R u40 Z2453 40)⟩,Z3818⟩,⟨⟨Z595,(R (R Z5753 u100 100) u103 103),Z595,Z595⟩,⟨(R u93 Z1593 93),Z6812,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7752,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5034 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z6162,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1976 u104 104),(R Z7200 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u60 Z3055 60)⟩,⟨⟨Z289,(R (R (R Z5172 u14 14) u78 78) u107 107),Z289,Z289⟩,⟨Z1321,Z6392,Z1321,Z1321⟩,⟨(R u60 Z2250 60),(R Z7435 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3422⟩,⟨⟨Z500,(R Z5524 u103 103),Z500,Z500⟩,⟨(R (R Z1464 u84 84) u124 124),Z6654,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u113 Z2509 113),Z7555,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3876⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5956,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6851,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2757,Z7785,Z2757,Z2757⟩,(R (R Z4756 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5093 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1142 u88 88),Z6238,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2043 40),Z7285,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z332,Z5220,Z332,Z332⟩,⟨Z1358,Z6434,Z1358,Z1358⟩,⟨(R u109 Z2315 109),(R Z7459 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3619⟩,⟨⟨Z543,Z5587,Z543,Z543⟩,⟨(R u93 Z1494 93),Z6694,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2549 113),Z7618,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z4122 u14 14) u78 78)⟩,⟨⟨Z786,Z6006,Z786,Z786⟩,⟨Z1765,(R Z6944 u80 80),Z1765,Z1765⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7838,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z4799⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5120 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1195 u88 88),(R Z6292 u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2159,Z7314,Z2159,Z2159⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u40 (R u24 Z363 24) 40),(R (R Z5271 u100 100) u107 107),(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨Z1394,Z6536,Z1394,Z1394⟩,⟨(R u109 Z2356 109),Z7495,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3690⟩,⟨⟨Z571,(R (R Z5668 u100 100) u120 120),Z571,Z571⟩,⟨(R u93 Z1533 93),(R Z6782 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2602 113),Z7716,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z4172 u14 14) u78 78)⟩,⟨⟨Z929,Z6048,Z929,Z929⟩,⟨Z1826,Z7064,Z1826,Z1826⟩,(R u113 Z2921 113),(R Z4851 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4914 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z996 20) 24),Z6126,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1943,Z7152,Z1943,Z1943⟩,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z5151 u14 14) u78 78) u100 100) u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u20 Z1218 20) 24),Z6358,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2209,Z7390,Z2209,Z2209⟩,Z3372⟩,⟨⟨(R u65 Z441 65),(R Z5473 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6590,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7535,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3825⟩,⟨⟨Z605,(R (R Z5763 u100 100) u103 103),Z605,Z605⟩,⟨(R Z1629 u64 64),Z6830,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),Z7756,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩,(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5063 u14 14) u78 78) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z6182,Z1095,Z1095⟩,⟨Z1996,Z7208,Z1996,Z1996⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z297 u78 78),(R (R (R (R Z5179 u14 14) u78 78) u107 107) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1336,Z6406,Z1336,Z1336⟩,⟨(R u60 Z2261 60),(R (R Z7443 u64 64) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3463⟩,⟨⟨(R Z507 u78 78),Z5537,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1473 29),Z6664,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2513 113),Z7578,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3883⟩,⟨⟨Z748,(R Z5970 u80 80),Z748,Z748⟩,⟨Z1723,Z6863,Z1723,Z1723⟩,⟨(R Z2781 u120 120),Z7794,(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R (R Z4760 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5097 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),Z6252,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z2053 40),(R Z7298 u80 80),(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z349 u103 103),(R Z5237 u100 100),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1368,(R Z6448 u64 64),Z1368,Z1368⟩,⟨(R u109 Z2319 109),(R Z7471 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3635⟩,⟨⟨Z555,Z5601,Z555,Z555⟩,⟨(R u93 Z1498 93),(R Z6749 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2553 113),(R Z7622 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R (R Z4138 u14 14) u78 78)⟩,⟨⟨Z796,Z6014,Z796,Z796⟩,⟨Z1791,Z6953,Z1791,Z1791⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7846,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,(R Z4809 u120 120)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5125 u14 14) u78 78),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1199 u88 88),(R Z6300 u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,Z7326,Z2170,Z2170⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u40 Z368 40),(R Z5292 u107 107),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1407,Z6548,Z1407,Z1407⟩,⟨(R u109 Z2361 109),(R Z7500 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3710⟩,⟨⟨Z576,(R (R Z5694 u107 107) u120 120),Z576,Z576⟩,⟨(R u29 Z1556 29),(R Z6787 u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2612 113),Z7721,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4198⟩,⟨⟨(R Z933 u84 84),Z6062,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u40 Z1830 40),(R Z7080 u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u113 Z2934 113),(R (R Z4860 u100 100) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,Z6082,Z979,Z979⟩,⟨(R u40 Z1835 40),Z7088,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z188 u84 84),(R (R (R Z5134 u14 14) u78 78) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1205 24),(R Z6316 u80 80),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2178,Z7363,Z2178,Z2178⟩,Z3319⟩,⟨⟨Z380,(R Z5425 u107 107),Z380,Z380⟩,⟨Z1412,Z6560,Z1412,Z1412⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7517,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3756⟩,⟨⟨Z581,(R Z5727 u103 103),Z581,Z581⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6797,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2617 113),Z7735,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4964,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z6142,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1968,Z7177,Z1968,Z1968⟩,(R u63 Z3018 63)⟩,⟨⟨Z270,(R (R Z5158 u14 14) u78 78),Z270,Z270⟩,⟨(R u93 Z1286 93),Z6376,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2214,(R Z7404 u80 80),Z2214,Z2214⟩,Z3384⟩,⟨⟨Z459,(R Z5486 u103 103),Z459,Z459⟩,⟨Z1440,Z6630,Z1440,Z1440⟩,⟨(R u49 Z2490 49),Z7547,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3860⟩,⟨⟨(R Z613 u80 80),(R (R Z5779 u100 100) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1655 u80 80),Z6842,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2719 113),Z7778,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4733 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5068 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1111 24),Z6210,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u40 Z2035 40),Z7251,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z320,Z5210,Z320,Z320⟩,⟨Z1351,Z6416,Z1351,Z1351⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),(R Z7451 u80 80),(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,Z3505⟩,⟨⟨Z522,(R (R Z5545 u100 100) u107 107),Z522,Z522⟩,⟨(R u93 Z1487 93),Z6676,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2518 113),Z7592,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3991⟩,⟨⟨(R Z773 u80 80),Z5986,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1755,Z6872,Z1755,Z1755⟩,⟨(R Z2786 u120 120),Z7821,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4770⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z6266,Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R Z7305 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3207⟩,⟨⟨Z355,(R Z5254 u120 120),Z355,Z355⟩,⟨Z1383,Z6508,Z1383,Z1383⟩,⟨(R u109 Z2324 109),(R (R Z7478 u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3644⟩,⟨⟨(R Z563 u107 107),Z5633,(R Z563 u107 107),(R Z563 u107 107)⟩,⟨(R u29 Z1505 29),Z6758,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2558 113),Z7698,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6028 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u40 Z1819 40),Z7002,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u24 Z2847 24),(R Z4822 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4904 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z986 u84 84),Z6090,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z1905 109),Z7093,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2989⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R (R Z5142 u14 14) u78 78) u107 107),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u24 Z1210 24),(R Z6330 u80 80),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2185,(R Z7369 u64 64),Z2185,Z2185⟩,Z3333⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5458 u107 107),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1418 20),Z6576,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7522,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3764⟩,⟨⟨Z585,Z5736,Z585,Z585⟩,⟨(R u93 Z1582 93),(R Z6805 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7740 u64 64),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,(R Z4382 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4991,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z6152,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R Z1973 u104 104),(R Z7195 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z3049 u107 107) u124 124)⟩,⟨⟨Z283,(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),Z283,Z283⟩,⟨(R u93 Z1299 93),Z6384,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2246,(R (R Z7410 u64 64) u80 80),Z2246,Z2246⟩,Z3390⟩,⟨⟨Z489,(R (R Z5495 u107 107) u120 120),Z489,Z489⟩,⟨(R (R Z1461 u84 84) u124 124),Z6644,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u113 Z2506 113),Z7552,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3873⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5845,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6847 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2749,Z7782,Z2749,Z2749⟩,(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5089 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,(R Z6232 u64 64),Z1138,Z1138⟩,⟨(R u40 Z2040 40),(R Z7264 u64 64),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z328,Z5215,Z328,Z328⟩,⟨Z1355,Z6428,Z1355,Z1355⟩,⟨(R u45 Z2306 45),(R Z7456 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3613⟩,⟨⟨Z536,(R Z5568 u120 120),Z536,Z536⟩,⟨(R u93 Z1491 93),Z6682,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2528 49),(R Z7604 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z4050 u14 14) u78 78)⟩,⟨⟨Z783,Z5994,Z783,Z783⟩,⟨(R Z1761 u100 100),Z6887,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2797,(R Z7832 u64 64),Z2797,Z2797⟩,(R Z4776 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5116 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1190,Z6278,Z1190,Z1190⟩,⟨Z2151,Z7310,Z2151,Z2151⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u40 Z360 40),Z5263,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1389,Z6528,Z1389,Z1389⟩,⟨(R u45 Z2332 45),Z7490,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3651⟩,⟨⟨Z567,(R Z5663 u100 100),Z567,Z567⟩,⟨(R u93 Z1528 93),Z6770,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2587 49),Z7712,(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R (R Z4166 u14 14) u78 78) u107 107)⟩,⟨⟨(R u20 Z894 20),(R Z6042 u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u40 Z1823 40),Z7047,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u40 (R u24 Z2856 24) 40),(R Z4839 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4911 u14 14) u78 78) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z993 20),Z6114,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u40 Z1936 40),Z7138,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5148 u14 14) u78 78) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R Z6344 u80 80),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2197,Z7384,Z2197,Z2197⟩,Z3352⟩,⟨⟨(R u1 Z408 1),(R Z5466 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1423 60),Z6584,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2458 u64 64),Z7532,(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3821⟩,⟨⟨Z599,(R Z5754 u100 100),Z599,Z599⟩,⟨(R Z1604 u127 127),Z6815,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7753 u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5058 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),Z6170,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1983 40),Z7204,(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u60 Z3056 60)⟩,⟨⟨Z292,(R (R (R Z5174 u14 14) u78 78) u120 120),Z292,Z292⟩,⟨Z1323,Z6394,Z1323,Z1323⟩,⟨(R u60 Z2252 60),(R Z7437 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3424⟩,⟨⟨Z501,(R Z5526 u107 107),Z501,Z501⟩,⟨(R (R Z1465 u84 84) u124 124),Z6656,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u113 Z2510 113),(R Z7556 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3880⟩,⟨⟨Z724,Z5958,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6853,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2769,(R Z7786 u64 64),Z2769,Z2769⟩,(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),Z6242,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2047 40),(R Z7293 u80 80),(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3158⟩,⟨⟨Z334,(R Z5225 u100 100),Z334,Z334⟩,⟨Z1359,Z6436,Z1359,Z1359⟩,⟨(R u109 Z2316 109),(R (R Z7460 u64 64) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3620⟩,⟨⟨Z544,(R Z5590 u103 103),Z544,Z544⟩,⟨(R u93 Z1495 93),(R Z6708 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2550 113),Z7619,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z787,Z6008,Z787,Z787⟩,⟨Z1770,Z6949,Z1770,Z1770⟩,⟨(R (R Z2835 u120 120) u127 127),Z7840,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,Z4802⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5121 u14 14) u78 78) u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),(R Z6294 u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2164,Z7317,Z2164,Z2164⟩,Z3306⟩,⟨⟨(R u24 Z365 24),(R (R Z5273 u100 100) u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1395,Z6542,Z1395,Z1395⟩,⟨(R u109 Z2357 109),Z7497,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3691⟩,⟨⟨Z572,(R (R Z5681 u103 103) u107 107),Z572,Z572⟩,⟨(R u93 Z1535 93),(R Z6783 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2603 113),Z7718,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R (R Z4174 u14 14) u78 78) u120 120)⟩,⟨⟨(R Z930 u84 84),Z6050,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1827,(R Z7068 u80 80),Z1827,Z1827⟩,(R u113 Z2927 113),(R Z4853 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4915 u14 14) u78 78) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z997 20),Z6130,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1956,Z7154,Z1956,Z1956⟩,Z2999⟩,⟨⟨Z244,(R (R (R Z5152 u14 14) u78 78) u100 100),Z244,Z244⟩,⟨(R u24 (R u20 Z1219 20) 24),Z6362,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2210,(R Z7398 u80 80),Z2210,Z2210⟩,Z3373⟩,⟨⟨(R u65 Z446 65),(R Z5475 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1429 60),Z6592,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2484 u80 80),Z7536,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3830⟩,⟨⟨Z606,(R (R (R Z5764 u100 100) u103 103) u120 120),Z606,Z606⟩,⟨Z1639,Z6832,Z1639,Z1639⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),Z7757,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩,(R (R Z4557 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5064 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1098 24),Z6184,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2003,Z7209,Z2003,Z2003⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5181 u14 14) u78 78) u107 107),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1342,Z6408,Z1342,Z1342⟩,⟨(R u60 Z2262 60),(R Z7444 u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3465⟩,⟨⟨(R Z510 u78 78),(R Z5538 u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6666,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2514 113),Z7582,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3884⟩,⟨⟨Z750,Z5974,Z750,Z750⟩,⟨Z1734,Z6864,Z1734,Z1734⟩,⟨(R Z2782 u120 120),(R Z7796 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R (R Z4762 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5098 u14 14) u78 78) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z6254,Z1148,Z1148⟩,⟨(R u40 Z2054 40),(R Z7300 u80 80),(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z350 u103 103),(R Z5239 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1369,Z6494,Z1369,Z1369⟩,⟨(R u109 Z2320 109),(R Z7472 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3637⟩,⟨⟨Z559,Z5606,Z559,Z559⟩,⟨(R u93 Z1499 93),Z6753,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2554 113),Z7625,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R Z799 u14 14),Z6016,(R Z799 u14 14),(R Z799 u14 14)⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),Z6990,(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7849,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4811⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5127 u14 14) u78 78),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1200,(R Z6306 u80 80),Z1200,Z1200⟩,⟨Z2174,Z7328,Z2174,Z2174⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u40 (R u24 Z369 24) 40),(R (R Z5299 u107 107) u120 120),(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨Z1408,Z6550,Z1408,Z1408⟩,⟨(R u109 Z2363 109),Z7512,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3716⟩,⟨⟨Z577,(R (R Z5709 u100 100) u103 103),Z577,Z577⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6789 u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2613 113),Z7725,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4202⟩,⟨⟨Z934,Z6064,Z934,Z934⟩,⟨(R u40 Z1831 40),Z7082,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u113 Z2939 113),(R (R Z4862 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4877 u103 103) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z983 u84 84),Z6084,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u40 Z1836 40),Z7089,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z189 u100 100),(R (R (R Z5138 u14 14) u78 78) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z6322 u80 80),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2182,Z7364,Z2182,Z2182⟩,Z3320⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5427 u120 120),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1413,Z6564,Z1413,Z1413⟩,⟨(R u45 Z2395 45),Z7519,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3758⟩,⟨⟨Z582,(R (R Z5728 u103 103) u120 120),Z582,Z582⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6800,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2626,Z7736,Z2626,Z2626⟩,(R Z4346 u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4971 u103 103),Z35,Z35⟩,⟨(R u24 (R u20 Z1002 20) 24),Z6146,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1969,(R Z7188 u80 80),Z1969,Z1969⟩,(R (R (R Z3046 u107 107) u124 124) u127 127)⟩,⟨⟨(R Z273 u14 14),(R (R Z5160 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u93 Z1287 93),Z6378,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2242,(R Z7405 u80 80),Z2242,Z2242⟩,Z3385⟩,⟨⟨(R Z481 u14 14),(R Z5490 u120 120),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1442,Z6632,Z1442,Z1442⟩,⟨(R u49 Z2491 49),Z7548,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3861⟩,⟨⟨(R Z614 u80 80),(R (R Z5792 u103 103) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6843,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2731,Z7779,Z2731,Z2731⟩,(R Z4743 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5069 u14 14) u78 78) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,Z6212,Z1127,Z1127⟩,⟨(R u40 Z2036 40),Z7255,(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z322,Z5211,Z322,Z322⟩,⟨Z1352,Z6422,Z1352,Z1352⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R Z7452 u64 64) u80 80),(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,Z3540⟩,⟨⟨Z531,(R Z5555 u120 120),Z531,Z531⟩,⟨(R u93 Z1488 93),Z6678,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2519 113),Z7598,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z4016⟩,⟨⟨(R Z774 u80 80),Z5988,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1756,(R Z6873 u64 64),Z1756,Z1756⟩,⟨Z2787,Z7825,Z2787,Z2787⟩,Z4772⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5109 u14 14) u78 78) u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,Z6270,Z1174,Z1174⟩,⟨(R u109 Z2116 109),(R (R Z7306 u64 64) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3208⟩,⟨⟨(R u24 Z356 24),Z5256,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1384,Z6510,Z1384,Z1384⟩,⟨(R u109 Z2325 109),(R Z7481 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3645⟩,⟨⟨(R Z564 u107 107),Z5645,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1507 29),(R Z6764 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2575,Z7699,Z2575,Z2575⟩,(R (R (R Z4158 u14 14) u78 78) u103 103)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6030,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1820,Z7004,Z1820,Z1820⟩,(R u40 (R u24 Z2850 24) 40),(R Z4830 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4906 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,Z6106,Z988,Z988⟩,⟨(R u109 Z1906 109),Z7122,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2991⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z5143 u14 14) u78 78),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u24 Z1211 24),(R Z6332 u80 80),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2186,Z7377,Z2186,Z2186⟩,Z3335⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5459,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1419,Z6578,Z1419,Z1419⟩,⟨(R u109 Z2412 109),Z7524,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3765⟩,⟨⟨Z588,(R Z5738 u107 107),Z588,Z588⟩,⟨(R u93 Z1590 93),Z6807,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u20 Z2647 20),Z7748,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z4388⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5013 u100 100) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z6154,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R Z1974 u104 104),(R Z7196 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨⟨Z285,(R (R (R Z5167 u14 14) u78 78) u103 103),Z285,Z285⟩,⟨Z1304,Z6386,Z1304,Z1304⟩,⟨Z2247,(R Z7417 u80 80),Z2247,Z2247⟩,Z3413⟩,⟨⟨Z495,(R Z5497 u107 107),Z495,Z495⟩,⟨(R Z1462 u124 124),Z6648,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2507 113),Z7553,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3874⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5848 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6849,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,Z7783,Z2750,Z2750⟩,(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5091 u14 14) u78 78),Z87,Z87⟩,⟨Z1139,(R Z6234 u80 80),Z1139,Z1139⟩,⟨(R u40 Z2041 40),Z7272,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z329,(R Z5216 u107 107),Z329,Z329⟩,⟨Z1356,Z6430,Z1356,Z1356⟩,⟨(R u109 Z2313 109),(R Z7457 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3614⟩,⟨⟨Z539,(R Z5572 u107 107),Z539,Z539⟩,⟨(R u93 Z1492 93),Z6684,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2530 49),Z7612,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4062⟩,⟨⟨Z784,Z5996,Z784,Z784⟩,⟨(R Z1762 u100 100),Z6918,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2807 63),Z7833,(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4779⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5117 u14 14) u78 78) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1192,Z6280,Z1192,Z1192⟩,⟨Z2152,Z7311,Z2152,Z2152⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u24 Z361 24),(R Z5264 u120 120),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1391,(R Z6532 u64 64),Z1391,Z1391⟩,⟨(R u45 Z2335 45),Z7492,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3684⟩,⟨⟨Z569,(R (R Z5664 u100 100) u103 103),Z569,Z569⟩,⟨(R u93 Z1530 93),Z6775,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2589 49),Z7714,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R (R Z4168 u14 14) u78 78) u107 107)⟩,⟨⟨Z908,(R Z6044 u80 80),Z908,Z908⟩,⟨(R u40 Z1824 40),Z7054,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u40 (R u24 Z2859 24) 40),Z4844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4912 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z994 20) 24),Z6118,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R u40 Z1937 40),Z7139,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1215 24),Z6350,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2198,Z7386,Z2198,Z2198⟩,Z3353⟩,⟨⟨(R u65 Z434 65),(R (R Z5467 u100 100) u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1426 60),Z6586,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2467,Z7533,Z2467,Z2467⟩,Z3823⟩,⟨⟨Z600,(R (R Z5757 u100 100) u120 120),Z600,Z600⟩,⟨Z1606,(R Z6817 u64 64),Z1606,Z1606⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z7754,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩,(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5060 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R Z6174 u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1984 40),Z7205,(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z294 u78 78),(R (R Z5176 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1327,Z6396,Z1327,Z1327⟩,⟨(R u60 Z2256 60),(R Z7438 u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3427⟩,⟨⟨Z505,Z5533,Z505,Z505⟩,⟨(R u29 Z1469 29),Z6658,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2511 113),Z7559,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3881⟩,⟨⟨Z729,Z5962,Z729,Z729⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6854,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2778,Z7789,Z2778,Z2778⟩,(R (R (R Z4758 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5095 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1144 u88 88),Z6244,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z2049 40),(R Z7294 u80 80),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z347,(R Z5227 u103 103),Z347,Z347⟩,⟨Z1360,Z6440,Z1360,Z1360⟩,⟨(R u109 Z2317 109),(R Z7468 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3632⟩,⟨⟨Z546,Z5591,Z546,Z546⟩,⟨(R u93 Z1496 93),(R Z6712 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2551 113),Z7620,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨Z794,Z6010,Z794,Z794⟩,⟨Z1788,Z6950,Z1788,Z1788⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7842 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4803 u100 100)⟩⟩,⟨⟨⟨Z139,(R (R Z5122 u14 14) u78 78),Z139,Z139⟩,⟨(R Z1197 u88 88),(R Z6296 u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2165,Z7318,Z2165,Z2165⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u40 Z366 40),(R (R Z5286 u103 103) u107 107),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1400,Z6544,Z1400,Z1400⟩,⟨(R u109 Z2358 109),Z7498,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3696⟩,⟨⟨Z573,(R Z5682 u103 103),Z573,Z573⟩,⟨Z1553,(R Z6784 u80 80),Z1553,Z1553⟩,⟨(R u113 Z2604 113),Z7719,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨(R Z931 u84 84),Z6052,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1828,(R Z7076 u80 80),Z1828,Z1828⟩,(R u113 Z2928 113),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4916 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z998 20),Z6132,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1957,Z7165,Z1957,Z1957⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z247,(R (R (R (R Z5153 u14 14) u78 78) u100 100) u120 120),Z247,Z247⟩,⟨(R u24 (R u20 Z1220 20) 24),Z6364,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z2211,(R Z7400 u80 80),Z2211,Z2211⟩,Z3375⟩,⟨⟨(R u65 Z447 65),(R Z5477 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6594,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7537,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3854⟩,⟨⟨Z607,(R (R Z5768 u100 100) u107 107),Z607,Z607⟩,⟨Z1645,Z6833,Z1645,Z1645⟩,⟨(R u49 Z2682 49),Z7761,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4558 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1107 24),Z6190,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u40 Z2031 40),Z7241,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5183 u14 14) u78 78) u120 120),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1344,Z6410,Z1344,Z1344⟩,⟨Z2264,(R Z7446 u80 80),Z2264,Z2264⟩,Z3472⟩,⟨⟨Z512,(R Z5542 u100 100),Z512,Z512⟩,⟨(R u93 Z1484 93),Z6668,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),Z7585,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3885⟩,⟨⟨Z767,Z5976,Z767,Z767⟩,⟨Z1735,Z6865,Z1735,Z1735⟩,⟨(R Z2783 u120 120),Z7818,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5100 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1154 24),Z6256,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u40 Z2055 40),(R Z7301 u80 80),(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z3195⟩,⟨⟨(R Z351 u103 103),(R Z5248 u100 100),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1370,Z6496,Z1370,Z1370⟩,⟨(R u109 Z2321 109),(R (R Z7473 u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3639⟩,⟨⟨(R Z560 u107 107),(R (R Z5609 u100 100) u103 103),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨Z1500,Z6754,Z1500,Z1500⟩,⟨(R u113 Z2555 113),Z7688,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z4146 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6020,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6992,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u40 Z2843 40),(R Z7851 u64 64),(R u40 Z2843 40),(R u40 Z2843 40)⟩,Z4815⟩⟩,⟨⟨⟨Z163,(R (R (R Z5128 u14 14) u78 78) u100 100),Z163,Z163⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z6308 u80 80),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2175,Z7330,Z2175,Z2175⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u24 Z370 24),Z5422,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1409,Z6552,Z1409,Z1409⟩,⟨Z2382,Z7513,Z2382,Z2382⟩,Z3719⟩,⟨⟨Z578,(R Z5717 u103 103),Z578,Z578⟩,⟨(R u29 Z1565 29),(R Z6791 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2614 113),Z7728,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4210⟩,⟨⟨Z936,Z6066,Z936,Z936⟩,⟨Z1832,Z7084,Z1832,Z1832⟩,Z2942,(R Z4863 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4879 u103 103) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z984 u84 84),Z6086,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u40 Z1837 40),Z7091,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2978⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5139 u14 14) u78 78),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R Z6326 u80 80),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2183,Z7365,Z2183,Z2183⟩,Z3321⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5436,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u20 Z1415 20),(R Z6568 u64 64),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7520,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3759⟩,⟨⟨Z583,Z5733,Z583,Z583⟩,⟨(R u93 Z1580 93),Z6803,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2628,Z7738,Z2628,Z2628⟩,(R Z4348 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4979,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1005 20),Z6148,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1971 u104 104),(R Z7191 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z276,(R (R (R Z5161 u14 14) u78 78) u120 120),Z276,Z276⟩,⟨(R u93 Z1292 93),Z6380,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2244,(R Z7408 u80 80),Z2244,Z2244⟩,Z3386⟩,⟨⟨Z483,Z5492,Z483,Z483⟩,⟨Z1445,Z6634,Z1445,Z1445⟩,⟨(R u49 Z2498 49),Z7549,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3866⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5824 u103 103) u107 107) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6845,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2734,Z7780,Z2734,Z2734⟩,(R Z4747 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5071 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,Z6214,Z1128,Z1128⟩,⟨(R u40 Z2037 40),Z7259,(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z323,(R Z5212 u100 100),Z323,Z323⟩,⟨Z1353,Z6424,Z1353,Z1353⟩,⟨(R u45 Z2298 45),(R Z7454 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3575⟩,⟨⟨Z533,(R (R Z5560 u103 103) u107 107),Z533,Z533⟩,⟨(R u93 Z1489 93),Z6680,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2521 113),Z7599,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z4020 u103 103)⟩,⟨⟨Z776,Z5990,Z776,Z776⟩,⟨(R Z1759 u100 100),Z6875,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u63 Z2795 63),Z7828,(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z4773⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5110 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1186,Z6272,Z1186,Z1186⟩,⟨Z2136,Z7307,Z2136,Z2136⟩,Z3209⟩,⟨⟨(R u40 Z357 40),(R Z5260 u103 103),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1385,Z6512,Z1385,Z1385⟩,⟨(R u109 Z2326 109),(R Z7484 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3647⟩,⟨⟨Z565,Z5658,Z565,Z565⟩,⟨(R u29 Z1509 29),Z6768,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2578 49),Z7703,(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6034,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1821,Z7029,Z1821,Z1821⟩,(R u40 Z2852 40),Z4831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4908 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z990 20) 24),Z6108,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R Z1920 u103 103),Z7124,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2992⟩,⟨⟨Z194,(R (R (R Z5144 u14 14) u78 78) u120 120),Z194,Z194⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z6334 u80 80),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2187,Z7379,Z2187,Z2187⟩,Z3339⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5460 u120 120),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1420 60),Z6580,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2435,Z7525,Z2435,Z2435⟩,Z3813⟩,⟨⟨Z593,(R (R Z5739 u107 107) u120 120),Z593,Z593⟩,⟨(R u93 Z1591 93),Z6808,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7751,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5019 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z6156,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,(R Z7199 u80 80),Z1975,Z1975⟩,(R u60 Z3054 60)⟩,⟨⟨Z286,(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),Z286,Z286⟩,⟨Z1307,Z6388,Z1307,Z1307⟩,⟨(R u60 Z2248 60),(R Z7421 u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3417⟩,⟨⟨Z499,Z5521,Z499,Z499⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6652 u64 64),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u113 Z2508 113),Z7554,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3875⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5954,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6850,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2754,Z7784,Z2754,Z2754⟩,(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5092 u14 14) u78 78) u100 100),Z88,Z88⟩,⟨Z1140,(R Z6236 u80 80),Z1140,Z1140⟩,⟨(R u40 Z2042 40),Z7281,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z331,(R Z5218 u120 120),Z331,Z331⟩,⟨Z1357,Z6432,Z1357,Z1357⟩,⟨(R u109 Z2314 109),(R Z7458 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3615⟩,⟨⟨Z541,(R (R Z5573 u107 107) u120 120),Z541,Z541⟩,⟨(R u93 Z1493 93),Z6690,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2532 49),Z7615,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4066⟩,⟨⟨Z785,Z6004,Z785,Z785⟩,⟨Z1763,(R Z6932 u80 80),Z1763,Z1763⟩,⟨Z2810,Z7835,Z2810,Z2810⟩,(R Z4780 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1193,Z6286,Z1193,Z1193⟩,⟨Z2156,Z7313,Z2156,Z2156⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u40 Z362 40),(R (R Z5269 u100 100) u103 103),(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1393,Z6534,Z1393,Z1393⟩,⟨(R u45 Z2337 45),Z7494,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3689⟩,⟨⟨Z570,(R (R Z5666 u100 100) u107 107),Z570,Z570⟩,⟨(R u93 Z1531 93),(R Z6780 u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2591 49),Z7715,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4170 u14 14) u78 78)⟩,⟨⟨Z926,Z6046,Z926,Z926⟩,⟨(R u40 Z1825 40),Z7055,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u49 Z2895 49),(R Z4849 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4913 u14 14) u78 78) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z995 20) 24),Z6120,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R u40 Z1940 40),Z7140,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5150 u14 14) u78 78) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1216 24),Z6352,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2199,(R Z7387 u64 64),Z2199,Z2199⟩,Z3359⟩,⟨⟨(R u65 Z440 65),(R (R Z5469 u100 100) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1427 20),Z6588,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2473,Z7534,Z2473,Z2473⟩,Z3824⟩,⟨⟨Z601,(R (R (R Z5762 u100 100) u103 103) u107 107),Z601,Z601⟩,⟨(R u24 Z1623 24),Z6829,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z7755,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,(R Z4490 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5062 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z6178,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1987 40),Z7206,(R u40 Z1987 40),(R u40 Z1987 40)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5178 u14 14) u78 78) u107 107),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1335,(R Z6400 u64 64),Z1335,Z1335⟩,⟨(R u60 Z2258 60),(R Z7442 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3434⟩,⟨⟨(R Z506 u78 78),(R Z5534 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1470 29),Z6660,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2512 113),(R Z7565 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3882⟩,⟨⟨Z747,Z5966,Z747,Z747⟩,⟨Z1712,(R Z6855 u64 64),Z1712,Z1712⟩,⟨Z2780,(R Z7793 u64 64),Z2780,Z2780⟩,(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5096 u14 14) u78 78) u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1145 u88 88),Z6250,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2052 40),(R Z7296 u80 80),(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z348 u103 103),(R Z5231 u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1363,Z6442,Z1363,Z1363⟩,⟨(R u109 Z2318 109),(R Z7470 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3633⟩,⟨⟨Z550,Z5599,Z550,Z550⟩,⟨(R u93 Z1497 93),Z6725,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2552 113),Z7621,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨Z795,Z6012,Z795,Z795⟩,⟨Z1789,Z6952,Z1789,Z1789⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7844,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z4804⟩⟩,⟨⟨⟨Z141,(R (R (R Z5123 u14 14) u78 78) u120 120),Z141,Z141⟩,⟨(R Z1198 u88 88),(R Z6298 u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2166,Z7325,Z2166,Z2166⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨(R u24 Z367 24),(R (R Z5288 u103 103) u120 120),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1406,Z6546,Z1406,Z1406⟩,⟨(R u109 Z2360 109),Z7499,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3707⟩,⟨⟨Z574,(R Z5693 u107 107),Z574,Z574⟩,⟨(R u29 Z1554 29),(R Z6786 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2605 113),Z7720,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4194⟩,⟨⟨(R Z932 u84 84),Z6058,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u40 Z1829 40),(R Z7078 u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u113 Z2933 113),(R Z4855 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4917 u14 14) u78 78) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z999 20),Z6134,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1960,Z7167,Z1960,Z1960⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R Z268 u14 14),(R (R (R Z5155 u14 14) u78 78) u100 100),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u29 Z1255 29),Z6366,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2212,(R Z7401 u80 80),Z2212,Z2212⟩,Z3376⟩,⟨⟨(R u65 Z452 65),(R (R Z5482 u103 103) u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1432 60),Z6596,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7538 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3858⟩,⟨⟨Z611,(R (R Z5770 u100 100) u120 120),Z611,Z611⟩,⟨(R (R Z1653 u80 80) u88 88),Z6839,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2708 113),(R Z7768 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5066 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1108 24),Z6194,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u40 Z2033 40),Z7242,(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u60 Z3068 60)⟩,⟨⟨Z300,(R (R Z5185 u14 14) u78 78),Z300,Z300⟩,⟨Z1347,Z6412,Z1347,Z1347⟩,⟨Z2281,(R Z7447 u80 80),Z2281,Z2281⟩,Z3495⟩,⟨⟨Z518,(R (R Z5543 u100 100) u103 103),Z518,Z518⟩,⟨(R u93 Z1485 93),(R Z6672 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),Z7586,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3886⟩,⟨⟨(R Z771 u80 80),Z5978,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1736,Z6869,Z1736,Z1736⟩,⟨(R Z2784 u120 120),Z7819,(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R (R (R Z4764 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5104 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1155 24),Z6258,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u40 Z2056 40),(R Z7302 u80 80),(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z3198⟩,⟨⟨(R Z352 u103 103),(R Z5250 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1380,Z6498,Z1380,Z1380⟩,⟨(R u109 Z2322 109),(R Z7476 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3641⟩,⟨⟨(R Z561 u107 107),(R (R Z5611 u100 100) u107 107),(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R u29 Z1501 29),Z6755,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2556 113),Z7691,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R (R (R Z4150 u14 14) u78 78) u100 100)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6022,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6995,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u24 Z2844 24),(R Z4816 u100 100)⟩⟩,⟨⟨⟨Z172,(R (R (R Z5132 u14 14) u78 78) u107 107),Z172,Z172⟩,⟨(R u24 Z1203 24),(R Z6310 u80 80),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2176,Z7347,Z2176,Z2176⟩,Z3317⟩,⟨⟨(R u40 (R u24 Z372 24) 40),(R Z5423 u103 103),(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨Z1410,Z6554,Z1410,Z1410⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7515,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3722⟩,⟨⟨Z579,Z5720,Z579,Z579⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6793,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2615 113),Z7730,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4314⟩,⟨⟨(R u20 Z941 20),Z6078,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1833,Z7085,Z1833,Z1833⟩,Z2946,(R (R Z4864 u100 100) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21963 ok21963)
