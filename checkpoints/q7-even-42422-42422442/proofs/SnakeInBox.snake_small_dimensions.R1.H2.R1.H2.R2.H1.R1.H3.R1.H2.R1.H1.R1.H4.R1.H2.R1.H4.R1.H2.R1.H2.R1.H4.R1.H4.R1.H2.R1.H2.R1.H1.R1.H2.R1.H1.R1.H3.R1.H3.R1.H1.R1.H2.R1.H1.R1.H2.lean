import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s18255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265006135112823734324) (lf 57349) (lf 57349)) (lf 1515577) (lf 16443613413) (lf 10201096216)) (node (node (lf 9961593105864873598986) (lf 1153052356020912142) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1728707) (lf 7449731119) (lf 112155823800387)) (node (node (lf 122056462221454) (lf 1107975676205858852) (lf 122056462221454) (lf 122056462221454)) (lf 100949364644900102929465358) (lf 210014640652382) (lf 112161863598126)) (node (lf 11068532865974057410602) (lf 680011) (lf 3506497) (lf 6420241640352802766872))) (node (node (node (lf 4630814725) (lf 1080976068271784012) (lf 4630814725) (lf 4630814725)) (lf 105565532782744) (lf 15638257831) (lf 13087801408)) (node (node (lf 1253523) (lf 9076861016248450646038) (lf 1253523) (lf 1253523)) (lf 8486466154191170060422) (lf 13577312605488242360368) (lf 105563317338136)) (node (node (lf 1466531) (lf 936849882931986480) (lf 1466531) (lf 1466531)) (lf 132506252353737) (lf 3178761) (lf 13422362678)) (node (lf 105015105872015) (lf 6375989279) (lf 3375445) (lf 83568521297944))) (node (node (node (lf 13355901063) (lf 828737101985349640) (lf 13355901063) (lf 13355901063)) (lf 1564735) (lf 1080992019110232232) (lf 16107462768)) (node (node (lf 118207768879251) (lf 108864805044256) (lf 118207768879251) (lf 118207768879251)) (lf 13490512009) (lf 16443662547) (lf 10603839518)) (node (node (lf 127005338427527) (lf 1153035866164822072) (lf 127005338427527) (lf 127005338427527)) (lf 1531287650685304900) (lf 3178789) (lf 13422461000)) (node (lf 92487031301390908245950482) (lf 843877) (lf 3408225) (lf 864777994169139230))) (node (node (node (lf 2885804043) (lf 1153049057083326472) (lf 2885804043) (lf 2885804043)) (lf 35737953509409) (lf 16175177957) (lf 963877533244899358)) (node (node (lf 1261038684137005078) (lf 1108013059601661984) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 12249052440094493458500) (lf 16577872086) (lf 16107503728)) (node (node (lf 1044936279962468488) (lf 9076870055333542608976) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9076798001593970114710) (lf 3195187) (lf 123159664394326)) (node (lf 12416622757) (lf 1990851) (lf 3375481) (lf 8264952087519248678956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911876090232886) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 35737953558553) (lf 16443547813) (lf 13087522846)) (node (node (lf 783713206178758790) (lf 1153012774138593302) (lf 783713206178758790) (lf 783713206178758790)) (lf 97926681079912863791333380) (lf 1080995317913796782) (lf 117653516173379)) (node (node (lf 35736342749209) (lf 936857585150722084) (lf 35736342749209) (lf 35736342749209)) (lf 53331750412365) (lf 1720439936224313406) (lf 123156980039726)) (node (lf 15906218149) (lf 14899888330) (lf 3195205) (lf 6641611576436974796824))) (node (node (node (lf 2617319431) (lf 1108016358136594459) (lf 2617319431) (lf 2617319431)) (lf 499755) (lf 16577781959) (lf 13690830915)) (node (node (lf 1237015) (lf 828752495148040224) (lf 1237015) (lf 1237015)) (lf 44535120437257) (lf 141303419363561) (lf 10201235480)) (node (node (lf 10773348927598900822020) (lf 114362497499184) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 131956429430988) (lf 3326217) (lf 14362001462)) (node (lf 1071961176664260774) (lf 14967038111) (lf 3490133) (lf 8855337958876459368472))) (node (node (node (lf 1188963496369373188) (lf 7674674271766769500168) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 532543) (lf 15906726091) (lf 963853888912908312)) (node (node (lf 118208171532435) (lf 1107993268392067104) (lf 118208171532435) (lf 118208171532435)) (lf 13490495625) (lf 16443662517) (lf 131951999451166)) (node (node (lf 1035920284480454790) (lf 1107994373138595908) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1540282755446358038) (lf 3211559) (lf 13690847308)) (node (lf 1482805) (lf 1892581) (lf 3539297) (lf 7896071241543333707806))) (node (node (node (lf 11476787339) (lf 108861180870670) (lf 11476787339) (lf 11476787339)) (lf 11806208975238511067168) (lf 15906676941) (lf 107214463746100)) (node (node (lf 1253527) (lf 140753461166112) (lf 1253527) (lf 1253527)) (lf 14027432139) (lf 7986913337) (lf 105564659515436)) (node (node (lf 90068884478223274941366282) (lf 9076870070726705397868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15101141145) (lf 3506485) (lf 6346391613663047041048)) (node (lf 1098979476296319140) (lf 7047258181) (lf 3539321) (lf 918829986595913774)))) (node (node (node (node (lf 1597575) (lf 112155421147190) (lf 1597575) (lf 1597575)) (lf 4362543157) (lf 7986815079) (lf 11678277678)) (node (node (lf 95668115988614) (lf 891820488425766934) (lf 95668115988614) (lf 95668115988614)) (lf 1026932878649893058) (lf 131407344877742) (lf 123151745450051)) (node (node (lf 1297071879269629976) (lf 9002947946860493013028) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 62128917192783) (lf 141303419248833) (lf 109963242962996)) (node (lf 61026184060967) (lf 1826911) (lf 3391821) (lf 783709903281045528))) (node (node (node (lf 9597689991) (lf 1153003977105915912) (lf 9597689991) (lf 9597689991)) (lf 11584834534455200006170) (lf 1908841) (lf 1335380)) (node (node (lf 47830836387863) (lf 1107976775717404704) (lf 47830836387863) (lf 47830836387863)) (lf 114912455614661) (lf 132507057856721) (lf 11275583518)) (node (node (lf 1026919682362613922) (lf 891820490707468344) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 7718215763) (lf 3211543) (lf 112163071557696)) (node (lf 35737416622125) (lf 1585320401457348640) (lf 3424599) (lf 8855446045267516456984))) (node (node (node (lf 1188989885655097350) (lf 891820487486242824) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 4228243487) (lf 15772246187) (lf 107212987351070)) (node (node (lf 963857191877664914) (lf 130855172161568) (lf 963857191877664914) (lf 963857191877664914)) (lf 8560226109437932765320) (lf 974963) (lf 1376310)) (node (node (lf 128104447402149) (lf 9076861041537218084932) (lf 128104447402149) (lf 128104447402149)) (lf 14430134471) (lf 3391789) (lf 131955086458956)) (node (lf 93091568025198314593337380) (lf 1876131) (lf 3178857) (lf 963857187447881758))) (node (node (node (lf 1679533) (lf 8781388847497343172622) (lf 1679533) (lf 1679533)) (lf 17181450430) (lf 1957999) (lf 5637693494)) (node (node (lf 12416393353) (lf 7674593222366639472676) (lf 12416393353) (lf 12416393353)) (lf 14027432133) (lf 1693418338862825528) (lf 11543412780)) (node (lf 15772016811) (lf 15034024088) (lf 3359035) (lf 711652309242986520)) (node (lf 65424767508503) (lf 7852564549) (lf 3359103) (lf 900815588220796974)))) (node (node (node (node (lf 1597587) (lf 105558754050112) (lf 1597587) (lf 1597587)) (lf 106115288703129) (lf 7986798631) (lf 13087703092)) (node (node (lf 1237139) (lf 8781587010278994346006) (lf 1237139) (lf 1237139)) (lf 127008023044231) (lf 62129856716849) (lf 94568200896536)) (node (node (lf 417827) (lf 9076861023945032040484) (lf 417827) (lf 417827)) (lf 62128917192777) (lf 3293443) (lf 117659824472116)) (node (lf 91277957943850287122169894) (lf 6510338079) (lf 3359055) (lf 7084360455804573614104))) (node (node (node (lf 10134610055) (lf 1044909887320227848) (lf 10134610055) (lf 10134610055)) (lf 12752142506) (lf 132506789159081) (lf 14362894422)) (node (node (lf 84023517438318590189256710) (lf 17180262432) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 14027399367) (lf 1085498367919587536) (lf 10603642910)) (node (node (lf 10847144907794593103878) (lf 936857586492899384) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16309182611) (lf 3440927) (lf 123158187999296)) (node (lf 1369155862660497452) (lf 15101321425) (lf 3440987) (lf 7527055295275178770462))) (node (node (node (lf 109961364447366) (lf 1071965572093034504) (lf 109961364447366) (lf 109961364447366)) (lf 12953575583) (lf 16175177963) (lf 107212987547678)) (node (node (lf 18143619768329) (lf 1071971067906097184) (lf 18143619768329) (lf 18143619768329)) (lf 1679437) (lf 7986667575) (lf 1376334)) (node (node (lf 128105521160329) (lf 140753059233896) (lf 128105521160329) (lf 128105521160329)) (lf 14967038103) (lf 3457327) (lf 16107044942)) (node (lf 11363716799950966136868) (lf 1892515) (lf 3342697) (lf 1008905283852566580))) (node (node (node (lf 43432789794823) (lf 8707800029585975410702) (lf 43432789794823) (lf 43432789794823)) (lf 680003) (lf 7584210991) (lf 105558753960000)) (node (node (lf 86441664369572614550798358) (lf 936838887815643172) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 61028331806735) (lf 17181868268) (lf 98967723868206)) (node (lf 59926672416811) (lf 761883) (lf 3375425) (lf 810740302104395800)) (node (lf 93696104730989123407855654) (lf 15906709733) (lf 3473791) (lf 8855355985369596788782))))) (node (node (node (node (node (lf 90119) (lf 7896107282434980642868) (lf 90119) (lf 90119)) (lf 35737953558581) (lf 15906676933) (lf 13087473688)) (node (node (lf 9961593105864873598982) (lf 1107967979624333334) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1613893) (lf 132507192090799) (lf 963882476215304259)) (node (node (lf 122058542669974) (lf 140748494602276) (lf 122058542669974) (lf 122058542669974)) (lf 12322920488879339945998) (lf 210014640652350) (lf 11677581358)) (node (lf 11068532865973856059428) (lf 12765570287955020955674) (lf 3522881) (lf 7084324427007554584600))) (node (node (node (lf 1105927) (lf 1080976068271833164) (lf 1105927) (lf 1105927)) (lf 864792845361676440) (lf 16577847527) (lf 13422362691)) (node (node (lf 1482899) (lf 1153055655092715542) (lf 1482899) (lf 1482899)) (lf 1035945575395639430) (lf 132507192107241) (lf 109961363914776)) (node (node (lf 1351717) (lf 1062950674377408560) (lf 1351717) (lf 1351717)) (lf 1080987069898653896) (lf 3211529) (lf 13690830902)) (node (lf 131404458746023) (lf 778271) (lf 3391829) (lf 963853888912801816))) (node (node (node (lf 13356032135) (lf 108860778348552) (lf 13356032135) (lf 13356032135)) (lf 4362592311) (lf 1080992018976014504) (lf 16107044931)) (node (node (lf 87421443301511) (lf 936856480001851424) (lf 87421443301511) (lf 87421443301511)) (lf 128106595147913) (lf 16443662515) (lf 10603888670)) (node (node (lf 783718705347707014) (lf 9076861034940148318264) (lf 783718705347707014) (lf 783718705347707014)) (lf 1531287651155091524) (lf 3195173) (lf 117661166649416)) (node (lf 12148170899) (lf 942181) (lf 3440993) (lf 86867056181278))) (node (node (node (lf 1171595) (lf 9076861008551869251592) (lf 1171595) (lf 1171595)) (lf 11806208975238779568176) (lf 132507057823917) (lf 1080950779504255006)) (node (node (lf 1261038683667218440) (lf 140753058463776) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 12249124504285802504266) (lf 16577773782) (lf 95669054717996)) (node (node (lf 1044936279962452104) (lf 1153056758496673872) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 15101255881) (lf 3375413) (lf 131955757547606)) (node (lf 134702591025317) (lf 1990819) (lf 3408249) (lf 918828887084285996)))) (node (node (node (node (lf 1138823) (lf 963880277192015926) (lf 1138823) (lf 1138823)) (lf 4362543159) (lf 15369543845) (lf 1376419)) (node (node (lf 86871016292486) (lf 140747555078166) (lf 86871016292486) (lf 86871016292486)) (lf 97926681115941660810297348) (lf 1080995317913796782) (lf 117660831105102)) (node (node (lf 53328528793625) (lf 8560226089090658467876) (lf 53328528793625) (lf 53328528793625)) (lf 62127843434573) (lf 17248952545) (lf 131953073193006)) (node (lf 129753983303844) (lf 6510321749) (lf 3227973) (lf 783709901670432792))) (node (node (node (lf 1543626759) (lf 140753998102555) (lf 1543626759) (lf 1543626759)) (lf 516147) (lf 16577781927) (lf 13691805772)) (node (node (lf 17044108140563) (lf 936838887815544864) (lf 17044108140563) (lf 17044108140563)) (lf 57729259970569) (lf 132507192074449) (lf 117657945423896)) (node (node (lf 99517413531813) (lf 17181491248) (lf 99517413531813) (lf 99517413531813)) (lf 1080987069898653896) (lf 3162383) (lf 15033172022)) (node (lf 1071952929991475342) (lf 123160269340830) (lf 3539285) (lf 918817892102406168))) (node (node (node (lf 9740205143286557491204) (lf 8560117987306438590472) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 4228309039) (lf 15906726059) (lf 963877532842246168)) (node (node (lf 118208171532423) (lf 140750642249760) (lf 118208171532423) (lf 118208171532423)) (lf 128106595131529) (lf 16443547829) (lf 11544100908)) (node (node (lf 1035923583015338118) (lf 140750777516100) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12618104422856248672278) (lf 3309863) (lf 13690896460)) (node (lf 31339638579237) (lf 1925349) (lf 3195235) (lf 8265006123018195828766))) (node (node (node (lf 13624270987) (lf 1107963581577822222) (lf 13624270987) (lf 13624270987)) (lf 11806208974138999439392) (lf 15906676909) (lf 963869282075697204)) (node (node (lf 10268893321) (lf 1108019656671526944) (lf 10268893321) (lf 10268893321)) (lf 13758980293) (lf 7986815033) (lf 109962706092076)) (node (node (lf 11745468587) (lf 9076897092324469669996) (lf 11745468587) (lf 11745468587)) (lf 15034138824) (lf 3522869) (lf 6420178589958019465240)) (node (lf 31339772796951) (lf 7047258149) (lf 3187075) (lf 95663149203502)))) (node (node (node (node (lf 1204363) (lf 5637783606) (lf 1204363) (lf 1204363)) (lf 3825639449) (lf 7047274535) (lf 11677491246)) (node (node (lf 783713206178758790) (lf 1153029266813255702) (lf 783713206178758790) (lf 783713206178758790)) (lf 125357748953282) (lf 1974385) (lf 1080981565829988419)) (node (node (lf 303139) (lf 9076734923155465437220) (lf 303139) (lf 303139)) (lf 53331750395977) (lf 141303352131776) (lf 112162266251316)) (node (lf 61026184060943) (lf 6510338135) (lf 3440973) (lf 783709903683698712))) (node (node (node (lf 10134560903) (lf 882780298318970888) (lf 10134560903) (lf 10134560903)) (lf 1564851) (lf 7584161865) (lf 688195)) (node (node (lf 47832447000599) (lf 114354578391072) (lf 47832447000599) (lf 47832447000599)) (lf 13490512069) (lf 141303419347153) (lf 94568603549726)) (node (node (lf 1026919682631049378) (lf 7674728341350577111096) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5704933395) (lf 3424537) (lf 12885540928)) (node (lf 62125695688749) (lf 12986944728738600452128) (lf 3490135) (lf 6420241643651337650206))) (node (node (node (lf 1188989885655097348) (lf 1153029265873731592) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 516143) (lf 1071986469458493610) (lf 878307491057238046)) (node (node (lf 963853893275631750) (lf 135253218738208) (lf 963853893275631750) (lf 963853893275631750)) (lf 5302231115) (lf 974951) (lf 12886278208)) (node (node (lf 128105521160359) (lf 1044949476047650896) (lf 128105521160359) (lf 128105521160359)) (lf 16577650899) (lf 3457325) (lf 688206)) (node (lf 11363716799950966136882) (lf 1925351) (lf 3211625) (lf 1080950779504345118))) (node (node (node (lf 13691617418) (lf 936826793187737614) (lf 13691617418) (lf 13691617418)) (lf 17181450424) (lf 7584211051) (lf 13086916662)) (node (node (lf 253979) (lf 828752495148138532) (lf 253979) (lf 253979)) (lf 15906513101) (lf 206716105719864) (lf 117659287601196)) (node (lf 8633859947400709554314) (lf 778333) (lf 3391803) (lf 711652309645639704)) (node (lf 65424633258023) (lf 7852564517) (lf 3383707) (lf 8265042160611307880494)))) (node (node (node (node (lf 873787397950750854) (lf 1080969471202017344) (lf 873787397950750854) (lf 873787397950750854)) (lf 106115288604825) (lf 16040927463) (lf 1335350)) (node (node (lf 1466515) (lf 9076734915458884042774) (lf 1466515) (lf 1466515)) (lf 1035945575462789314) (lf 62129722695729) (lf 95667712540696)) (node (node (lf 1351843) (lf 828753594659766310) (lf 1351843) (lf 1351843)) (lf 12396716473473078755400) (lf 3449251) (lf 123157382692916)) (node (lf 91277957943850287122169870) (lf 778327) (lf 3408207) (lf 864774695634255896))) (node (node (node (lf 11208351879) (lf 1107960283042938888) (lf 11208351879) (lf 11208351879)) (lf 4362575925) (lf 1080992019110461640) (lf 15033720928)) (node (node (lf 84023517546404981246148614) (lf 108863999639584) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 128107132035271) (lf 1153054011731804368) (lf 105563719991326)) (node (node (lf 10847144912192639614982) (lf 1044943977549987896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1089988771729391762) (lf 3473695) (lf 131954281152576)) (node (lf 1369155863667154990) (lf 17248821471) (lf 3490139) (lf 783713201815928862))) (node (node (node (lf 109962438189190) (lf 1107994369112064008) (lf 109962438189190) (lf 109962438189190)) (lf 12819226783) (lf 132507057873069) (lf 86867056287774)) (node (node (lf 31338296188951) (lf 1107999865461932064) (lf 31338296188951) (lf 31338296188951)) (lf 44535388921925) (lf 7986667575) (lf 1376340)) (node (node (lf 828755251310133384) (lf 1108015263993741420) (lf 828755251310133384) (lf 828755251310133384)) (lf 16577650887) (lf 3506479) (lf 14362001492)) (node (lf 12416622771) (lf 1990891) (lf 3375473) (lf 123156577386550))) (node (node (node (lf 43433863667727) (lf 8781587005880947834894) (lf 43433863667727) (lf 43433863667727)) (lf 1614019) (lf 62129856700463) (lf 963877535526600768)) (node (node (lf 86441664369572614550798350) (lf 1044925280483147812) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 61028197556239) (lf 2097396) (lf 11677384750)) (node (lf 59926672416805) (lf 778323) (lf 3408193) (lf 864783497632940056)) (node (lf 93696104730989123407855638) (lf 16443580645) (lf 3506559) (lf 1008901980485746734))))) (node (node (node (node (node (lf 155659) (lf 8265042163909842763828) (lf 155659) (lf 155659)) (lf 31339772813337) (lf 15906676901) (lf 10940039198)) (node (node (lf 96217938911371) (lf 738672805482364950) (lf 96217938911371) (lf 96217938911371)) (lf 46734412161093) (lf 132507192058031) (lf 1008918473160097859)) (node (node (lf 122058542669966) (lf 7674674287159932289060) (lf 122058542669966) (lf 122058542669966)) (lf 1712209) (lf 210014640521278) (lf 11677630510)) (node (lf 11611234469) (lf 1827019) (lf 3547567) (lf 7527046284777389129752))) (node (node (node (lf 1006706695) (lf 131948912214094) (lf 1006706695) (lf 1006706695)) (lf 516157) (lf 16040911047) (lf 13423370312)) (node (node (lf 1482905) (lf 1153056754604359702) (lf 1482905) (lf 1482905)) (lf 1646665) (lf 141303419363565) (lf 112160387203096)) (node (node (lf 55528357404677) (lf 1107986671322202160) (lf 55528357404677) (lf 55528357404677)) (lf 123159329734856) (lf 3227913) (lf 639030)) (node (lf 131403384938639) (lf 15101321431) (lf 3424597) (lf 1080947480969265176))) (node (node (node (lf 7305658333200028598407) (lf 7231952413996934955016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4362592303) (lf 7449976939) (lf 16107724912)) (node (node (lf 118208171548823) (lf 1044942872669356064) (lf 118208171548823) (lf 118208171548823)) (lf 14027399365) (lf 2007157) (lf 117658348077086)) (node (node (lf 1035923583082487970) (lf 936857587298205764) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1761367) (lf 3309861) (lf 123158724870216)) (node (lf 16308936883) (lf 827427) (lf 3490145) (lf 864777995108745246))) (node (node (node (lf 1400971) (lf 8781325797102559870990) (lf 1400971) (lf 1400971)) (lf 11806208975238779568160) (lf 16175177933) (lf 918829986596020270)) (node (node (lf 1261038684137005064) (lf 1108015258624950304) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 114912724082885) (lf 135805928259798) (lf 98967589650476)) (node (node (lf 1400875) (lf 9076861061328427384936) (lf 1400875) (lf 1400875)) (lf 15101255833) (lf 3391797) (lf 131956428636256)) (node (lf 16443187381) (lf 8929278100447367282850) (lf 3424633) (lf 94563637575724)))) (node (node (node (node (lf 1204359) (lf 1008916274136809526) (lf 1204359) (lf 1204359)) (lf 3825655833) (lf 1892455) (lf 1597608)) (node (node (lf 95667109314694) (lf 8781478923887937257494) (lf 95667109314694) (lf 95667109314694)) (lf 1026932878649893058) (lf 131957436268718) (lf 131954482479182)) (node (node (lf 53330676293663) (lf 8707800041680603316260) (lf 53330676293663) (lf 53330676293663)) (lf 53331750412361) (lf 17248952513) (lf 12080037940)) (node (lf 1433647) (lf 6510321741) (lf 3342661) (lf 7084333434206809341976))) (node (node (node (lf 2617368583) (lf 891795198718427144) (lf 2617368583) (lf 2617368583)) (lf 516123) (lf 15503777959) (lf 639043)) (node (node (lf 17044108140551) (lf 1107975676205760544) (lf 17044108140551) (lf 17044108140551)) (lf 57729796874249) (lf 141303419363537) (lf 123155503644696)) (node (node (lf 125906229502117) (lf 1108015258624950320) (lf 125906229502117) (lf 125906229502117)) (lf 1728595) (lf 3293455) (lf 16107044918)) (node (lf 1071961176664260750) (lf 1843297) (lf 3359063) (lf 8855355973274968883224))) (node (node (node (lf 1188989884648439812) (lf 8781478916191355863048) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 4228309023) (lf 16040943819) (lf 878300893987373086)) (node (node (lf 711652314142883974) (lf 114362497499168) (lf 711652314142883974) (lf 711652314142883974)) (lf 14027399305) (lf 134706416615604) (lf 11678318638)) (node (node (lf 101716168335525) (lf 1153035866970128452) (lf 101716168335525) (lf 101716168335525)) (lf 1540295949585891350) (lf 3309867) (lf 117661435084876)) (node (lf 64324987412517) (lf 1990885) (lf 3309923) (lf 918821190637289502))) (node (node (node (lf 1417355) (lf 738668407435853838) (lf 1417355) (lf 1417355)) (lf 12953567416) (lf 15906480301) (lf 109964249595958)) (node (node (lf 1253513) (lf 140753998102560) (lf 1253513) (lf 1253513)) (lf 15906480331) (lf 7852597305) (lf 112161729380396)) (node (node (lf 15772000427) (lf 1153056760375722092) (lf 15772000427) (lf 15772000427)) (lf 15034138776) (lf 3424567) (lf 711652307632373784)) (node (lf 31339772698647) (lf 7315693637) (lf 3219847) (lf 963865983540707374)))) (node (node (node (node (lf 1335435) (lf 8265042170506912530496) (lf 1335435) (lf 1335435)) (lf 4362543129) (lf 7986864231) (lf 13087653934)) (node (node (lf 1204243) (lf 936857584211197974) (lf 1204243) (lf 1204243)) (lf 125358017388738) (lf 62129856913489) (lf 86871619387416)) (node (node (lf 319523) (lf 1153035864822644772) (lf 319523) (lf 319523)) (lf 62127843418185) (lf 3195139) (lf 12080234548)) (node (lf 25841409253391) (lf 6510338127) (lf 3457357) (lf 8855220865286147522584))) (node (node (node (lf 11208302727) (lf 108860778217480) (lf 11208302727) (lf 11208302727)) (lf 1564843) (lf 13282160193960349040712) (lf 1597524)) (node (node (lf 30238650327047) (lf 130849266073632) (lf 30238650327047) (lf 30238650327047)) (lf 128106595147973) (lf 141303419314385) (lf 95668115193886)) (node (node (lf 1368103) (lf 8560172056890246201400) (lf 1368103) (lf 1368103)) (lf 16309215443) (lf 3490073) (lf 12885590080)) (node (lf 62126769446959) (lf 1585320401457250336) (lf 3359067) (lf 6641611579735509680158))) (node (node (node (lf 92919001325703) (lf 936857583271673864) (lf 92919001325703) (lf 92919001325703)) (lf 516127) (lf 1941613) (lf 900806791725080606)) (node (node (lf 963857191877664902) (lf 17181491232) (lf 963857191877664902) (lf 963857191877664902)) (lf 15772262603) (lf 974935) (lf 13423149128)) (node (node (lf 128104447402121) (lf 1107999870830952528) (lf 128104447402121) (lf 128104447402121)) (lf 14430134423) (lf 3359023) (lf 14362001486)) (node (lf 11363716797751741530148) (lf 1990887) (lf 3228009) (lf 963857187447930910))) (node (node (node (lf 1171471) (lf 1071934784022118414) (lf 1171471) (lf 1171471)) (lf 565315) (lf 7584211047) (lf 117660831105078)) (node (node (lf 1302559) (lf 882795691481890852) (lf 1302559) (lf 1302559)) (lf 15906480325) (lf 206715971502136) (lf 123156845821996)) (node (lf 1417261) (lf 761939) (lf 3522875) (lf 8855148807692109463576)) (node (lf 65424633258007) (lf 6778560549) (lf 3408255) (lf 8855337970971087274030)))) (node (node (node (node (lf 2483101701) (lf 1080973869248528456) (lf 2483101701) (lf 2483101701)) (lf 105565532881048) (lf 16577798375) (lf 12886237248)) (node (node (lf 1728659) (lf 1153035863883120662) (lf 1728659) (lf 1728659)) (lf 963880284776317062) (lf 62129454063665) (lf 98966247473176)) (node (node (lf 1368227) (lf 9076861025044543668262) (lf 1368227) (lf 1368227)) (lf 123709085556937) (lf 3482023) (lf 131953475846196)) (node (lf 96218744414351) (lf 6376054815) (lf 3457359) (lf 918817891968008216))) (node (node (node (lf 13355835527) (lf 738665108900970504) (lf 13355835527) (lf 13355835527)) (lf 4362575917) (lf 1080992019110461608) (lf 15033172035)) (node (node (lf 84023517546408279848181766) (lf 1107986671322202144) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 114912455614601) (lf 7986913395) (lf 109961766567966)) (node (node (lf 96218610196615) (lf 140750777417784) (lf 96218610196615) (lf 96218610196615)) (lf 1531274456545771588) (lf 3490079) (lf 112163608428616)) (node (lf 1369155863667154988) (lf 17248821457) (lf 3318163) (lf 8264925058224903012382))) (node (node (node (lf 900812294652502150) (lf 140750777024520) (lf 900812294652502150) (lf 900812294652502150)) (lf 1581121) (lf 15906726093) (lf 107212987596830)) (node (node (lf 31337759301641) (lf 140751447654432) (lf 31337759301641) (lf 31337759301641)) (lf 59928551710789) (lf 135805928259798) (lf 14362673238)) (node (node (lf 1044936279962468516) (lf 1153049061915164752) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 14430036119) (lf 3244337) (lf 15033172052)) (node (lf 134702322573477) (lf 1925315) (lf 3482023) (lf 1008911880922333248))) (node (node (node (lf 9961448981879698046982) (lf 8781713106670514438158) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1630403) (lf 7449960527) (lf 963880277192015939)) (node (node (lf 86441664369572064459407374) (lf 1071946878650023972) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12322920488879407095882) (lf 2097388) (lf 105564793733166)) (node (lf 11068316686594672508964) (lf 778315) (lf 3440961) (lf 900812294651969560)) (node (lf 93696104703966975552176150) (lf 15638241477) (lf 3539327) (lf 864790088797044788))))) (node (node (node (node (node (lf 286731) (lf 8855337974269622157364) (lf 286731) (lf 286731)) (lf 3825655861) (lf 16443547845) (lf 10603749406)) (node (node (lf 96217938911367) (lf 7674584207470803320854) (lf 96217938911367) (lf 96217938911367)) (lf 55531042021381) (lf 131957436268774) (lf 1080976068271767619)) (node (node (lf 999903581552427150) (lf 7674728330355460833316) (lf 999903581552427150) (lf 999903581552427150)) (lf 44535523156041) (lf 210014103650366) (lf 117659421818926)) (node (lf 15906218155) (lf 1728715) (lf 3178821) (lf 8855211858086892765208))) (node (node (node (lf 1543577607) (lf 1108015258624950299) (lf 1543577607) (lf 1543577607)) (lf 499763) (lf 16040911015) (lf 13691543628)) (node (node (lf 12080840850) (lf 90163174998048) (lf 12080840850) (lf 12080840850)) (lf 57729796874309) (lf 132507192107217) (lf 10201186328)) (node (node (lf 10773348923200854310916) (lf 108864805044272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 131955422757064) (lf 3293449) (lf 688182)) (node (lf 855780147877691534) (lf 15101321375) (lf 3473749) (lf 8855301930079440338968))) (node (node (node (lf 1122313) (lf 891813890416377864) (lf 1122313) (lf 1122313)) (lf 4362592287) (lf 16040960235) (lf 878307490654584856)) (node (node (lf 118207768879239) (lf 1071964470836232224) (lf 118207768879239) (lf 118207768879239)) (lf 15638012101) (lf 7852433461) (lf 123155906297886)) (node (node (lf 8486285992611741450374) (lf 1044943978355294276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1540295950055694418) (lf 3162407) (lf 131954818023496)) (node (lf 1089970077883973778) (lf 106994141370981130044981282) (lf 3514795) (lf 864777995511398430))) (node (node (node (lf 1663115) (lf 9076473702282449567758) (lf 1663115) (lf 1663115)) (lf 11806208975238779502624) (lf 16175177901) (lf 107214061289518)) (node (node (lf 10268893321) (lf 1108016358136594464) (lf 10268893321) (lf 10268893321)) (lf 130306155323595) (lf 7986913385) (lf 11543167020)) (node (node (lf 3154485291) (lf 1153056760107286632) (lf 3154485291) (lf 3154485291)) (lf 14430052505) (lf 3473717) (lf 756691609017630744)) (node (lf 16443154597) (lf 7852597349) (lf 3449251) (lf 918828887621337132)))) (node (node (node (node (lf 1335431) (lf 1080973869248479286) (lf 1335431) (lf 1335431)) (lf 35737953542169) (lf 7449944167) (lf 11544059948)) (node (node (lf 95668115988618) (lf 9076626829067826954262) (lf 95668115988618) (lf 95668115988618)) (lf 112163609419970) (lf 131957436235950) (lf 117653516222531)) (node (node (lf 53330676293657) (lf 8781587017975575740452) (lf 53330676293657) (lf 53330676293657)) (lf 62127843434569) (lf 17248821441) (lf 105565196386356)) (node (lf 26941189316623) (lf 6241820749) (lf 3457353) (lf 7527055291976643887128))) (node (node (node (lf 2617434119) (lf 8781325793804024987656) (lf 2617434119) (lf 2617434119)) (lf 417835) (lf 9076870068535266164902) (lf 1597518)) (node (node (lf 30238650343447) (lf 936839987327189024) (lf 30238650343447) (lf 30238650343447)) (lf 1477237857751474244) (lf 141303419347177) (lf 131951596797976)) (node (node (lf 1026915284316102818) (lf 1108016358136594480) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 5839167571) (lf 3162391) (lf 109964048269376)) (node (lf 1071961176664227982) (lf 1585320401457348688) (lf 3408215) (lf 1080947480969461784))) (node (node (node (lf 9740205143286557491204) (lf 1153022668803866632) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 516151) (lf 16040943787) (lf 86865915330590)) (node (node (lf 7895918115861830975622) (lf 127556637229088) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 15638012041) (lf 2023543) (lf 12080971828)) (node (node (lf 92919941079177) (lf 1153049061109858372) (lf 92919941079177) (lf 92919941079177)) (lf 1540295950055694358) (lf 3375405) (lf 123158993305676)) (node (lf 64325255864357) (lf 1876163) (lf 3424613) (lf 918821191039942686))) (node (node (node (lf 1679499) (lf 7674584203072756809742) (lf 1679499) (lf 1679499)) (lf 140750441922744) (lf 8855504637150434525356) (lf 13086867510)) (node (node (lf 1515673) (lf 747687701318516772) (lf 1515673) (lf 1515673)) (lf 130306155323589) (lf 206716105818168) (lf 11543363628)) (node (node (lf 11745452171) (lf 1153056760509939822) (lf 11745452171) (lf 11745452171)) (lf 14362935448) (lf 3522871) (lf 7526983234382605828120)) (node (lf 65424767508519) (lf 7315693605) (lf 3416479) (lf 1008901980485500974)))) (node (node (node (node (lf 1597579) (lf 918839882737614912) (lf 1597579) (lf 1597579)) (lf 106115288703145) (lf 7449927719) (lf 12080930868)) (node (node (lf 3422740499) (lf 140750777139222) (lf 3422740499) (lf 3422740499)) (lf 118210990497927) (lf 62129856913457) (lf 11275534360)) (node (node (lf 352291) (lf 8781695104366632828964) (lf 352291) (lf 352291)) (lf 62128917192781) (lf 3219847) (lf 12080283700)) (node (lf 34637770711055) (lf 794719) (lf 3490125) (lf 810731499434704920))) (node (node (node (lf 13355786375) (lf 936823494652723208) (lf 13355786375) (lf 13355786375)) (lf 1466539) (lf 132506789404841) (lf 14362001475)) (node (node (lf 47832447049751) (lf 135247849455648) (lf 47832447049751) (lf 47832447049751)) (lf 110514274869385) (lf 1153054011731837160) (lf 98966650126366)) (node (node (lf 10846928735012479320070) (lf 1153029269094957112) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14430134419) (lf 3359007) (lf 117660629778496)) (node (lf 62126769446957) (lf 1585320401323032608) (lf 3391835) (lf 783713200205316126))) (node (node (node (lf 92369178402950) (lf 1044943974328762376) (lf 92369178402950) (lf 92369178402950)) (lf 12953575599) (lf 62129722466349) (lf 918821190502998046)) (node (node (lf 1253401) (lf 1044949469739221024) (lf 1253401) (lf 1253401)) (lf 1053954476615417994) (lf 974903) (lf 13691584588)) (node (node (lf 128105521160357) (lf 140751448621136) (lf 128105521160357) (lf 128105521160357)) (lf 14967038151) (lf 3408175) (lf 15033172046)) (node (lf 11363716799950764785700) (lf 1892547) (lf 3309929) (lf 864790095776448564))) (node (node (node (lf 43432789794827) (lf 8560226076996030562318) (lf 43432789794827) (lf 43432789794827)) (lf 614467) (lf 7584211023) (lf 131954482479158)) (node (node (lf 18144022421519) (lf 108862657396772) (lf 18144022421519) (lf 18144022421519)) (lf 1062963875027697860) (lf 17248985325) (lf 131952938975276)) (node (lf 26941055131685) (lf 761931) (lf 3350935) (lf 783718704340123672)) (node (lf 65424633159703) (lf 107598678076773038304034852) (lf 3441023) (lf 918829986730311726)))) (node (node (node (node (lf 4630585349) (lf 112155823816780) (lf 4630585349) (lf 4630585349)) (lf 101716906541208) (lf 15638257863) (lf 12885450816)) (node (node (lf 14161207443) (lf 1153049058022850582) (lf 14161207443) (lf 14161207443)) (lf 1035937878814244998) (lf 13577312605488510795824) (lf 10200989720)) (node (node (lf 1400995) (lf 882806686598234160) (lf 1400995) (lf 1400995)) (lf 132506252353741) (lf 3547567) (lf 12885426230)) (node (lf 131403384971407) (lf 778319) (lf 3244369) (lf 83568118644760))) (node (node (node (lf 11208417415) (lf 7674584199774221926408) (lf 11208417415) (lf 11208417415)) (lf 4094074925) (lf 1049465172316979368) (lf 15033983072)) (node (node (lf 87421443301523) (lf 140749836845088) (lf 87421443301523) (lf 87421443301523)) (lf 15638012103) (lf 16577896691) (lf 112160789856286)) (node (node (lf 127005338443943) (lf 8560226100085774745656) (lf 127005338443943) (lf 127005338443943)) (lf 1531287651155091538) (lf 3244321) (lf 13422411848)) (node (lf 3691421747) (lf 140752589668560) (lf 3375457) (lf 7084360459103108497438))) (node (node (node (lf 109962438312073) (lf 1153035862943596552) (lf 109962438312073) (lf 109962438312073)) (lf 35738356228145) (lf 15906726061) (lf 963857187447791646)) (node (node (lf 31338296188937) (lf 1071984262045827104) (lf 31338296188937) (lf 31338296188937)) (lf 59928820162629) (lf 16577872102) (lf 15033761888)) (node (node (lf 1044928033423917192) (lf 9076861048134287851600) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 135804116164759) (lf 3309873) (lf 16107044948)) (node (lf 16443154611) (lf 1925283) (lf 3252619) (lf 1008916278968844360))) (node (node (node (lf 9961593105863866925062) (lf 9076861011850404134926) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1663171) (lf 7449927759) (lf 112155421147203)) (node (node (lf 104464276177038) (lf 1098968476816900132) (lf 104464276177038) (lf 104464276177038)) (lf 12322848423588720623630) (lf 1999084) (lf 109962840309806)) (node (lf 90673421238059478307651620) (lf 778267) (lf 3473729) (lf 1080956279747117080)) (node (lf 93696104730989123407757334) (lf 15638241445) (lf 10939990040) (lf 1008905279020384308))))))
set_option maxRecDepth 524288 in
private def p18255 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c41f8815e8a8f21e4294444581de0dba1f8c9cd12110a7e3d4850b06e107de4858909083e09f448782a503ee0a7c41f41f79216242420f827d121e0a9422283f114d207dc5378912897b0a944e843f19212242c1f88887083b010451d43f1921623e41f883fd120e007c5348029022a242420e803d10de063c09b85470bd614845218048883b242c5348029022a242420e8913083229c409d4445933e221a1f8ca69022a00a45378913083204ec2a385eb0a4215242f685cb121e0a944858909083e10ec50a8a4f14e6012406b8a4b058e244448384bd07e209d42224a7394d204540148a6f1226106409d890b121228ec4438a719486242c52785470bd614845348029009129a64858909083e09f448782a514d223c2536c41f14d709f414f4a159212242c20f890f054a09f450a829f806e0a7a50aca6b11e220fc014890912162854020888714da0ff4483801f14de244c20c8a1b115529be487890b1212107c13e82a501a929b64848a6b1216107c48782a502b610fa535c90b1212107c13e890f054a29a6021829e888b0f1c48a84a9095e1112528c011052514ae2f5852a80bb03b402e45718be615c4118490f92162854484803d10de00dc41f804311e2008c00888f9057e107c52885270b7a152c526841901aa244a028c115031e014450b8136888b243c222890c949b045452644a387f2111c251846e94cf221c43788ab01ee23e413086b10da6299612c80fe822303dc130811094c703b402c4a6184fa107c161829e938b04744e24a5f875209640824a5d84f60a4a52dc1ed0e4114be2f5852e878b0f141e08a5983da04ea52bc27b14ad076e0ed82389477107c13e82bf1475295e17a829093c70bac1c4441d84fa107415f89e294ab17b42e583c6829304740a4405383ca1332028c0510002014a145c275003e0a2a529c4a30836122a50ac90b14a624222c4ca150b11294e20f827d057e0a7a4f3c42113cd29460268a4f803e241c163c27b07fa0b1c1494a19822a03740f68a1900a129360c78138932f00444cb4a4b801a29260f280a6870b0e1417b49b7884626dc1ed848886b3108c27283db09210d561ac83550711291e0c88138939b010c4e642c9880e0b22522c27b132d290e06c88aa947307dc51c4a418b7a149a51fc429006e0a8251ec02b01ee02e251cc115147128ee1ae82a09473104c017813a853709f414d415982b20b3c02f4a37807a0a7a4e2c043138903561ad829a81a3035400680d0946b0c8428583be8aa717742a94a3382ce066a518c40b026528be1d381048297096c0a54a2d8132033a514c481060216442f7859a90f315dc2ec45519452154243bc099014d21ce4398879093621da515c06301190226031808889c7018c03944e189c20f542714a298bde17d24e5c257139515d62fe82310b0a15d2513c1fb0bee15b62f3856c944b09ec20382949447018c0454a2184ae09b250fc00f07c9287608e842707c9286e08a80d903ee012450cc13b142f123c2904543809a150c50ac5ed0a4515762ef855c942710d409c8a11891e17422f8c5f10be61682507c00d0026022a506c3110db116962f385a4859309ec164829294170b1c21d4a09883610f22f2c24504c5146e28d85e4851309d414441278226049a503c697042a1b4a502c6ab0d3e02dc34a4a0386c20dba500c27507d20a9c14449ff8206096c04849fd85a60e3417049f793ee0ec24fdc0f3049a02bc07c49f981e6094403d80fa93ef099c4fac5c50b8e16024f9c38b075d145e27d84fd097e10041f245158012145c28a49f1889a0b5a4f7c06705d201ca1afc35f071127b61d989eb8a0e27a64bd85be8a67179c29949e7823a054c0a449e587d6049a4f1c35b05410676034819d0111278604c80d293bf09ec08d801a856b0ad44ec49dd8bda150a4edc2bb13b3107c4e849d7813608e24eac1e7014d274e13e829c93a309f414f49cd84fa274229bc9cd0a6d263e23881ac8a77147429d459d931e16724e8c42d053d273e08e814a819b026406649cd8be616fa4e5c16b0359272613e82a28b3309f421682a28ad717cc2cc451f8a3e15aa4e3c5ed0b11271621681488b5b17cc2d6451d8a3a16724e1c5ef0aa116ce2e385b29383146c2d849bf8b1217b42e949bd836a1bfa24fc5db093d130626083888ac717c42f9856288870f2426f444188820f2422149bb87aa0f6c24349b9873e26124dbc42309bd176e2f885f30bb514061cf84770a0126d610d826c9367086413649b1823e048411c49af84ca25cc283497788ee25da236c46d09fd26b601c808a9357021c08249a98af615962f78564934f09fc1408388934b06fc0e949a3865e0cfa4d0c32f0695267e020829e933b05ac11c499b8e7e01ec35e4999837e07ea4cbc4070525123e2f58546891b14144b98224812312341e9848e811f023c0058090932b17f413185838a3e160a4c9c47909ae140a4c8c477073e135c280498f8bba17e24c6c5071317066c2fc85598bba15624c4c479130f0e8c283498588ee141a2aac5f30aa9260e04c801a930315e44bfc5f30a6d25f62fd853d8b8e14f24bdc5f30be125e610b826c92ef09241cf850712eb099c4b9c5f10be615e2135c311072a0eca134c3db079613fc05284cc844b09ac1128268876f03cc1cc824701f10ed61db8373076925c6104824304d1) (ReplayFast.packedGroup 6 0xc01e841f0056273a0c1c417052500ae4968969000628444af8499031a06ec12e88e504c2250c01581a1142900ae031803d04fa26c400d80a101460872001c92d12d20174431887f0326000c4a182f1091e14ac0c1891d120a228401582f912be256c02189da85e3000c4a183c300ba218c01285210092256c02e8863083a0bc21e1c05d10c6007448c825f82ae0ffc0f08130800701744318003003e073e16389508007000c4ad4183882e16da003c1cf1461000e4968969104e064c02e8863004a053c29185210a4a157451b852b000601fc003800500c2060c15f848f08ea293447c891c830727740dc81bb047a098412f83a30a0a17d42fd89c3046214f40c181cb01f204a40f583c3038128de4b482f9146e0aec4af414f80ba218c02480dd029d28de02e8863125a00944b48a3712b622844ec80dd0086012448e8521082e123c2db4a3792b601044ec4a11883e2842518c3f302510b5616a845294370a942204a15923a105c09c4a118576242a4dfc41f057e10fa4d5c41d114123e602189d885e30a7c45042cd80ba218c06e81e11285051e2168146853f0364472405d80ba250c078895b006e0b0402c415585e20a3a0a7c8a1083a256a02ec05d059e26aa075c289137e10d202ec05d006e256a02ec96500ba257c1668a6280bb0174160895a80bb24b4276896b0592254402e82a7093a177c2ea855d02aa246420480eb123a053c09788e502ea09840de40eb925a13b44b582c912a20174153849d0bbe174424785c5142621fc450803101d5055602e892d09da25ac1648951054e12742ef85d313ba25b450880210252084c076829e80bb01744b2840f12d223e44ad405d859e017448e841712b623c44b4405d859e00d40aa805c805700ac4724a13805e07b409d4a1187d20f9c4a882c912d50e0e2d2838294170ffc09749fd84ae25e24fcc9dd0ba610d24f0c49713c127c618486a693db0bc44af490f8836243a4f3c7430d4602c435e49e5881604ba4f0c88712d126ae536895a92ef00dc530477d80420fac21a85d3138e2774144812705b205d427145ef80421df409445c5882617ba225c1a5084e273a0c3c1a50b8901960c3844b00c9020e1d885190b81020624e849511f9000e0418003010123ce47984eb120101960328172805700ac4bb499f84b209c24bbc0f70105245e1d6836c922b0b7c500491384ae09ba488c425139117be2f6849d0bdd243e254843a921b1cb405b87628b171c5410887328ae715cc2c548ab836e25da2f9c3a7020117be50885de8bdb00b445545e7882604e22efc3e90869177624e8499122d173e01980ea8b9b100c14640eb81d60162211c9bb0845171e28882728b8b109c0a345bd804e286a0c8c41303210a4613d82908b7703bc52445b9804a22aa2dbc02914990f1601783c48b6b044c4f245a9861227f209bc3fd141503ee07980fa8253044c09440fd81e603f207cc0f301f1045608a81368273045409c458584b626aa2b7c5850add15362e3854c8b3f171c2e245978b8e16a22bbc5c70b2d14d62e385348a5315dc29440098b7a0022296c5bd0a5916562ee85948b1f17742c743f78bce0fda28cc5ef0a3108c62f782308b2317bc2c845618be615822b9c5df0b3d14fe2ef853e838317b40e043f78b9e0fda1e3c5cd078d0e0e2dc83828ac316d41c1454d8b760e0a28cc5b7070508c62b98230838315840e041698a9a05a2004c519001105660788158921709f451b414b823a052a484c11b1461241e13f89f0876f0e844fc419d807606720b9c11f02e5051e08e8146828b04740a242d784fe0b5a14ac10d076d04ce08d81328263046c098412f823604ba0a1c11d02850a3e13d828e838f09ec14a41218242071a19dc28106750a3613d828c920b00fc4f3429185e20a4205fc0bf00350a76019827d05820d7414e41f783ee242401b82c114c523e616088f1806e221e21289d090f30b0413e835b147d20fe2018a568efb0724053476781ee1d9a211c42309b9064608a8191092e284a2ecc4d70f3d16c6035808c8b470e5c4f64429870e0d8206ac42901a916662e084458bde168a1f8c0410b310a8e02185988277045409d42a1822a104c52c41f783ee23e2149c115148d07de484883f03ee0a8c15282ab120e0a841ad891304fa07dc1498407121d0a8615082a3054a1112150c1f712122414485883f03ee0a8c1558907054a2424482827d03ee16c4150842907e116c60fb899709da2442208c3830b62179c2dc42a392120a8c41f8879120a23c41ae888714860d74443802703ee0d6c489841101de1df427382b31222245448383e90bb210d427b849b121923c643c890501de242441f88f11486221c02089e0921f139c48848f190f2241407782a30d2d22ae2098a4c90f321e4151883f1156037c34b487992120a8c41f81f701d2221c53388f110f2242e1ad83f091e3009c206842d143223c243cc03d139121be1f4840f092e10d23d4c01f00990fc62758912854707dc218815f07e2221c01f890904fa10b41ae82a28bd7019c1aa43f1907e290c1f845d9803e175c293c5bd0a4e01321f8c83f004e07dc218815f07e20a94484827d008610b41598907003e013c29485770bb217ac489835b054517ae0fb82b3120e0fa41528411086a139c24d8915122213dc48645cb8a5221e421a43f183ee)) (q (ReplayFast.packedGroup 6 0x17ea024c04113a5001e353869b00f61a52002c025009100060008005000e04c2028c0391305001e4ad82bf0002017443180070046009c01488a1123a256c2138260800f053c0288919000a256c01e8001084a27244b28007128613b44b583570812079c4ea84cd0372004c1ed813b05ad001e0a78051123225944ad8001084a001401e84bd000e0174431814d03c2247449681870ba217542eb848f0aba29042f3818d043a097405e80b9003e054a0c3c965000e014448c814d123a104c496895b00021094002803d097a017443181871482065423a87a912a106564b28001084a001401e84bd0222177c1598950830f259400380511232053448e8413125a07840a7895b00021094002803d097a152c2af85e7031a087412e80bd0bbe054e4a8890902ea06f205ec0bd0001054604d8120829f256c0008425000a00f44e48367022104ee038813280a3256c0008005007a017409180070896057a003c007000a256c01e8a2a800f04ec02e886300020014003891d0052014448c801d009a1484247895b022206342f382bf12c904ee0028001054a04c64ad8111807a221a028c00100a20444152888712b50446028805d10c600040028007123a00a44ad8425110e2724098896b057e25941f382b306ba0d9c4a888a1003e04442c3858d091e14a4150804f12860b3410f411180ba218c00f800105120b6415a40bd89260242028c005007a256a003c03b030d001602880ef000a0174431887f004a04ec4a8801f009a14842478007123a0444028800500ba218c43f80250276254400f804d0a4627744e38007123a0f04209828912ca0b6412f8919024e05d40e7807d802601ca028c943000a0174431887f004a001c48e88e501be01f445081ed00a101f64ad807d013201041ae80d280a30144496407d9286001402e886310fe009409d8951003e0134290852f091e001c48e80e9114207b450c82a112b610344b288e501ae03dc05e82bf068a0a6a015c3db09990016000805d10c604ec4a882ab12ca106c4ad82a505360d1420e88a1000e247443f802500561484295852f11ca036407b8a3d000a01f40c7892c805704ec4a8805d10c6256c1558965083a228400f887f004a00aa09dc007123a0174431887f004a209c1638965029e246400e813b009a0a9415689ed051d04ee1f5801d08260094291852113ba123c2da81290b72179c09d81bf047e06540cb85710a9e06020a7c40b089e256a088ca4d1259012e1528526800f0a444b280071286097c48c829112ca001c4a1815307860a4c02e886310fe009402585451482286c026404b80020a4c1488965000e250c3d8896b07e6241445083c300ba218c093829f05222594003894302a6012c149892d00021dfc0d9877703460a444b28007128624144508153009621fc47280ff0ecd001e148896500ba218c43f892d004a054448c801d029e149429f8007114203740884007807e0a444b2805d10c6054448c801d10fe00940a7852313ba001c4b583fb0096047404c85b712a2073e1fa85ee82a30a444b2829302a20002025c29112ca073c148896505260174431887f004a012c4b582f101de250a178c05d10c6007c000814f0a46277400382f080970174431801f10fe009449680d70002109c149829112ca172c02580e90f62250c292853f1142044608888e48f630fec0a98a088b970fec152843a8987130c09045b784f6006c03781c685e324640a8c3ff02a22822098c40903ce04c2148c05d10c60a444a8801f0002109c4ad8043097a0fa443f8025009a148c4e3828905b20bc2254c7af06121ec2148c001084e0a444ad447593c21274158895e889f0acc52e429380ba218c43f80250526256c2278001084e0a460218290889f017443189510556007c1f4804d0a46271c14482d912b60004021842705e3272415ac00300ce241a149c00112ca12a44b6426186ba27220b9c44f02e506ee00f804e83730e2400184c1013a0cea0d0c3db079613320c9c025009906162e5804c812b102c52e402b853e0122001c35706a20e22000c00312ca01744318001054a0ab4155895f02aa2542000c00312ca025448c83eb12d2103c0c280011482175c015418592b6017443180270052228448e835d07e1000600080b980ba0134431409580ba218c4ad827d0236061443f803d00c6006c04c88a1004e000402685210a5e123c04a800312ca288c046819301ea06341a280b90bce037448e8943029a27120c9c03d011a27240c6842d03750616000892d00ba218c0128969000625942078497032601342928a410aba175c0dc85df086a05d44a883e71212079c4b5400192b6000c4b2896900ba218c00e801f12322544205826112be1254000840b04c20682000c95b00ba218c00f8951003a2464205826112be25a417c887f00c600f4046818d00020174431801f12a2007448c895b081609844af896905f221fc031803d13be026c0468a2304b6000c4b28495081e10d41f3896b03ce04cc0c2823880030174431801f12a2000400189650ba2123c2f3891d085a0a4615989d084c30ac414841bb8bce24720d0c4b90eb100ae21a84971259000e4ad805d10c6000c01389aa8007000c508895f007a017443181a10056007c15a89508343017443182a9039d00ae02e8863009a1484292848f0aba25a44968183123a) (ReplayFast.packedGroup 6 0x10c0a545b9861216e2148c3a30521070608c81c082d3045c0b44985874626120a6c24f0299035613e80d492bf096451741ff880a07fa0efc1df12bd262612c8766930f0e3418b83b288eb0e5c1888474930b0954282414d873605320f8c3a312fe25ec07c81f10a090dfe1cb83b083e725ec283850306fe07cc2b84983873a02c407c496d836a17924b5c3990766168c2df847112fe272c03a80fa92d314341384967876225964f48504878706a40d680630785258e095816283ff062409941fd83fe08ac0fe414b885a27241d4814b0205257e04d84c28bcf00a42f341cf93ba073a165c2cb14d9256e1ad84e085df100c177405b80b2016c078815c92a300841fa8126929f004450f42bb883e0fe425882bb0875250e1f48288925b111c21284a70915039e07380568b7b10140c4812e883310642de415782ae26fa002c18f01ba07b40028a1702290b1620382c48a870fd40108543024d24761d180fa8aff260413241478086051a2a9c5530afd24661d1852512fa27ea484c44714a50b16162828c920b241448486e903661cea484c1b1036a1bda482c6e3120a1c2a135c26b0a7714ec2df4905836e1bf2177c2c505de0a3247cc44714390c8e1de832291cb162402648a187321d0244dc24704c921ce4fc85b490c304fc21748538ada15f2065c0c90196006a407c16f035916e61c685b888c3118422c83e48997132426583e4901b0e5c2ae89e90761201e1ea83c909991fce0e38a2508c213fa3d4c3a9018a04023b3c3a9018a040a3a1c253090226323a0c0fb0a6f14dc1d845b38552211a149c2a9054e218207ec94d10a60ab44a7408981fa0224149452788920b5a1e3c2550f51022604486bd078e149c39742db847a06c42d941d786220eba09dc1bf0276158c0eb41af87020b6c19e41ab835e08d40d545b382ce060229fc46505ed127e1ce853e878f022439787410d7a091c1d1849f032e13541b28742832f14140cb83c687e70c2c2d943c784220fca1acc4d5134104c617984fc81fb1cbc044c3c701121af407e81310da907d6286835882631bac10d81310ece0294403413183ea143c09841f584aa07d44438399047e03cc2ab87f502ce2194407455784361d9a0fac0f304aa0e8c11f88870fe620340b3886481fb0f1c35e808901fa1d141cc80a50e2207d412a86eb047e03cc37f816710ca1c8224ac3110e7d03f639080fd01120f1c26b850f09fa13ec2008493014a133443983d5097e0bcc21d8963092a259a07ec3c701fa155a401c50f04e1155e37f81f5910e1b5207ec6bd0746095404483c70dd603cc0d9816706ca266c405819b0aae156c2ac853d0bf203f428481f5014a08c411f880290170e8c12a84db1015226610c826e910f086c510487f84aa261a43ec25113110b8e2c8844505c60e0419f429f862e0a7a43ac257136521ce287802a90cf01ec43a45778a1e13f21e3c6bd0aee1a8c085874510ce143c27e82f3078d219e249850f064e0f1a029c05304e5219626b81bf0aea1412431c4d5104f13bc0cb8504901702dc28487a992fa03f22bbc6bd0f521d1c28881530dfe1cfc03d808f09fa0f1c25385768f63135c45247a98e8a042c351477f80ea263a3bbc19b0a7a156a3b3c50d04e517be204840509fd177e10c827282770e5c09d45d582ce06cc0c045d188c227bc10f45cb8456074a2dcc2d305c516de1d283be8b67092423b839f053d0f1e1df83a506dd002600483c688b7118c22d83e48b57092405ec39b0179167626a8587849214122bbc4811101022604486bc869701741a5455f92f615761cb81448a3f135c27740898112147c397454f865e135419f85f10a0915361ce897b0a7f095405e453b92f614be1d08255130914ae23c85068a3f01c429382930e7a127c3a0838f0e4206fc11d83650e860cbc2638211067e074c28f85aa8a4f04343a245258746051225ec2630af225ec09d449f814a1c4223ac477053d10861ce80b709b22682180c2d308ee0c02205c13503f10b362858356817b1354282408988420b342058a2104da08d4119849304e60e8c12a80bd0e42135c28285f70ada1b5423a8711040e06fc24f81fb03f210c407b813502ba058402a874500e21cf4195818901120c5c4394475825611d427b818a893f1c84211c3a304aa108a23ac12b03d1108621080bc8847135c28285f70a3613ca205c0bd081609cc210c21b0da9102e286874687e7131c27743e789aa135c40543c38076006a1e0c479053d0b361e080710a220eec16643c1817a0d660778272817b02f4351435788ce13f2178c4d70346051214fc49f0a0d02f6085874501ae01c439e81090e5e0a7c05e82cd864e0ad628783be817b0e8c12a8511077e09c439f830504ae0b4c37f87211336120405780bc854314ec180429f874a279c3a1873f0e42034426d829f0a2209c412b808f0dfe266c240886506b2219a14fc7430e42136c39f873d0e8e0c9c23b830b1136108c44c42938d7a0424351429184aa14144be80fa84c3167417e425f873e0b4c0de421f898213320f0c4810a0d02f605e8300837b141c2ce83008373135c4b741a389de065e28d85f6832b15dc2fd41878a9a17ea015c4fb09fa1004015846e82a7095c138414f82f621f20a6c4db0a090516127813b89ae1412098c21b04e502f629d80fc817310840a2405d8b66))) (q (q (ReplayFast.packedGroup 6 0x192c1eb83e109ba191c5748acc8c8f194c32380b109aa2292574c4ad0c7e0e9c08486088c9712b431f83a7074a2b143258acc958b02945388ac509f52b9626a839b032d2b162568ac50c7d12b6256847115d22bac1cb862b0c420e345724aeb80a6121a574c4ad15cf18ac184862e8b47093c2d14ae382a61242256cae3090e09f413f827b095a0bdc2528956895b121c25684a709f92b96124867b0a0d2b8e182853f090d26fe1eb83cf04fa004413d89be8ceb135c33a4ae184aa27aa149c29301f926fe21e89be95b72b6c3104adf8c8a0c443174add8c12042c3014ab18c8a0c64312473d95620c5c39e495384fa09ec4a2c94510aa254a56dc10d0c112b664fa8264951f0c241d94659872a0e6432c40538a1a13ec1e783e100a5031613e83a9018a2a3a56bc4c713452b5600b8ad389fa1dfc23380729277005c0394847908e24ea3bbc16700f61dda526c2851185120e2338482949709245254847908e0aac4984a4b8476292c5264ad184a627aa33dc9e9075d14fe13f827b0a7d0a0613f82810cf529260df8a488cf70e9c1c4464b8c9619ec0848660959f166419e4acd958a09f446a4acb87ae0f3c21d485585562152564c97b03c12b1e1eb83e109b92b161dd89a695870924132468b872a0e4c345494f929e02322c4c2ad07d2007c144858915830094156804c824f0fbc0934ab395660a222a3c413093a151a073c03301cd2ace2c48ab2903b120423c881c957f29cc356873902121b1a0ddc02701ba06ea55ec01f12290a2e1f482ab0515151e21a854715650f1e1d183c69577107c0b047f588ee1fd20ddc2ab03751fb626a87ec8ceb135433a404986ba0122093c17b024d2ae623c85a2948f082c5234a7994f21b7a55bc03100b12ad600e804c956700a40264ab18e8e0c4c3a84965872e259239ec3190e792abe28784fa949f06fc5274aad836e14e2555c1b704c52aa613289f507692a9e286877e954b080c1314aa3876a27d45264aa193d20ed222ec21113290b5622e82d4833f08ec0cf4a9f80f60a822bac1670aea14aa54ec4d5069d078612981e092d709544b543c3946e0f0a2a7c39b0a9d04ee127813a90cb093c43241978492065a4f5c39713d60ec20f4ca4503d1100e17a840292cb25941d94a9b872e161a54cc23303d1047e08d811e952f180c0878620952b09242d14a93901a1ae2548c62b06261892547c28107c20f5c26f8360823f047c0c54817871a0e2c40b4a8d871a0e2c3a54a8b87f60ffc0f445978b2e1602544c38d10192a1e26584fe92cf0e5c4b34a858d2e042c35844038806071a29bc3990a6e03e2541c39307612a0653d86ba94ff12bc168499b93361c7a366c6cd0da529f61ae836a94f71acc0d886b494f31b4c08686b094e729cc085810f0d7529ce34a810d0d411d061cc82470e811b3653986cc94ef082c34f4a75841a1c7a069c00b01a529ce0d886ca932b09244ca80bc94e30f841e784cc8aa317542a8852a930304244c04a6f837e08c2090c21702411f6e26b87da94db26540a64a49816e2922534c23b03a51f8611d823d0fc1299e12d89e780e6138c4074853933a0162118c167047e08c22aac1bf040a279a0e6c2550aaa02f2009c013014d05fe4e18231039a05fa0fcc1bf0486291c42981f894b3136427748018026003404647ff94b21ffc4004a598422081c404498184aa26020e8c1bf03a126be12489ae94af0af402c4a31849e28c426d80b3144d07ce4bf897b03e5294e11d8a4c94630e6c51849b584b226d2527c0b314912936124819e949715e4205c97b01790a4626b824f040e06fc07983a3130a0a4443285f700ea05942b6840b034d25a6197833c8fff082c3ff422f897e201c26f41cb84b225a20cfc21104c901a60cf806882fb08bc0e5817c9493093c26d8a270299291e121826483e709540f9499b849a266a521c25712d128fe12489b8947b135c0d1448d8486135c1cf848c9477288c01e803105a106a60d681a90076288a4cec00b00e5247612a891c930309944c0899c8bd311c403a81aa8adf15bc2f44a37823e04740d44a3189b614220b9c1e509f501a6034817285b70b6c29c4a2b80ba0d1a29cc23d04cd038629c853301c1289626289a2943f0e6c50ec4db029a0cbc059834a880b07a4202812e9307119427f45558bf614f44c141f184a615540f840578062015a0cdc25308f2066a4d9c2591365286e1bd8445067d286628984fc942b079427f41bd873e06f245ac8b7136e22d24c9c24b1325121e1eb83dd090d0d5e2868356941313541484039820600e408249f9945603fa4f6c33b0711118e12980bc825b118c09649e7815e07ea4cec3a313f5154e04888b4830311540c042db8aa60b6a28bc9a70a2d1dfe23284fc83c30e7c0f0445388a617f20f9c87f0efe24720f8c1f30331030e0f88452817f030c05f41c383862672043c08713cd271608280631389279e042801a825f04bc0f445358a6a16023bbc3b704a21dda4f0c97f01f516162c289df80de276e051801a93ab04ac0af49cf838a08e24e2c103020a00e404649bf80ae0b42069c01301a5050e01a814288a7160c132416d82da114a4d5c21504c9266e05b839d01f104b6096848382d6062a225c483090a0f92002c029000906be1bb81ae807f00fc22545c5854e1712295c2530a55263e1c989a08297) (ReplayFast.packedGroup 6 0x234a206c2d905e6164c46d4139831e00a42a08545091e29040c181390326239c20682a50552236c31880030535148600e8521009905662e781591106296c45e436b86d6285c308463180ce0ba44834627842217a230ec39b153907e611d81f885b706c416d459d872e167230dc2a710a9185e1028a4e8c2300a40c1444993621122028c2ed00a1183e15e88f082ff08fc0bf4605840e068a0fcc20303f1034e069807285b7091416d4555821a1d02246c20b091905f6113817c849b09342aa45ff8a9a16fa2f4cad90761047e08f81b88a7b17a444d43d989fe0f441f183d887bf00bc0c188e71472237a1ecca15099908c618a8a4c837319041ef83d907c626c430e82570c3618442448479046218ec28784df037108c631a860513620e8c12b86110c3613742fd853d046219142ff42319362095c30884dd0bf6167c2fa86350c0a0e8c079861b048202943188617037e08c430780710c4e0c5c4f9461d8c3a199c30289b104820e8c33485ff014a185c31884c70c36135c33085630a0919a608489190c35199e30e89b10c820f7c1ec83e304b6184430d8489036a11e426f84d7125d198610181bf14d1047e233811e8cbb079410e4659894e06aa329c07b08f60c2c43d45e98af225fc4bd85e88ca30e644fd464d8732100a2f4c91d0bd221fa283c3970a0d192e240807b1015191608589fa8c7f06fc1e74639847e03cc1d1816710c903ae15380ea8c6b09644d8462f898a074a29ac5350449125631784950e8d18be18c830d0eb112b626b872a89531abc18886a6835b0eb40d684a90f5906b618883170f55069e0d684ad034d18ae3b283090eb118960d68a37010d15fe12c8802870302dc10384d9049a266207cc57f01f10b561708381067905c60b882d48c4319ec0f0461984b6004230ac285071e0d0a22ec23b08b917960d885e48c1b131c2a746098726100a19fc4c7067d14d64fa83b081cb039429a826480230e9c51780110205038607080f88c072a7c1db45a58492259a2c9c01f05522aca224c3a7145e040c0f5c0630021070601e89d2812f025c0f581c10a6202ea201c38b0761071e20181c7080e13fa028c44900ce0b5a008c01100a116160088a868a7f00444ed40bf802202fa265c01113bd12ce0088584810f004404343c380220f0a256c01111f1116e008845a8897004422540cb8022032a230c01108c1126e00884ca87cb00441f2401b8022006a1f6c20913010dae0148ab4850300dc02c427d894a1d1a13dc49b07da00840bd8872819f20743fa87f0818b0044031801a80a7014c3bd82110ef1014e10982150fad004600880c5014a033c26b866d00a619a2089c1e112fa0eda029c2810c7e12b4029823b0ca62a8a062c2810c7e12b406286590b0e17ec2cf80cf00a60ed41828a910a7e2ac2004c11307ea008400440c585020044062836b019f004407680a5050209f413d8a7109f613fc06784b314fd0a06566805380a60a0431a805300220d9431c8593074612b4123832f09aa28ac05e459380a600440528365095a19743308ae50c9915d626a819680a718fc256805315b6004406286390d1618d426a8197014a186225dc5a50b2500661cd832f07160ebc00bc5bf0b5a0d1a008c0110c7e2b34008863f00a61884301810905021822008c0530c42005c00884bb0c06269c2ba86390752022c304862f042a09f400c8635014e0e2c135864515aa183445d84b3142915d612484d512ce0e2c31a44bb80a62a5a256c0530c41121e11d820f04c90f5e24089ea87570c64180c67b0a5509fe1d383be819f144c029c3d7090e18fc2ba862b071a0eac029864504fe033c1cb83b30b7e25ec2b5852b0c2a272c03a83010c5d0f5e4d380cf097615d41d580530c8a121c317832908ee192c25683d712c115d6038827e8977014c322827f090e18fc0678011002e2b7c317808b1396185425d847b10f601c419444dd872e14aa256c9890ce90f861298ab887af0f5c1f0898909b90f7633d855c875709fc243863f00e22b9a13fc93b090e0f7431f84ad09fe29c413f8add142a0964136427f84fe269c243805307ba199c1d544ad85e609fa1d5c3050c7e0ed42df897b075618fc18283b50b7e25ec256838b0aba19bc1358650895b1574339443d93d227ca1eec27f002e029403982f314e213fa1e7c2530ae90eae2ae867684ff12b413f848707ba0f5c1e7827d07c209ec00b8625134e0d9c07480ed05a210f4443894f14ca0eaa256c68d0959192e243863f15ba0ea456f80cf0c8a18bc31c8477158e192a346c4870c7e2b744d3866787520db2256c4ad0c8a1896553893a895b124c243863f15be124c13f80cf137e2364256801904ae25e4053427f84fe1892325c4d512c109fe13f86671596192c4a946678022298a325c4870c7e0c3418c868c84ff24ec312827f04f60bdc243863f0022298c3258653861a18ba325c27d12a612bc4ab44878a1e121a323c2ad10a11836067827d119a21a417c88d0890f054c24386450022005c046895f095a18bc30684bb89761852306c0cf110112ee03d8608895b11e423b8666890f269c1d383b9074a033c1eb827d07c209ec25d827302b2137430684390cea2524469895510b60aa404440cf87ba0f5c24384ad0c7e033c2888ae2819f269c5628603095a18fc56283bb074e0e9400c8011019e)) (q (ReplayFast.packedGroup 6 0x6e431142cb861e190a130c30f073e09dc13042b180da055a13ec2b106ca09f416c86430c02097413a82150a161fcc27d865d126d0ac613e82d905621a4c28581b906de09d405287f30cd603bc1088936851b0a342e6840709f10b0e26b872c857b0e0c19e427d89260b6413e41fd86160bf20c7c1fb03fa089c0c782628577003c081427d84ba18b41cf827c856f08f413142b184920a720dcc3630372181c31b844904820a72026c4e100990a7613c84d5017a0e6c51542818a320a02149c30b03790a2e222833c8513115427f427d84ee18b430f864304fa098651f847704c10a062fa80bc84fb18b4314830b0c8509ee13b82fd08ee190a0ffc0f3073a09e413b81778a3205da0dcc36306d206e432481eb873a09e426a81bb068d078e13a8aaf098a064a0dcc3630c6e0e740dc81bb938217dc24f41b984f202c41a441778b5e05da0c9c34106ea0d0a0c8c4c509e9060e4ac82ab129505ee1ba837302ef13541a341758942176c43f415d84160834103879882b308f4555400f801e07aa0abc00f0c3100460078010818b003c0624139801e1612094c00f0a7d049e0078516817f003c05f411f801e132a08ec00f0965021e00780868237003c22d4115801e112a065c00f01950446007846081fb003c24d4095801e0f9200dc00f0035016e2408776802b094c4c6400f8c160474007811b0372016c00a83d902ba02540ad40158372047c00a846500e503761d182f0812b10e402c405b823e0f441f18015014a13344c18072809f05dc432404d89b20002017c1b102ce09140f08481131500b60b3819a804f03f4149895d0556217a010c4d70001001626a800180020084464800511c20aac41d80ed00020a9401088c9000a238446982ab050220ea000c8b700b622c4017883b0042232400f80010bae29040c9886b007600b4002804f05a210b404a400180b622c400288e10042232443788e7084e03740008447004e124c02681a50915013600288e1004e127446d88ed077a124c01088c9005e20ec00f886b0326148c4e3894305b20ca2013c0dd0002016c458800511c20084464886f11ce109c4698043000a238401088c9005a0ae446d802f1076007c013804d0a46271c50089c906c618ac25288ec81bb016c458800511c20084464886f11ce109c017883b003e00b446982b90086236c55e858d0a5202560268027804e27241ae888280b700bc41d80211192007c00288e107d2151c46d804f805a0ae4469402f805a0b04469402d805a20ec01088c9000a23841f488d3009e00bc02d84350bae290404a88bd037623b444183bd14f90256469805b0042232400288e10222000404a88ad04f622da04ac8d300b60084464800511c20fa4027802d1076037447584350bae290400f81e3100e0252088c0dd11d613dc47640dd805e001447084ed117a23b41de80ef06e10256485819310d5016e002805b11c100be01788ec80b7104c0ac402f805a20ec01088c9000a238400f802f138e236c48a8001009e234c14583e900b6239c20784350bae2904560886b007a018c04a88ad023614fc0ff409593ba0084464800511c20fa409484c709ee23aa02dc021119200b441d801f005e271c00288e111b62454000827d009f0014470804f11b6127445b404f805a20ec017800511c20084464801f138e250c16c8493064623b2017c8b70ba6148c01088c9005a20ec00f800511c221bc0c988e710d60444469402d91a6056446988b7005a00bc435402d8042232400288e107d2171401688db032204e2017c8b7000a238401088c907d204444738191005e05ea00ec3db08dd0016002883b12ee234a002c05b1162001445e88d3116e007445683ff02ad001602d88b100520084464801f000a02542a58a41009e0374441841d11a5001601088c9003e016c45882a911a6236c20e8a11000a220a04ac05b116200a401088c9003e23944698095083a220a04ac8d300b622c401480211192007c0f68a13078a045420b8289031a239c484800105be236c5088005916e0014435405b812a0afc469402191a60acc02d8021024d05664e688b0824f22c404ac9cd11a5016e04a88ac804322dc00ec0211192007441d88d305960adc01b8123026a016a010c1270042236a093c12710d6007441d88d302b2239c08882a505862384209849d0ef90566093886b003a20ec4698417093205d43be88e1058605620bac8d3003a20ec01b82a5054e27644704021824e21ac010801d1076234c508860f11c205d42da8541091e0f7c0bdc29d110505d60ba817b00020bcc2714127803a20ec01088d3006e049c46d85c514c22382093c01d107600b40c7807511a604d415e860f11ce06ac0c186ff0a922774093800105e61c0414287048273183c473401d91a6007415888c9057623841b582a911b6284409c886a86d70aec47082b111920fd400e802911a604e44358a1111b60dac2c9854311ce0b6416f81750946000215dc2b111920fd400e802911a6104c155827b0a8a06442a38001031a239c49688da8563007401488d3057623841f5840d030617b4473886b02220a94158854711b5103600e8549091e27742908127054a20fc00042bb91a60ff42274139831e234c1fa8139024e25440008175081a151447084a30576239c46d82a906d5151601482ab0bce123c29042bb8576) (ReplayFast.packedGroup 6 0x1d412f86a684970f4403a86fd0e3e092c038821e87a30ea408083c580da032a10fc6fd0e62097c399418b814a087c3b382350752062a10fc3ad0a260ea405283c4831701c423384ff04d2062c036840905ae087a1e2c4fd09f60144235821e8707137418b867a82a3135c513855c803b077c0a884ff079a00721bac3c3137605421b5c00d014d0d2607485f2868f131c27a433d84b611220bec9c302f909861078260864713ec27f84a513cd0c0e4fa837e85ff11ec51942f9872e0f72170c0a101fe01b405f42df850a0b8210dc399043504ae26b87ec810704ac0c5400981060022165c08314a90af60418514857701d405485f2855f0ef446541c382d6096c09689cf022a070c31242a1842e258a10dc3950fa10186030871904361cdc3aa87290eb60e7c26b819684f70e9c1504061814a09ec10d873700c21aac08486c5074e112412d872909c21c1c26b82a10ec606d423c8091125d0a8651a836e843709ec28782730542086c36e42a184f6143c394857f0d8a1aac06880af09c21ec214ec4d70c090a4612d80a50142021c07f80bf02de203c11c81df02a213ec27f84a5137509ee3b0827b0e321ca42ae84d70c0a131c3ad425f89020c2412f427b814a0db20fcc17304e503e61cb8309016b0b4c1db807b09020a82030c061073e1d52030c0610d8a02d43b0857f0e6e112412d87290e0e03e43b181dd036a14ac11d85fd0e32160c05289710d5503e603086c5016a1d84224825b0e0e15fc39b82cd01f21bca0eec249036a25d429540f984321d5205ac0b50ec61d5414884770622168c39440b585221d5403086c504f6119c27f81f90e6e02d4383825b090605ac11c807103ba1d3438c80f9151d09ee13d829187161d6a13dc0610d8a07e439b86f30eaa0864383825b049208f413d874d06122a5423889e684f707e439b80610d8a09ec145c0a101fe01bc05f427b8d5609e610a85e88433092411e81e1036225d20fcc06103961b1205ac0b5028b0c242408a94826b0c4423b8a9481f317242c18a52816b01c43a6407f8af20be44f0406180c21c1c089875480c302d4030871900fe1bcc11f821900c21c6403f86f3047e290c39b8729040614f409a84d703f101fe030871900fe1d8c13c825704f6200c3b0407f8e320b341ab87610e6e294c2bc855f0e51018603086f30516018437983a300fe1cdc11e81450e51018607c80710e521cdc148876300c2082405286aa85230b343b08a8d101908663b181b704321cda145c763036e03e439b4145828a25cc52342798e6e01841018728816b095405a871905161cdc11d826704f215e2145c0b502a614343b1828b0a1e09ec3b0428b8e321bcc11f821884f7095c1d1816b00e207cc3a685bf130d09e64bd85250e51086612b82910e510636288815282d3143c0a9407f8a1a01fc48940f9944201fe10c807e80c306dc0c6872900c21c6405ac0a500ff01fc35540618746091c079823b037e26bc44d80f908e611dc2bc80b512fe15c4030891c80ff2464394406180c201fc296816884ef27d452342758212294a083c3a90196041a116c9a90cc107fe037801a83730fec1fc84fe82ef059c00a408382ee18dc0dc822d04ea05ec13b80830cb60e2c406864e810705ec13b8083154e190c3168311154214ba041c17b04ee07fc04142778c0e042c3004275837208b41cb861f04ea043c30041eb948a20fc27f41b9845a05dc31b81b9072e03cc0f5863284eb18cc13a827907162b3c20141b98c0e1d9c12d861304ea09e4319862d071606e40f0426589ae0936126856d06e9098611d84c706460992041c27904ee03cc1cc808282f70ea452f8259057505de0bd81770c7908b60bd863c83ff05ec0ff8691071e1a120ffc38b071a1a0207fc25b010e03fa0f5c27504f209dc1c582bc82ef05dc14e838b049e19c20f1c4d5070506e614585f482f705ec0ff839b05be15fc130417b83fe07ac1c7839b045a0b7c13b817b037209ec2bf815303c6195c33285a100f612042b5830284f70b7c553817a83732a9c33f417b83d60e3c116817b05be06e413a827b0cfe2abc0988a45129909ee0ff839b02f60b7c13b83490b4215ac17f82fd00ea11dc4af827b0cc507fe116817b05be07ac157827506d615fc32f81ff071e1a0c3bf8aaf0d1209ec262859b088a064a0ffc2af05be15fc32f80f303d609d413c8277057905ee16f850f05be2abc26281ff03d60e3c15781b904ea064c2d085ad059605ec34142cb8efe188c165862c83ff07fc116c50f05bd05de0bb822d053907fe18282af03720cf433e83bf074e07fc32a433d860a0efc1d38391078a09860f5827504f20cf42d085ad04c20d1c07984db0c9d0f1616f82af0d120c3c1838693154e1a0a130c27904ee0e6c2b041eb855e1a3c13081eb0cb509862bf82610cf10e0e10984ee86eb17dc4c2436b855e0e6c1d1857f0cbd05de13c8277073605da157c2af060a0b7c1d282b4855f0abc13a827904ee18cc1c7834185c212ec19e42af8692169c2c7862905be0e940dc82750c460abc21983410c850d2631981e305bd0d0e2628aae8683144418f83be84f70e8413d42df84c2187a13ec87f05f22472130c27d05be098431643238b2e064a13ec27d0c860bc6285877e84fb09f40dc82750d0e092414e850b09fa1a0c02885cd074a0e241a8894a85bf)))) (q (q (q (ReplayFast.packedGroup 6 0x279a0f9c00903e60f665218a7283e7072c01c838d07b20e0c35d83970d6609240f943d98b7e25fc01c838d073227ec1c182550dce07cc38f4383948600220c8c19109fd072e1cb838d076103e62cf855a8013072c07c8009061305ec1f241cb839603e4004817b07f1065629781950b71072e0e5800906120e0c52f807500721abc26e85f90ab200b434c438387060e341ec43838612072c3ba83df0f5d0c26004817b072e0e341c180f90216072c1c683dd06121f4a1eec397075e16fc4bd843a839703e400481cb0a1a13f427d835708aa131424c878104e608040b9878b0f1208fc0df81d30ace16541ee44998a1a13ec26284fd08aa0d5c0bd810b0f6609cc10081730f6e1ed411f81bf03a6159c2ca85b90f750f762dc8790839700240e583dd0012143407c810b09f6131435c820d091f28f42ae43dd87ba1a520c7c48111b104ee1298a6e81f304ec07c818f0fee1fe418883b50b7e25ec2ae87e8831f123c1c5881f03c217ec2cf83b50622063a247c25307ae094c410847913d504ee07c800902761e3c0e587b912321fa209dc0f90012072c129848f022604ea247c7ab0f9a2464408443b83c21f4a07cc0f9061210ea07cc0f909fa1154247838d072e0ecc2df897b03c210ea247c38d072e0ecc2e085910b721c0a07cc38d0012143407c817b0011122e1ca848a82a3093c0a8448b871a2a3a016c1b30059121e11e88aa809b0d140264301821e0c02233c03900c103ae1f480ea8513119c27f417f898a0a240bf413b8f7204ec1eb41f3847a09e2004c009091607cc08786a483e700243a480390916121c380400980120c2424581f3021e1a9a0f9c38d00120c2424580390e0607cc3778245047a0e5c4fb448b8316002222dc0fd09f5063e1c6838b1045051610a8aa88013116c00481450e02063c3a4848784321bb20a2c1450e06063c22d8145071a0e5454785c90b06092434d8487047a26aa243c0090dc505161c6800908b6063c0a28397076617242c186ef08e709140d88538828b0e340a2446b847a291a230c20b0aba25cc12fc23d0bc9063e22d810d021e063c3b58771072a1dbc1258772831f116c08783a90d361a7c35386a50416091426b825f03c201d42fb85fd020215b42c180a9031d116e38f8731071a0be2226c4d70f35112e3ac84790e05110e23c881a88771c94544874883e71c0c0d886ee8317062c3984039801210ec0a980090a1a00e204dc1f3152500e604d8009087600e403881c3151a25ac549443b88760d5c0044415849e105221ec72509021bea206c38d0819105612986fa87c311e456840f9887a10541f0875901f21d4221ec6c907c21ad221dc0710072026c0e18a8d082a20341f0872c882b1c2c35a80c984d61c0a062c1b9087500e620a800904b20ea408180390192031221cc55d0f3d10be23b8790879b0f342214427930a1daa20bc9cd15760ede0b083b702b5105652f8008881b0c5c1f0440987622b242df4407914201ec39943ff8a260eb419481c311b90fee12485e8876f0ffc21d41e7843a008c45f41e59182233c15588348387070c18883090ea1070e3ac83170e91057637e83b70e6504d653b86a0818f085453a40c1818e030400d40ab88be068427f406b889a01ac16b40238156057401140ab82ba0854108879680471e6c10987fc801301c454683fb01360dfc2e485830012070c26b85a4801302941d681d5026a0fec04d8071151a028c0f281e70036008c2d284d706fe17042c8824913d6105435c87250e461a7c450853708fa16a4268821500ee02ac00488a8826b0fec04d8071151a0dfc2e485830b4a04d426b81c394a61c3209ac3fb00e22a3404d880d151a0e5c39187270e4a04d4125872d03861bea1fdc0710e620e3404d880d0e3d030e12485bf018617221e8c74b06121d4a1e1c9f10d490c061248486859f0b3c2174183830621720cfc5c90b06067a10fc337014d00de01b8a5683ab13ec27f84670a2502161d4808482770e2c1c687ce820b0c44360409b820a04ec10f8a731442095c0b582390136076c053413b843e04ec180813b00e20f0c086873b0e6a1cc418b80a503aa1c3a1e1c13b00e2041435f86c90d860c5c05281d50d6d0c0643a825702d608e4050837485c726ec1e141d5898e0e2c1d683970a2627cc27e85c108aa0b8a09dc357043e04ec0868735014a120c3878123098e1c7c2ae81bf040e17d42b281d48277041410f86bb0d86029424186b7024608ec263813b0d71087e08283d107f201c41f2821f06020c5c1f5c6c902161aba180c10500e20f941c6839707d60c0436443f98d6a042c34d421f86ae087a1f5c10b07b90f96352810b0d7d0f761ef86a687a3087c038810507ba0e641ab83e507a21c1438589f304aa16fc4bd89b90e050f46038821f06ae0f9408283dd07322a341e883010ebd0f46038821f06ae0f441f2c3670e790f4610f8357020a0f741cc89f30b7e25ec43e83d0853b0a742ae43e386ce02221efc25100f6097a1eec071151a1afc35a83570d920f661cb838287a307843ac421f820a087c08686c30d6a01c435f83970d82092e184843d03c1087e08280710d761bf4128873300f6087a0c5c3090e6504161d4818b010b096c0828103010a032a0c5c18b075209644e2418b8316092c087869b07b20f4200dc06d00350f6612280710d4a) (ReplayFast.packedGroup 6 0xf743854381888e115c00c817b0e16018426a870507021c0a22bc44708a72a9c17e444d901a1bea223c01903321bf200cc4470032066438789b50d9d112612c887706d627e2221c48108850a7e0d9829e888f029400cc1990031106e240844a8033104435082fd04a6106c03087350e6613541c5801906221cec4c1843b898a153a20dc3ad05fa00e421d841b143110ee4c184c50e6607842fb851b0e3e10e6106851e8837115448282530e7611d43994411875a102e0bd836c861b0e5418683ae853f0e5c23c8457053d04ae270812b00010ffe105848e87e70e2c13c4381862200620ccc1990df206641c043dd86221c0a1c0c0a507020bf411e80710dc50e061cb82490d36043c13c824b87161c120ccc3dd0e2a0e041ca81e1090217dc2fc85fd138215642c187170496066438980710dc90e0634e821505fa0e0410c86e508ce11b426281a287bb02941ee807105f90f761eb810f0d32118434f43d787ae0e2c1f243d7848a0f740d883d70ddd0f963a982190de10f761cb89f707ba08f434c41ef9506102c2df41ed83621bc20ccc397048a06c40b3801500ea1ea40cc825f00c21c340f681ef131d0f7e26d814d00ba263a1eac14d0e4d09ee13d825e8703043c34e4307870215bc52c42cb88fa11fc16542ff80f60bfa14dc3c905350b7e19784110841074611d84d703a2158c2c342db8a1a177a06fc4e7120102d61d180b481b70b6c06f80db105d0b6e42680d9111908de12a828084531814282413b827617d20e2c2110fb104e62348138834f058c099c5ef0265068e26a81a308c5063611b81c5034d060e2b2857b04bd025e079897b0ae22614268809682a70924536411984220562015c0a50055045e08b81190ae1013602686ad030615fc3528153045214441d2818d06c60efc04483050d2a1aa435380070d360e841698a2905b508a60a9850f074a0efc1b1832682a71a940a98061031a15fc1cd86a90d2a1a9c34d80f304aa061e1698481030d054e2878aaf0aee0b7c0a9845f04e605cc403848904510b7e55785770802143c237844702a608a611486ae80b7120402d4187871e135419781870a1108a627083e512de135416f41838d4208a4356804d0d4a060c1d3850b059a28d41df836f09c627bc1aa85f283071aa41c782490a160b340e384fd09f6267402884c50a9e01841d283bf146a000c02c84b103060222177c16703621d0a16fc4d70f450aee0b381b103e30e8c0f842298d4a1a8402686ad05be1abc17782bb0892096c21780910f220c1c3c5847700ea17cc1e2822900c10aee17781b5048a066c34f4229868a1364270892e8337082c4c985fd0b0617e42ac85f70ada135c4b68229044e066c15d81fa860f1e44124829385a611dc14942ef8d421a941778694817b02f42f8896885df1abc3538a3f0bea164412382d3074603cc177806106c6022416d86a885df079435442df8d4a1abc35081e70d32115c1f986a685b70e3c169830705bd07961c781e485030e3c30641f1890201ec00a41bd8422097a02dc07b0379013602d86ad009a06342bf81f10d29016e356804d059a016a13dc57912f6078435341f18d36044c353405b8d5a07c402d423182de01ca0f8c6a10d320cf434a823d03e215e4523869e83e325ec4c284d70d3d0796197828080b71ab4026869b0d42016c1d3850b09fa09ec5698a3504fe214c17780670d4612c400181e480b71a640d8869500b61a9a0d6c4530b0d0136356804d02d206b43ca850f133e0f7c3ba41ad82d2143c235404d809a07c43c381ad0f2a1e9c10c87ae835b07c43d3833d0eea06b44bd83fe835b15e40d641f1846207c43c1878d08f206cc22688b483e308c416d878f0f0a06dc11e84730af2059c23c81f10f390b6e11882db0f0211e40da855285b708c40db845705b610e2118c6a1067a08c434c8249090e2ab42bc897b0bb22612118c769090e1dc20f3c1b70d31013635786a503ce0ef402681c70d52018411883630d4506260c484fe809b013434f41e789fa117c27d843b03ce01b420d83d505ae201c0518363077227b2235c09107ca23a221dc8dd06161a9a20dc8b9083623a424b88e3083e235220dc41b064e238c24e88dc83cf13f422f84fb01fa079a21cc78d07e61e42217c69b036a1a821ffc5250f490f9623c842e87bf044c3d743dd842a14d21ecc5fb0b3e070c1d74191886212bc0c841f3829a02cc0f943c3890228c21d9c0b301621ae21c1c2130e1d0d2e1c68302862f13542d24195862e0ebc2df856b032a1cca184c4770e650bf6004891683e7136c1a541cb8e5a137437d419585a611dc17e400589c20012004c0090d4a00240ca82150072043c0f9823d0fc6072c40641f3821e2b0c2bc897b0aba1c8a0e5c38b0fcd06560ca80090e6106560ca8009061106560bd80090d7e0954004838303861d441da85bf12f626e43a440c3847a08ec37240098186021400440c383961a5406181cb00721a643578457032a1a9a061c0c307b200220d6c78708d61cb2061c1cb018606b42df897b130a0e3421c826b058506b61cc838d035a0eca061c1cb070600e41e1825507320e341d989650d32113411e80c30d3d072e0f981cb07d6042c01c86b308ae0c5c1cb838d075e17042c885b90d81072e0e583dd071a2a4a1eec1f3075a0ffc2df8039001225ec43f847104ae)) (q (ReplayFast.packedGroup 6 0x4340cf417980f203ea0b7c07900aa1bb20a9c48b0ddd03ee07f86e4817701e400a86b280f301e407d838d01fe02ec08681530b02167c245871482a7043411e8a470e1901e603c80fb002a03fc35b834b14a501e600a80fb00f21b0c0a7c11907c504961cb83fa82330e341898285022e17041d7837d06f60d0208bc591088a0b5207dc0fb00aa2a3407f80bb0e2503ee02a80150d7d025e1168096817708f4123810d02dd025e1218aa480f3018400a839700aa03fc5468317021a1adc03bc5750d85015603b8055072e01e42df897b0aba1c7a03cc4030e6901de03b8055002a1acc3788399048e100c07f819f0dc901de08c823d00aa03fc0a7834500ee01e4326875280f317242c1858b113501de06b80ff00ee01e404b857880f30e6407f840300f1025e0a983b480ef08f42df85c30b9209dc2c1807700f3294c38b40778732091c4bf80fb12f6141c17d8a9b01e608f408b807700f2099c44d8295071615841998331017614c415e82cb050e0494529809709d213ac0bc83f6829f01842a685bf0c12063208cc055002a03fc1cb86b714a616042cf84030d85015600a80550dd20434359407b86ce018202ac1bd01fe06a4387823f0e66046400a83ad08ca04cc39a826909fe02841c584c7100e07fc12a854f00c2073c53c8055011e1bf4248816700f612040f8814f10e1015602a813d02b61c7c10089a4839f15a42cf830d07c506a60d481bd802a03fc08686b7021a1b0c26383ff0d71046608c81bd0e761ccc39a8311073214ec4f941bd823206a600a86ba8233005408686c3071603fc36486b7047a04141cb83af0422131c2e085c90aca160c0e9822b0231054e4bf897b04f903e612881b302a603e417f416f8732189a0a9c39503ad054610381bf02a104ee11d8152802b00540b781a909c61ea4030801909c21bc43a58705082a1c9c09d81bd053e136c415850d0ebd06f637881cf0e0906a60b78019002a0e5c37887530e0a07842fe858303b601840d483110ebe2a9c0de873483b726240e7c73503021c9a0d4c1e10bf6167c1d78379027505be07f801d8516096c050807302de08e426183230039005600a84e30f5201841488019071606a420a814d087a141a05fc44b090211dc3854015851603fc09980a103fe073c03089890f5201d401d8031017e0e5c37e86e90e66059c24080150da624140ad85bb130502fe0e78061014207fc3d4803d075201bc05f828b00320e5c1c580ff03b60ebc182827108ca260c1178367132e01fa138c3670929076e1c585bf0b8225ec2228a9b099e0d84196833e839f076c1458019071609c455381cf02ea0f720d4c1a90be9073e1cb838b039d09c60ba86fc83b70a2c00c83970ae9073e0c183ae8353111456b41838b322b5a0c0c167036208ec101818304be19842bd84c51386060427f4171898e05c20cec3e50e6906365258716831717040c583ae82a7080c0a9417584a6183209dc72702760f520b8c20714b104e6263820703450476354810b0d8503fe09c80a501460bf4043c1c9043629cc08e811f010e0e44006806101fe02a40b886a10e3e287439a4171821e0f5c354413982720294208414589ae13ca09cc0a50146072410d89fd1509041e23b817481fb13f422c845a81470294002407f85ee0e1421440698aba1b42002c069000a119a034c2fd020e01a403f80a3130613140a2818d0492072410d84c9027204540b880fd023e06741c583ff0f41067614c8141075a155429b896700ea02a42678371059e01120c6c3ff0ed9051655386a080ff067448c818d03520e2c10a891904aa0e643f2823d113626bc0a2807f102506a61cc891904aa09e411e86e6831b063438f419d81460634034819d07161f1c4c184c507fe1f0a0cec39700d2028c1d885c30a36260c26282ec831b2a9c034c06905f904e61e483cb027101a61d6837100d2144c48b806f02520a5c46a406980d2041e002806080d3072410d818d13fa072410d8257014601a40ce81a5035101a60518a0f00ae072410d82571442041c50a82f50b7a076c03483df115e20dc0fb88d9118622cc30881cf0a9106360e4821b04ae09c40e4821b13fa0632176c4390d7106360e4821b04ae0fe427f8469031a101408382ed00060f7c46643f989ee28540e48a21043504be545812e87bf28343704005868a0012179c3b507f21d7a051c3030145041e1798a148147072410d80610012021e12d80a3010e01bc08343d787be1a7a10dc21b06070d1448b421b80c20294181800904360e04553803906ee042c35786990366059c0f886a686ef0e641eb83770716109c3a9847b0622180a1ebc251114201ec2258ae08607029410d838100320c0c553800886071b0c1c582258d820e5c31083110d91086e0308019089a086c1c080a500720f5a10dc21b07020c0c1c582248607044c40c422584a2101a10dc3810032113411287d507161f4410d8408844b11340528457044a0e2c3614225807229ec181822488af1f1c1c5825308ae11344f5445789021f12226c0a514e5109e0898824844b091429c8225042a1da2082c1050d910fe6188875287031be4052801907f21ad41cc83810f26100c2df897b084e135c3c543818d6a0e641c0844788061c121c0c6b50b7e25fc328844d07161faa0ccc38d03dd00660cc801907021be44d986fc87bb) (ReplayFast.packedGroup 6 0x21434d4019800a001c087801504ba005c03081cf010e1a7434f8203007209ec34c4017860600560038055007201842ce80550072001c12e8071151a01841c983ad0bea17ec222859f075e0f4451281d4801306d422e4007800e0eb40048357154e01540e7836c80130e5c00a8009010a018400b86a101f201c44c180870dd2131438784d5042608fc0f185e10bc625ec2b285cb0a09005e17080548013001435d873514e6095400440158dfa005c00c807900c200540e740798dfa005c00c871f0c2e053435085f5030a111439a8a8d15ad005e12980050e6a29cc004c38b00aa00e4144843b00c1001e003801702f6002448b4017801203fc00b86b70d72001404d829c802f002400283eb002e018401c80a3007203fc002810b0d3a06f411f869f01e6095c1cb807910ca0594136823913ae0b8c09040a381fe0e5c05186b70d6a1a5435c86b309ba08140df823f0aa217d422a85650c5e13fa051c0ff072e0014079810b037a1a7434d869f047e18fa04dc4c7023901e65428004802f0024002834501fe005c085869d0d3e28140a840178d6e1a5430b86b8801301540508185014a002412b816b06ea08e2004c05500720184546839707b205340e54007800a0e5c0038a730d4203e4038806f0dd2002403083a9010a032c08086fd120a01d422181768013001c35080f9010e1c3c30b871e800f1cec1cb805500e22a340ca8730800b001c1248397000a03e403880090232030c1f98716800f001c00480050232035c1d6840b0e1d001e00280f9000e01c400481190d6e01e438780c307da1c32004c009000a0c042c0859f076a0c1400b80f9072e15f428d820f047626bc23884650efe064425c4017800a0e5c00483010b02167c201857912f61d7c51f87528013002400b807982a6001200bc009000a001c0bd80d7122d001e1cb800708060bca003c5bf12f6001c1c5875f0d8614bc3a940078b7e25ec2ae872d000e2a4a004c009000a03e400ac983098a0a7438f40098e761c7c39a824f07160c244f5400784d61c92002c009000e001402a81a900f2001c02a81a905c201c400a85bf151a0dfa00ac97f12f60052004c09b002e06a403086a90d4e00240bd838b154e1a5413586ae802f0e5c05186a90c120cbc26a80168147001c02a807985c201e204dc09b03521a84354823b04220e2c092409b8392044c0bf86090b7e25ec4bf800700aa0b8400a40798136061435480790d29026e5468a830b7e25ec04d8055093e1a5204dc00704ae05ac04d40158b3a074a003c0a301920e5c0518015000e006407d83010b02167c22340fb802a1bf2051c0a3068a005409540a3802a06a434d4015802a028c064c0c9000d028e00a800700320e5c051846701f6100c0ce40fb8b7e17244bd858303c20c0439940c981ae00640e48448814707240c1817e802b001c064801502f6018200ac0c9002a06143538aa703c212a45504015800e032412980fb06ae005405140fb875a024419481c308362362064c0070192119c08240c9800e032407d81048227292c3504105802a1a6435082190d4d03ee003801903920a24262818c81930e5c0038019019202441cb800700320eb40eb8329038608ec0ee818f0eb103260c286a103161aba003c0070d6a001c064815d0d2a03ec23386b30d8208640a986ba81f7001c0ae869501f61adc12980c90226054c3598a8102090576003825300aa044e23381ef071a01c435f40a381f20664352400782ce032455380a308ca13fc26281db00aa09541cc800702260e04382869b0dfa08ec1f940078192059c23284ff154e028c26281db00aa1d4c12a83990716100c45085bf0b9225fc2c1815d000e09d438a41db88ce06360c6817f8e2e292c39a4167839e018412a8a8d03dd04160b3825308c6084c0f785f503460de40bf40c9872e032436486b50a5617ec2cf8105076903261bb870b049603220ebc73b0e62103437e41d393361aea0c6c38b031a182204ec09d014d073e004803900a905760ae86ba837b015434c41a988ce0152002c0050d39067e3a4864b0e45060e1c984030716060a0c6c5991345062e11d81dc830b01c402a4087810e00120bcc213068d05c61cd81f282a7035c229414f87360d6208cc0d7000903ee0e4821a81f3035c17e405580aa1bc402a80fb098e0a7437340698aae1b6a02ac0ff00d21c5c00a86c300aa08fc1cc80f30db6221c382816710ca1c9a03cc5ff0c1101a602a81f501fe01540348015023203e403c807a81f30e2c38e814f070203e438a414f910e1b3a08cc38b0d62221c11286b480d301541c5801500d2022436a8557110e1d1c1f086fe80d3015400a80ff023201a42ab8aa70dad01a61c5814f02a612541cc838b075e16fc2e1897b0a3601a417c872c80d310cc1a382070396221c03441538e3a0c6417c870c829f0e2c36486b1110e1ad41cb83e10756022203cc38b15ae15342d0405582a605e403c8055102e053c07f839706ce0ec42e084450e1e1cd439784c70c29054e0a7807900aa205c00a8153076216fc4bd806101fe127c0a983b10b86146c03087bf0f8e05c43e0417980aa01e4398414f80aa01e400a873101fe05e40a7873482f31cd4398838d00c2054c3878ad7088a062a0b7c4c7040e0c1a0a9c39307321f2205dc2ab030901e60b780bb021a01e40bc8153048e))) (q (q (ReplayFast.packedGroup 6 0xc63af8031065e002439681710d5d00c605e80bb0d9200c42bf873a806302ec36480610062029e2f580ca806302f403080bb0d9204341d3810101ca1cb435780bb0d9202f41d3810100c601d426b833d0e1603d412e875913fe02fc400808d073e0bbc0f080a7006200ec37b85f701b6146c11084f308622752072c0bd01761b24396806309ae0cf400089b701ca08ec38e8129007a02fc46840e58e5a135c07a80e4821b0d9405e410b898a209a072c0e5073e1d6207ac20b0e59039612481ac817702f405d86af01c300241b28060817703d4132872c815b131c1078109048e08ec1d18a53032e03842bd857d04c2039426980ad0aca146c00f81d902f20fd405d410582620c9a07ac71d014a1abc07a89190e5903d638e80f50212041207ac0bd0e762abc39d80f50586261207ac0f5098a17d42fb84450a66146c3af872d09ae02f438e80a50d5e0d8c057820d03261d1c27882ab01c503d605e850f09c2243403084d50e3a03d445280a501a1041605286ae81ff091404340fb89aa053c02e850081f308544ca40f392f614bc04b40ef800e042404740ed80aa037405180ef018201a4061888701d903be02a80ef014203740518639018503be02a80c301ba028c01680ed811e032412640dd82f60372074c08f0186185c02a40dd80c200242bf836c809b0294002c0050099032600284ac8187001439540c1800a1c2205ec0050ec902a6002831a8147001436340a1800a1bd204bc0050ead023e00286ac80ff00240304033808200cc1684079814a007203bc3b70881013e01e89108057002403084e30f510076004806106ca0072013c9b90bfa160c0ac401d81da00740dc807b14ba009c27d84fd100e031425880ef011d009e00e802709fe12bc2894027803a01ec40380c5096a06e426684bf087e13dc2628a5d014200b4099800900c203bc074815b0056138c3d48026805707fc021807e804f00143ff804f0181007607780ed005a007427d880700f607ac015877f133a0c944e88077004e01e203bc005108e1d12015c00503d600ac09880c2803b0014050802d026600240308077003a1ea404d85130ffe138c4c181ff045e00c405e407781da0024030802d00f607ac0d380a3012e211c1ad8a7900ee000204bc0050fbd01ee004807a809f0014054871b0dea1b1c39580f30746025c02781d08187009c3a240c1800a1f2c06e8808817b058c03b8924815300143f0408f811e001449b8941109e0aa43a240a3800a07143ee409b800a1ce437a81b10e1102560028744811f00143ff4079800a20541088804805b005c01680ef144100b6004806106ca00b203bc0050fb500b600b835700e200240308367065626240478091000a1c243a787650d8e194c3ab401982da025200bc00900c20d940028007002e01c4004806101820b8438d86c7047608443ab83a103aa131400c8483024607443954019800a1d5c1d082470e9e144c3b2832906160a4c23b889d01ee26ba00bc0050e361c2439c875d098e1d5c0f085f50aca19843954009814a002400c802d00f2006403b807105e2005c38e80c30dca06dc4ca820b0e1901de03c8019002e0da403b4079802e1c3a03bc7130e221c5c1248285071e02f200bc01700120064016c0a104ae143c55785bb04dd005e03b8079001200b400b4079873a01dc1088a4900f101de03b801880f315d4393407780121c7c103833d14921aea00cc0050e360064004888700d3001436f405189aa0954413402d85c2007200ac4fb09fa201c0288014803300141cd80188013002405286f9005a01a42bf80a500121adc386864b0e2900b603c800900d201dc12280a50e1a00b438e8087836a066a03cc0a500121c3a03bc069014a002435b870f01e60e741288717093e17d422280770dca0aec38a407780e20b34389871d03ca0e3c0d781b5017a0b741e040698012029402a4065800a1d7202ac0050e3500e627185f2805b0e9c28582cd04fe13ec2e884fc802b13040884009800a002400a87090afe1c1457286fc802b0024016801505e20b342718348802b01540388039002a00b202ac039068a138426a8091073602fc4148055032e1d2a02ac39b048a015409d81b50ebe061c3ac405585021c9a00ac0090afe005201cc009005a15fc38f81390e6900b60028009073600b400cc0190e7100b6002825307361d743ab848109aa131c28485f50bee17e422289c10ab2268c0a7838f01521d3c5328071154e01d437a802d0ec9005e1cd8076802b241422e40098012005435a839d002d002601c8009002a072428582cd09f613f40288401099a13041c8845d0aea07b201cc005002a1b1c1ce8019800a15d43ae4009802a00241cd80178aea1c12004c015073601dc004839d0aea1d7a00ac015002e2a9c00c86b5073603cc38087030e0a1bec169838f05bd00662ab86b101e6143427d81df09fa019411c82410aae2a9c1cd819f00d2061c36c4017802a006400b800500721ef43fd816f0fdd00e600280710d8e03cc002839b0eba1d9437a852b047e06cc26385f5079e05f40d14017802a005c00cc50f155e02842dd8272802f00143ae8709002e1d3a00ac01500320bc4003401980e2241404786bb01221bf439980bf10cd005e1c78174802b1cd435d82370e61001e39c8005802a0014003810f021a1a5400b80610032) (ReplayFast.packedGroup 6 0x1c03a86e900121b94378832f011a01f4373825704b21b8c35984210d96270410b85f70b8e264c018408d8a1e001a03ec0090dca226437381710d3101d6373825d00f21a6450f86f080a301e434c400980a2002434c4051842601bc003857f00a21aca037c343000d01b60328007063e016c01580e680cb0b34003405b81c2001a02bc25505a6016a016c0a5005901060dc890e805702f40034025814a001401281090da5009600886b0802f1314018850b09f5004600380dd00f2005c03883a705b2037402b806f0022055c119806d023e01f4020827f0442009403289e305d627941b1833b09822a62012c6cd046602e403a85f3007a0154505812f140e009427b892307de00aa03ac0cb140e01d2020c01700e201b408f80dd00de055c36683bd011a17cc020892a811b005c038806f00da047c1de80dd02ae1b3401e892a80db005c037815710ee17cc1b5808c8057248448d891f0b26210200bc0dd00da005c015406d800e01b401c80730bd6034a073c01300e5015e07380570be501b6036800680eb1384077892480db01c406e8017000a1b4403680110dae09040768061019617cc03a86d905260b3401840ed943e1b6a075c3bd000d038e41980c71071037e07180df0192031c42540e392662124010893e81bf2114061893481af032446240d58746082c25e404f809e20da00ec01d000d020621780308033046c00c40638642001a01fc067007d013e46b80211185010e41a88cf0042230201fc2e905ad00ce0318a23010a0232012c02501da001a012c8f703ee037c41e800701c623ec01288a7010203541b183690566013c47a886d0b120b6400280d9110a00cc488402581be20f406a800706c6038c47d803f10da009447b82b311ea0fa400f82a3107a035407188fb11de104c025403f81be20f406a800706c60da40fb80e311f6035c47788f705660fc401f88f5110a007c02182d901d5035e06f883d0052038c47d841301aa23dc15988f507d2007c025c0d70096175a06fc0d5058223da021c10b000900fe207841311fa23bc01f81a50085035607188fb01be03540fb80c301e1035647b80d501e623d417280030536113a079c0df01c623ec01080f1907a23dc07880f281ab037c06a883d01e2038c47d88f701e721e447940d581c623ec01080c311ee23d40fb82c511fe038c47d84e701a9037e47b80f501be038c079815f107a1a5c085c0d9114d037e06f80ed06e1037e07188fb03ee031c47a88f7059221e406f88fe81eb012444240f3939a23da071c0e311ed03b61de890281d30c2c01840e381c607dc15f897701d1035606a890081d320f406482c711e9038e07184b51205038e20f841d110a0afc09b88f501aa2734535890111de20f400f8419114d02e60a380b90286015206dc007074a018400486a10e6a001c1d2806109aa0e9c35d8391016206ec4d040d7854a10d2054c2a5015100861558020819f0c3c01040c985520082063c2a70041030e156802081031774040407d801a01f2013c249004d03060b58230816f01c40024093863a001a043c38f022d007600280870d3e018426d80dd0d2a053405b85f713820072021c04300c6052c04940af842a0e0a047c02100a6088c02f808e815b10cc01040a3862a0082050c3a7000d026e242843710c1025e18f8006811f24e42d9893080d3031c09a406593ca07a202ac2d101b60082023c285004100761a7837b0699001e061801d0136011c0528493011e001c10480f5049e135c289810b09f5011e061824f0136007406e80a50146023c06480af041a26142fa85f7138614cc2b6851b03f6089c21c84f301c613140348431008e13fc4fe82a108aa03042ea80a0803b026c03280ed000e015400e808f041e08ec124809704c606d4060808501d2018204bc0ed012e001a032c05501da001c00e808f041e08ec0518abf113615e407980ed000e019402a801d011e02b405140978af225ec04b40958736218a028c39d00a10226127810e810f0e94017c50f02620ad2010c0950042143c017872e804300bc010808901ba1cba010c02f0e5e13ec13981730e4208bc010402f810e0254017823d00620b34375402f819e00bc08840cf812a0bc40438746805f09240178095067a1c8406b8a4709ae15e4000897b0a06043417880ce821b0cf408683a709c601cc2f9806706bd03be26a8060810f021c03886eb005e03ba043c0950e4209240178111067a26f4043848d0fe1044635e8721005e097448c8079000900be0448095067a0974017807906dd00be0448095005e029c2f9402f80ea044437f873f005e1baa088c2490e42022404a86ff010e0b343a3410f841a135c21c88270bc60dcc50d410d859a033a080c1cd00c103be243873e802f029400b407d823e01f206bc4e107ce000204bca3f012d026e04d803101ae023c16d80ec81af026c03c808e813700c406b80ef0146001c0618243041203d404d80c9104e161c26285fd0512160c15b80a08137001c04d84c50186090c10480c9104e03d61cf8096813713ec27f828913061294533809a81df00c428680d7133e028a06bc0ef01ae07e407640ef81ea035e06180d701de246207ac50d0061020604088fa813b02741c440e5878e14ba06dc0db128a186c32340db928a251c1548856817b143c0fc40bb84ba01e202ec05d0c39)) (q (ReplayFast.packedGroup 6 0x86504801900ee0284018801f0d4e2814072401f8212036a00cc07700c2028406d86950492085404a84c500ea13ea00ac07502e60872007c00f002a0062007c05b01a20234007400b80a6002a00ec2d303f9006602d801c801f006444e8003003e024c007889f0156225a007c89700b6006444e8037001d007e00f8019113a0ae444b401f8032001c44e4019912e008400c801f016e224a010c019003e224c44f80c31062225c16488791146139c4524019803e0064449401f803e008400f80c9112e25dc418401f803e227c24e888a803f0c14063801f0582225a00fc305018e227c4188023003e0b6450085730151008e418801f01920a0c18280530196124c010889f00aa0fa41518889082600a40254021857e225a00cc2b3112d003e41882b902aa0084449400b8032037403b802300b6002c07581eb011e003c02a8041014e033401280810179009605f80d910b1008e1ae80a48033041403e401587660182008c0ef125d003e06280ab009d00364b080eb12dd001e1938003800e000c06e806300b6025c00280eb015e003c06e800d00f1003e003800301ba018c02d8097000a02bc075800e801b0124006400f81ba028402d800f014a003610e893c800f000c050809700c6016c1b78085001a271403c8007046a00cc01d80030022016c031800b010612c44ea400d878a0142005c5cf156e01e2001c0151486002c00a800313de019c094800c8007002c02d806306de000c03780eb0056008c00a8097071202741a984fd01fa12c404d80250085000e03189d100060f4c01f400b802a018c02d800b139a00f432c836f00060d4414c86310089002e0118015006a002c04b8019070e241c16b852707a6011603780eb00c6016c05c84b68033002c037809700c6016c1c4809d06de0d5419a8073008a04b40a08115003100d6005806f0056008c02d809700c6022c01a84ab00d6010c04e84e313aa009201ac06f01d6005404b806300b600d41c4809d06de0d4c19a84e3025a006404d8221140e24f201ac00b00de025c03182d707a60f6c1c389ad00b6137c501402b812e018c14740238046129c02d806300be005404b88530182020c0064023802a016c0318ab7035600d402c401580b6025c0028305002e02d400a806d02121bf402b8732802b1ad404b86c100b6001400a86bb03c217f42c1821504be019200ac6c100b60014011802b04e61adc10086b9037e0f0c0308077002902d604b801700b6001403180b50d6a1b0406786bb004600ac13986b70402120435c81bf0786018403b821f07120a3c3618631008e231a067c0b50d821ad410c806580ca1aca05ac097002e018c182802d051a02240238705016a1d4a062c0c51199032e065805b000a013402980610ea6287c39240cb81d2005a01cc0390d4d013e02780cb01c5031e44e80c7113d033644a882d01922242045c03b0115032e02780c301ad02f605e8928818b23040648834817b249c0648842817303140058389012e0b5c22889ef079610fc041836a816f0ff452889d88157107c06240a580f2040c01e81c104b616c40014039819e00c2003c039000d00be017800681470bc4003409f856a001a04cc2b1000d023e19e800681130abc003407d84fe001a03cc5f3000d01de1d2800680eb0eec003406f8772001a029c363000d00b6285800680471444003401b877e001a006c007004600b403782230562003400d8a2d00ea0524029842b005a01c403e8004803700b41b5400d805a0dac00d802300ea003419b80990292001c1d2842b085a0d82011c065000e01d409f813d00de00b41588023043a01e403b801b066e027c19c84e500f901de00382b100de01e40168075043a04fc09e808909c20f344ad836314ba01640628055077a01da044c02d043a008c066800700fa0e941b0836300b2105a03ec08900c101e601680b680ef008c49e407580ea01dc003802d06c60dac02c4077800e00b4037821d004601c400282b100ed01d6003802d00de08740118071000a0ac403a807780c20344270808880eb001c03c802d00de08740118071059a0e941b180ab038e01dc0478441077a01d410f8877024e0d8203bc00706c600b4037821d059a05840ad8077100e062203cc071038e001c03c82b100fa107c21282b9147606aa044c4d50766223a03ec00700f200b41b1836b139101e6003802d00de08740118071059a071c03e80c500f101f600381c7005a087401182cd083e01e619380de80eb001c03a83bd051e037a03ac80709f50136026801680df05a4003405193de0d52026c0a30061005e0288713002e00ac398401780a21c4c0528005009a005c35f89190e4501360288713002e1afc084804c80a3005c35f805b000a09943914017802e037439840178e46005c389800700a20cf43804017809a001c3a58723067a1c0404480ff002d014600380ff030200c416686ec802701bc028806f0dd2004c0038079021201d4359407980f21acc48c86e680f301bc3748013000e01d62858031067a1b8c07f86e6802701bc37480790d3200240308013000e0d8c10a80070b6e04c427d8a450de21bb40238173126d004e27d84fd080201bc0038079001201841d284cd0342130403a82e700260b5a03ac5b7000d01be0378803000d01be37384d704b21acc1d1824100561b9403782288013) (q (ReplayFast.packedGroup 4 0x32008c0b3003100360068009000a004400d801300c1006e02980030012001410a8017009a011c04385e300421ae2009c32f02e21ae2008c009000a04240808003001200140848017038e014c02680470112230a006c0110026026400580ef09c2000c00480cb017e02440064011800600240028215006206dc11e899500160182004c003003e00c40048071002606dc005808f017e024427080108017000c00540098006006c0048031015a007c02d802300721a9c083807103cd008e001801b0062007c00a810900e2004c24387248037000c018801f00b61a543608215004e01c4009400980a6018402d801f00e20024001823d006206dc011869500361a7a011c003047a00c40db80f8803f007c06e80228043000c01080308047016c001871f004a00c439989910bee146c001871f004600c2012c07b00a61a840308a1f0e69008e0348021815a051200fc00100b6007c01786ba803f000c0008031005e1a8438f8735143e007c03080530159007e10684228037093c06a401980ba16aa00ac1091231000e0008003005a006a000c00100ee0284007400180ee01fc00080150146001200ac019002a01dc03080a101620344270806909aa223a000c01900ee0184010807709c2018426a8001003201dc0308031003e03dc35380fb0d51) (ReplayFast.packedGroup 2 0x8053000603740074001800200240018007013d000e0018009002e00c4002873308ee0e7c00585f90a3a0072005c003000a00c44c8871e800b00140068726800b00340088061001202ec002801500161b0a008c00901760044002400d8176))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18255 : (runProg 6 (evenMask 217) (s18255,get4 s18255 0) p18255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h35 h44 h60 h63 h64 h72 h78 h80 h88 h91 h103 h106 h108 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s18255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5603,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1413,(R u113 Z2553 113),(R (R Z3975 u8 8) u72 72)⟩,⟨⟨(R Z324 u8 8),(R Z7169 u64 64),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u113 (R u65 Z1705 65) 113),(R u63 Z2807 63),(R Z4595 u106 106)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z7510 u88 88),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z2001,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4817 u8 8) u72 72)⟩,⟨(R Z1119 u6 6),(R u45 Z2306 45),Z3618,Z4952⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5792 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1464 u91 91) u124 124),(R u113 Z2605 113),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z7390,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,Z1815,(R Z2865 u64 64),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7635 u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2073,Z3351,(R (R (R Z4839 u8 8) u72 72) u91 91)⟩,⟨Z1191,(R u45 Z2397 45),Z3707,(R (R Z4995 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6818 u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1553,(R Z2679 u124 124),(R (R Z4034 u8 8) u72 72)⟩,⟨⟨Z542,(R (R Z7444 u35 35) u80 80),Z542,Z542⟩,(R u108 Z1853 108),(R u113 Z2927 113),(R (R (R Z4776 u8 8) u72 72) u103 103)⟩,⟨⟨Z981,(R Z7711 u64 64),Z981,Z981⟩,(R (R Z2160 u10 10) u44 44),Z3488,(R (R (R Z4861 u8 8) u72 72) u106 106)⟩,⟨Z1278,(R u49 Z2490 49),Z3759,(R Z5247 u91 91)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6873 u64 64),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1623,(R u126 Z2771 126),Z4232⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z7477 u80 80),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R Z1946 u6 6),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z4795 u8 8) u20 20) u72 72)⟩,⟨⟨(R Z1040 u88 88),Z7813,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2241,Z3555,(R (R Z4889 u8 8) u72 72)⟩,⟨(R u74 Z1347 74),(R u113 Z2518 113),Z3858,Z5438⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5658 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1419,(R u113 Z2557 113),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R Z347 u72 72),(R Z7331 u64 64),(R Z347 u72 72),(R Z347 u72 72)⟩,Z1735,(R Z2835 u127 127),(R Z4627 u103 103)⟩,⟨⟨Z783,(R Z7531 u35 35),Z783,Z783⟩,Z2032,(R u63 (R Z3237 u61 61) 63),(R (R Z4821 u8 8) u72 72)⟩,⟨(R u70 Z1140 70),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3633,Z4966⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6693,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u29 Z1470 29),(R u113 Z2615 113),(R (R Z4015 u8 8) u72 72)⟩,⟨⟨Z512,(R Z7400 u80 80),Z512,Z512⟩,Z1831,Z2871,(R (R (R Z4744 u8 8) u72 72) u106 106)⟩,⟨⟨(R Z907 u20 20),(R (R Z7652 u35 35) u88 88),(R Z907 u20 20),(R Z907 u20 20)⟩,(R (R Z2080 u72 72) u103 103),Z3359,(R (R (R Z4843 u8 8) u72 72) u91 91)⟩,⟨(R Z1196 u88 88),(R u109 Z2421 109),Z3713,Z5017⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z6831,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,(R u63 (R u29 Z1557 29) 63),(R u113 Z2713 113),Z4099⟩,⟨⟨Z551,(R Z7451 u80 80),Z551,Z551⟩,(R u108 Z1859 108),(R u126 Z2979 126),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R Z986 u91 91),(R Z7739 u35 35),(R Z986 u91 91),(R Z986 u91 91)⟩,(R (R Z2211 u35 35) u44 44),Z3500,(R (R (R Z4868 u8 8) u72 72) u103 103)⟩,⟨Z1307,(R u113 Z2506 113),Z3764,Z5262⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7073 u35 35) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1631 u64 64),(R u126 Z2777 126),(R Z4424 u91 91)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R (R Z7485 u64 64) u80 80),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,(R u70 Z1954 70),(R u60 Z3056 60),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z1065,Z7844,Z1065,Z1065⟩,(R u108 Z2286 108),Z3569,Z4922⟩,⟨(R Z1355 u94 94),(R u49 Z2525 49),Z3864,(R Z5523 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5672 u91 91) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u60 Z1426 60),(R u49 Z2577 49),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z7353 u35 35),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,(R Z1761 u66 66),(R (R Z2839 u103 103) u127 127),(R Z4655 u106 106)⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z7543,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,Z2038,Z3310,(R (R Z4828 u8 8) u72 72)⟩,⟨Z1155,Z2382,Z3672,(R Z4971 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6778 u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R u29 Z1483 29) u61 61),Z2628,(R (R (R Z4022 u8 8) u72 72) u106 106)⟩,⟨⟨Z519,(R Z7421 u80 80),Z519,Z519⟩,Z1845,Z2878,(R (R (R Z4768 u8 8) u20 20) u72 72)⟩,⟨⟨(R Z933 u66 66),(R Z7688 u35 35),(R Z933 u66 66),(R Z933 u66 66)⟩,(R u45 Z2089 45),Z3424,(R (R Z4850 u8 8) u72 72)⟩,⟨Z1203,(R (R Z2458 u44 44) u64 64),Z3719,Z5047⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z6839 u35 35),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,(R u29 Z1567 29),(R u113 Z2726 113),(R Z4208 u91 91)⟩,⟨⟨(R Z561 u91 91),(R (R Z7457 u35 35) u80 80),(R Z561 u91 91),(R Z561 u91 91)⟩,Z1867,(R u63 (R u60 Z3000 60) 63),(R (R (R (R Z4787 u8 8) u20 20) u72 72) u91 91)⟩,⟨⟨Z1019,Z7761,Z1019,Z1019⟩,(R u108 Z2217 108),Z3528,(R (R Z4872 u8 8) u72 72)⟩,⟨Z1329,(R u113 Z2510 113),Z3793,(R Z5286 u103 103)⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z7091,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,(R (R (R Z1656 u80 80) u88 88) u94 94),Z2787,(R (R Z4487 u91 91) u106 106)⟩,⟨⟨(R u108 Z611 108),Z7493,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u70 Z1963 70),(R u60 (R Z3076 u44 44) 60),(R (R (R Z4806 u8 8) u72 72) u106 106)⟩,⟨(R u93 Z1083 93),(R (R u108 (R Z2294 u106 106) 108) u124 124),Z3589,(R Z4929 u103 103)⟩,⟨Z1370,(R u49 Z2530 49),Z3880,(R Z5543 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5725 u103 103) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1451,(R u49 Z2590 49),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z7373,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1811,Z2850,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7559,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2047,Z3325,(R (R Z4832 u8 8) u72 72)⟩,⟨Z1170,(R u45 Z2386 45),Z3680,Z4980⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6787 u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z2673,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z534,(R (R (R Z7433 u64 64) u80 80) u88 88),Z534,Z534⟩,(R u108 Z1849 108),(R Z2889 u88 88),(R (R (R Z4772 u8 8) u72 72) u91 91)⟩,⟨⟨(R Z959 u20 20),(R Z7697 u35 35),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 Z2128 109),Z3463,(R (R Z4854 u8 8) u72 72)⟩,⟨(R (R Z1224 u8 8) u20 20),(R u108 Z2466 108),Z3737,Z5226⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R Z6852 u35 35),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,(R u93 Z1582 93),(R u126 Z2762 126),(R Z4224 u103 103)⟩,⟨⟨Z570,(R Z7464 u80 80),Z570,Z570⟩,Z1924,(R u60 Z3009 60),(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103)⟩,⟨⟨Z1035,(R (R Z7786 u35 35) u64 64),Z1035,Z1035⟩,(R u108 Z2222 108),Z3540,(R (R (R Z4879 u8 8) u72 72) u103 103)⟩,⟨(R Z1333 u10 10),(R u113 Z2514 113),Z3800,(R Z5347 u20 20)⟩⟩,⟨⟨⟨Z318,Z7147,Z318,Z318⟩,(R u49 (R u1 Z1679 1) 49),(R u63 Z2796 63),(R Z4527 u106 106)⟩,⟨⟨Z747,(R Z7504 u88 88),Z747,Z747⟩,Z1987,(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z4813 u8 8) u72 72)⟩,⟨Z1099,(R u45 Z2301 45),Z3614,(R Z4939 u20 20)⟩,⟨Z1382,(R u113 Z2549 113),Z3884,Z5555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5611,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1414,(R u113 Z2554 113),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R Z325 u8 8),(R Z7305 u80 80),(R Z325 u8 8),(R Z325 u8 8)⟩,Z1712,Z2817,Z4599⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z7511 u64 64) u88 88),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R Z2003 u35 35),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z4818 u8 8) u72 72) u103 103)⟩,⟨(R Z1120 u6 6),(R (R u45 Z2312 45) u61 61),Z3619,Z4955⟩⟩,⟨⟨⟨Z88,(R Z5798 u106 106),Z88,Z88⟩,(R Z1465 u124 124),(R u113 Z2612 113),(R (R Z4011 u8 8) u72 72)⟩,⟨⟨(R u78 (R u74 Z491 74) 78),(R Z7396 u64 64),(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,(R Z1817 u103 103),Z2867,(R (R Z4741 u8 8) u72 72)⟩,⟨⟨Z883,(R Z7638 u88 88),Z883,Z883⟩,(R Z2077 u103 103),Z3352,(R (R (R Z4840 u8 8) u72 72) u91 91)⟩,⟨Z1192,(R u63 (R u45 Z2398 45) 63),Z3708,(R Z4996 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6820 u35 35) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1554 29),(R Z2680 u124 124),(R (R Z4035 u8 8) u72 72)⟩,⟨⟨Z543,(R Z7445 u80 80),Z543,Z543⟩,Z1854,(R u113 Z2928 113),(R (R (R Z4777 u8 8) u72 72) u106 106)⟩,⟨⟨(R Z983 u91 91),Z7725,(R Z983 u91 91),(R Z983 u91 91)⟩,(R (R Z2162 u10 10) u44 44),Z3489,(R (R Z4862 u8 8) u72 72)⟩,⟨(R u93 Z1286 93),(R u49 Z2492 49),Z3760,(R (R Z5251 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z6876,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,(R Z1628 u64 64),Z2773,Z4239⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z7478 u64 64) u80 80),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,(R Z1948 u6 6),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R Z1041 u88 88),(R Z7817 u64 64),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u108 Z2273 108),Z3563,(R (R Z4890 u8 8) u72 72)⟩,⟨Z1348,(R u113 Z2519 113),Z3859,(R Z5445 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5666 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u60 Z1420 60),(R u113 Z2558 113),(R (R (R Z3986 u8 8) u20 20) u72 72)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z7342 u64 64) u88 88),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1736,(R Z2836 u103 103),(R Z4628 u103 103)⟩,⟨⟨Z784,Z7540,Z784,Z784⟩,Z2033,(R u126 Z3304 126),(R (R Z4822 u8 8) u72 72)⟩,⟨(R (R Z1143 u88 88) u94 94),(R u45 Z2330 45),Z3635,(R Z4967 u91 91)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6709 u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u29 Z1473 29),(R u113 Z2616 113),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z513,(R Z7403 u80 80),Z513,Z513⟩,Z1834,Z2872,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z920,(R (R (R Z7659 u35 35) u64 64) u88 88),Z920,Z920⟩,(R Z2082 u72 72),Z3382,(R (R (R Z4844 u8 8) u72 72) u91 91)⟩,⟨(R Z1197 u88 88),(R (R Z2433 u103 103) u127 127),Z3715,(R Z5021 u103 103)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6833,(R Z163 u8 8),(R Z163 u8 8)⟩,(R u29 Z1564 29),(R u113 Z2714 113),Z4100⟩,⟨⟨Z556,(R (R Z7452 u64 64) u80 80),Z556,Z556⟩,Z1860,(R u126 Z2990 126),(R (R (R Z4784 u8 8) u20 20) u72 72)⟩,⟨⟨(R Z988 u91 91),(R (R Z7740 u35 35) u64 64),(R Z988 u91 91),(R Z988 u91 91)⟩,(R Z2212 u44 44),Z3505,(R (R (R Z4869 u8 8) u72 72) u106 106)⟩,⟨Z1309,(R u113 Z2507 113),Z3767,Z5263⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7080 u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1632 u64 64),(R u126 Z2778 126),Z4447⟩,⟨⟨(R u108 Z600 108),(R Z7486 u80 80),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u70 Z1957 70),(R u60 Z3061 60),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R u93 Z1070 93),Z7846,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R u108 (R Z2289 u106 106) 108) u124 124),Z3570,Z4923⟩,⟨Z1363,(R u49 Z2526 49),Z3866,(R (R Z5525 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5680 u91 91) u103 103) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u60 Z1429 60),(R u49 Z2579 49),(R (R Z3995 u8 8) u72 72)⟩,⟨⟨(R Z352 u103 103),(R Z7361 u64 64),(R Z352 u103 103),(R Z352 u103 103)⟩,(R (R Z1762 u66 66) u106 106),Z2840,Z4679⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7544,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2041,(R (R Z3315 u124 124) u127 127),(R (R Z4829 u8 8) u72 72)⟩,⟨Z1158,(R u45 Z2383 45),Z3674,(R Z4972 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6783 u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1489 93),(R u60 Z2645 60),(R (R (R Z4023 u8 8) u72 72) u106 106)⟩,⟨⟨Z522,(R (R Z7426 u80 80) u88 88),Z522,Z522⟩,(R u108 Z1846 108),Z2880,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R Z934 u66 66),Z7689,(R Z934 u66 66),(R Z934 u66 66)⟩,(R u45 Z2090 45),Z3434,(R (R (R Z4851 u8 8) u72 72) u103 103)⟩,⟨Z1205,(R Z2459 u64 64),Z3722,Z5208⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z6847 u64 64),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,(R u63 (R u29 Z1568 29) 63),(R Z2731 u125 125),Z4212⟩,⟨⟨(R Z562 u91 91),(R (R Z7459 u35 35) u80 80),(R Z562 u91 91),(R Z562 u91 91)⟩,(R u45 Z1873 45),(R u63 (R u60 Z3004 60) 63),(R (R (R Z4788 u8 8) u20 20) u72 72)⟩,⟨⟨Z1024,(R Z7770 u35 35),Z1024,Z1024⟩,(R u108 Z2218 108),Z3531,(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106)⟩,⟨(R Z1330 u10 10),(R u113 Z2511 113),Z3794,(R Z5288 u103 103)⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u66 66) 70) u72 72),(R Z7110 u88 88),(R (R u70 (R Z296 u66 66) 70) u72 72),(R (R u70 (R Z296 u66 66) 70) u72 72)⟩,(R (R (R Z1658 u80 80) u88 88) u94 94),(R u63 Z2789 63),(R (R Z4488 u91 91) u106 106)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z7501 u88 88),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u70 Z1966 70),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z4807 u8 8) u72 72)⟩,⟨Z1091,(R u45 Z2297 45),Z3591,(R Z4930 u106 106)⟩,⟨Z1375,(R u49 Z2531 49),Z3881,Z5546⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z5728 u103 103),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1456,(R u113 Z2602 113),(R (R (R Z4002 u8 8) u72 72) u91 91)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z7375,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R Z1812 u103 103),Z2853,(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7567 u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2056 u8 8),Z3333,(R (R Z4833 u8 8) u72 72)⟩,⟨Z1172,(R u63 (R u45 Z2394 45) 63),Z3682,(R Z4991 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6791 u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1501 29),(R Z2675 u124 124),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨Z536,(R (R Z7435 u35 35) u80 80),Z536,Z536⟩,Z1850,(R Z2891 u88 88),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R Z960 u20 20),(R Z7699 u35 35),(R Z960 u20 20),(R Z960 u20 20)⟩,(R Z2133 u106 106),Z3464,(R (R Z4855 u8 8) u72 72)⟩,⟨(R (R Z1226 u8 8) u20 20),(R u108 Z2467 108),Z3739,(R Z5227 u103 103)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R Z6854 u35 35),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R u93 Z1593 93),Z2764,(R Z4227 u106 106)⟩,⟨⟨Z571,(R Z7466 u80 80),Z571,Z571⟩,Z1925,(R u63 Z3018 63),(R (R (R (R Z4792 u8 8) u20 20) u72 72) u106 106)⟩,⟨⟨(R Z1036 u88 88),(R Z7789 u35 35),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u108 Z2223 108),Z3542,(R (R (R Z4883 u8 8) u72 72) u106 106)⟩,⟨(R u74 Z1336 74),(R u113 Z2515 113),Z3826,(R (R Z5358 u20 20) u91 91)⟩⟩,⟨⟨⟨Z320,Z7148,Z320,Z320⟩,(R u113 (R u65 Z1695 65) 113),Z2797,Z4532⟩,⟨⟨Z748,(R Z7506 u88 88),Z748,Z748⟩,Z1993,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R (R (R Z4814 u8 8) u72 72) u91 91)⟩,⟨Z1108,(R u45 Z2302 45),Z3615,(R Z4941 u20 20)⟩,⟨Z1383,(R u113 Z2550 113),Z3885,(R Z5567 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5612,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1416,(R u113 Z2555 113),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z340,(R Z7308 u88 88),Z340,Z340⟩,Z1723,Z2820,Z4603⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z7514,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z2030,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z4819 u8 8) u72 72) u106 106)⟩,⟨(R u70 Z1127 70),(R u109 Z2319 109),Z3620,Z4957⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5819 u103 103) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u29 Z1468 29),(R u113 Z2613 113),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨(R u78 (R u74 Z497 74) 78),(R Z7397 u64 64),(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,Z1818,Z2868,(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z902,(R Z7641 u88 88),Z902,Z902⟩,(R (R Z2078 u72 72) u103 103),Z3353,(R (R (R (R Z4841 u8 8) u72 72) u91 91) u103 103)⟩,⟨Z1193,(R u109 Z2409 109),Z3710,(R Z4998 u91 91)⟩⟩,⟨⟨⟨Z139,Z6829,Z139,Z139⟩,(R u29 Z1555 29),(R u49 Z2682 49),(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z545,(R Z7447 u80 80),Z545,Z545⟩,(R u108 Z1855 108),Z2946,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R Z984 u91 91),(R Z7733 u35 35),(R Z984 u91 91),(R Z984 u91 91)⟩,Z2189,Z3495,(R (R Z4863 u8 8) u72 72)⟩,⟨(R u93 Z1287 93),(R u49 Z2494 49),Z3762,(R Z5260 u103 103)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z7064,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,(R Z1629 u64 64),(R u126 Z2774 126),Z4387⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z7481 u80 80),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,Z1951,(R (R Z3051 u91 91) u127 127),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z1042,Z7835,Z1042,Z1042⟩,(R u108 Z2275 108),Z3564,(R (R Z4894 u8 8) u72 72)⟩,⟨(R u74 Z1349 74),(R u113 Z2521 113),Z3860,(R (R Z5447 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5667 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u60 Z1423 60),Z2575,(R (R (R Z3988 u8 8) u20 20) u72 72)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z7349,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R Z1759 u106 106),(R (R Z2837 u103 103) u127 127),(R Z4636 u103 103)⟩,⟨⟨Z787,Z7541,Z787,Z787⟩,Z2035,(R u126 Z3305 126),(R (R (R Z4826 u8 8) u72 72) u91 91)⟩,⟨Z1148,(R u45 Z2331 45),Z3641,Z4968⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6770 u35 35),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u29 Z1475 29),(R u113 Z2617 113),(R (R (R Z4019 u8 8) u72 72) u103 103)⟩,⟨⟨Z517,(R Z7409 u80 80),Z517,Z517⟩,Z1837,Z2874,(R (R Z4746 u8 8) u72 72)⟩,⟨⟨Z927,(R Z7680 u88 88),Z927,Z927⟩,Z2083,Z3388,(R (R (R Z4845 u8 8) u72 72) u91 91)⟩,⟨(R Z1198 u88 88),Z2435,Z3716,Z5025⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z6835,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R u29 Z1565 29),(R u113 Z2719 113),Z4204⟩,⟨⟨(R Z559 u91 91),(R (R Z7453 u35 35) u80 80),(R Z559 u91 91),(R Z559 u91 91)⟩,(R u108 Z1862 108),(R (R Z2996 u106 106) u124 124),(R (R (R Z4785 u8 8) u20 20) u72 72)⟩,⟨⟨Z1017,(R Z7747 u64 64),Z1017,Z1017⟩,(R (R Z2213 u35 35) u44 44),Z3524,(R (R Z4870 u8 8) u72 72)⟩,⟨Z1316,(R u113 Z2508 113),Z3773,(R Z5277 u103 103)⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R Z7083 u88 88),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,(R (R (R Z1653 u80 80) u88 88) u94 94),(R u126 Z2780 126),(R Z4476 u91 91)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z7488 u64 64) u80 80),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,(R u70 Z1960 70),(R u60 Z3067 60),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u93 Z1077 93),(R Z7848 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R u108 (R Z2291 u106 106) 108) u124 124),Z3575,(R Z4925 u91 91)⟩,⟨Z1368,(R u49 Z2528 49),Z3868,(R Z5526 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5712,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u60 Z1432 60),(R u49 Z2586 49),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z406,(R Z7362 u35 35),Z406,Z406⟩,(R (R Z1763 u66 66) u106 106),Z2846,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7545 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2042,Z3319,(R (R (R Z4830 u8 8) u72 72) u103 103)⟩,⟨Z1160,(R u45 Z2384 45),Z3675,Z4975⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6784 u35 35) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1490 93),(R Z2651 u20 20),(R (R (R Z4024 u8 8) u72 72) u106 106)⟩,⟨⟨Z529,(R (R Z7430 u80 80) u88 88),Z529,Z529⟩,Z1847,Z2883,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z936,Z7691,Z936,Z936⟩,(R u109 Z2121 109),Z3437,(R (R (R Z4852 u8 8) u72 72) u106 106)⟩,⟨Z1210,(R (R Z2460 u44 44) u64 64),Z3733,Z5222⟩⟩,⟨⟨⟨Z175,(R Z6848 u35 35),Z175,Z175⟩,(R u63 (R u29 Z1569 29) 63),Z2734,Z4215⟩,⟨⟨(R Z563 u91 91),(R (R (R Z7460 u35 35) u64 64) u80 80),(R Z563 u91 91),(R Z563 u91 91)⟩,(R u109 Z1905 109),(R u63 (R u60 Z3005 60) 63),(R (R (R Z4789 u8 8) u20 20) u72 72)⟩,⟨⟨Z1025,(R Z7774 u35 35),Z1025,Z1025⟩,(R u108 Z2219 108),Z3536,(R (R (R Z4877 u8 8) u72 72) u103 103)⟩,⟨(R Z1331 u10 10),(R u113 Z2512 113),Z3795,(R Z5292 u106 106)⟩⟩,⟨⟨⟨Z300,(R Z7114 u88 88),Z300,Z300⟩,(R u49 (R u1 Z1669 1) 49),(R u63 Z2792 63),(R Z4492 u91 91)⟩,⟨⟨Z724,(R Z7502 u88 88),Z724,Z724⟩,(R u70 Z1969 70),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z4808 u8 8) u72 72)⟩,⟨Z1095,(R u45 Z2298 45),Z3596,Z4933⟩,⟨Z1376,(R u49 Z2532 49),Z3882,Z5547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5764 u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1462 u91 91) u124 124),(R u113 Z2603 113),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z7376 u64 64),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R Z1813 u103 103),Z2859,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7625,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2067,Z3335,(R (R Z4834 u8 8) u72 72)⟩,⟨Z1186,(R u45 Z2395 45),Z3684,(R Z4993 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6794 u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1502 29),(R Z2676 u124 124),(R (R Z4031 u8 8) u72 72)⟩,⟨⟨Z537,(R Z7442 u80 80),Z537,Z537⟩,Z1851,(R u49 Z2895 49),(R (R Z4774 u8 8) u72 72)⟩,⟨⟨Z968,(R (R Z7704 u35 35) u64 64),Z968,Z968⟩,(R (R Z2158 u10 10) u44 44),Z3465,(R (R Z4859 u8 8) u72 72)⟩,⟨(R (R Z1227 u8 8) u20 20),(R u108 Z2478 108),Z3756,Z5230⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z6855 u35 35) u64 64),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1606,(R u126 Z2768 126),(R Z4228 u106 106)⟩,⟨⟨Z573,(R (R Z7467 u64 64) u80 80),Z573,Z573⟩,Z1930,(R (R Z3046 u124 124) u127 127),(R (R (R Z4793 u8 8) u20 20) u72 72)⟩,⟨⟨(R Z1037 u88 88),(R Z7807 u64 64),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u108 Z2224 108),Z3547,(R (R (R Z4884 u8 8) u72 72) u106 106)⟩,⟨Z1342,(R u113 Z2516 113),Z3830,(R Z5368 u20 20)⟩⟩,⟨⟨⟨(R Z321 u8 8),Z7163,(R Z321 u8 8),(R Z321 u8 8)⟩,(R u113 (R u65 Z1701 65) 113),(R u63 Z2801 63),Z4567⟩,⟨⟨Z750,(R Z7508 u88 88),Z750,Z750⟩,(R Z1998 u35 35),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R (R Z4815 u8 8) u72 72)⟩,⟨(R Z1116 u6 6),(R u45 Z2303 45),Z3616,(R Z4942 u20 20)⟩,⟨Z1384,(R u113 Z2551 113),Z3886,(R Z5587 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5613,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u60 Z1417 60),(R u113 Z2556 113),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨Z343,Z7312,Z343,Z343⟩,Z1732,(R (R Z2834 u103 103) u127 127),Z4607⟩,⟨⟨(R Z776 u77 77),Z7523,(R Z776 u77 77),(R Z776 u77 77)⟩,Z2031,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4820 u8 8) u72 72)⟩,⟨(R u70 Z1131 70),(R u109 Z2322 109),Z3632,Z4962⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6681,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u29 Z1469 29),(R u113 Z2614 113),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R Z7399 u80 80) u88 88),(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,Z1830,Z2869,(R (R (R Z4743 u8 8) u72 72) u103 103)⟩,⟨⟨(R Z906 u20 20),(R (R Z7643 u35 35) u88 88),(R Z906 u20 20),(R Z906 u20 20)⟩,(R (R Z2079 u72 72) u103 103),Z3357,(R (R (R (R Z4842 u8 8) u72 72) u91 91) u106 106)⟩,⟨(R Z1195 u88 88),(R u109 Z2412 109),Z3712,Z5008⟩⟩,⟨⟨⟨Z141,(R Z6830 u35 35),Z141,Z141⟩,(R u29 Z1556 29),(R u113 Z2708 113),Z4080⟩,⟨⟨Z547,(R Z7449 u80 80),Z547,Z547⟩,(R u108 Z1858 108),(R u60 Z2962 60),(R (R Z4779 u8 8) u72 72)⟩,⟨⟨Z985,(R Z7735 u35 35),Z985,Z985⟩,(R (R Z2210 u35 35) u44 44),Z3498,(R (R Z4864 u8 8) u72 72)⟩,⟨(R Z1304 u91 91),(R u49 Z2505 49),Z3763,(R Z5261 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z7066,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,(R Z1630 u64 64),(R u126 Z2775 126),(R Z4392 u103 103)⟩,⟨⟨(R u74 Z593 74),(R Z7484 u80 80),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1953,(R u60 Z3054 60),(R (R (R Z4801 u8 8) u72 72) u91 91)⟩,⟨⟨(R u29 Z1044 29),(R Z7842 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u108 Z2277 108),Z3568,(R Z4921 u20 20)⟩,⟨(R u74 Z1353 74),(R u49 Z2524 49),Z3861,(R Z5474 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5668 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1425,(R u49 Z2576 49),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z7351,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R (R Z1760 u66 66) u106 106),(R (R Z2838 u103 103) u127 127),(R Z4651 u106 106)⟩,⟨⟨Z796,Z7542,Z796,Z796⟩,Z2036,(R u126 Z3306 126),(R (R Z4827 u8 8) u72 72)⟩,⟨Z1154,(R u45 Z2334 45),Z3656,Z4970⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6775,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1477 29),Z2626,(R (R (R Z4020 u8 8) u72 72) u103 103)⟩,⟨⟨Z518,(R Z7415 u80 80),Z518,Z518⟩,(R (R Z1839 u35 35) u44 44),Z2877,(R (R Z4747 u8 8) u72 72)⟩,⟨⟨(R Z932 u66 66),(R Z7683 u88 88),(R Z932 u66 66),(R Z932 u66 66)⟩,(R u45 Z2084 45),Z3422,(R (R Z4849 u8 8) u72 72)⟩,⟨(R Z1199 u88 88),(R (R Z2456 u44 44) u64 64),Z3718,(R Z5032 u103 103)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z6838 u64 64),(R Z165 u20 20),(R Z165 u20 20)⟩,(R u63 (R u29 Z1566 29) 63),(R u113 Z2720 113),(R Z4207 u91 91)⟩,⟨⟨Z560,(R (R Z7455 u35 35) u80 80),Z560,Z560⟩,(R u108 Z1864 108),Z2999,(R (R (R Z4786 u8 8) u20 20) u72 72)⟩,⟨⟨Z1018,(R Z7758 u64 64),Z1018,Z1018⟩,(R (R Z2214 u35 35) u44 44),Z3527,(R (R Z4871 u8 8) u72 72)⟩,⟨Z1322,(R u113 Z2509 113),Z3778,(R Z5278 u106 106)⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z7087,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,(R (R Z1655 u80 80) u94 94),Z2783,(R (R Z4484 u91 91) u103 103)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z7489 u88 88),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,Z1962,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z4805 u8 8) u72 72) u103 103)⟩,⟨⟨(R u93 Z1082 93),(R Z7851 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R u108 (R Z2292 u106 106) 108) u124 124),Z3579,Z4928⟩,⟨Z1369,(R u49 Z2529 49),Z3875,(R Z5527 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5718 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1450,(R u49 Z2588 49),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R u1 Z420 1),(R (R Z7369 u35 35) u64 64),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1800,Z2847,(R (R (R Z4735 u8 8) u20 20) u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7553,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2044,Z3320,(R (R (R Z4831 u8 8) u72 72) u106 106)⟩,⟨Z1165,(R u63 (R u45 Z2385 45) 63),Z3677,(R Z4979 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6785 u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1493 93),Z2661,(R (R Z4027 u8 8) u72 72)⟩,⟨⟨Z531,(R (R Z7432 u80 80) u88 88),Z531,Z531⟩,Z1848,(R Z2888 u88 88),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R Z957 u20 20),(R Z7696 u64 64),(R Z957 u20 20),(R Z957 u20 20)⟩,(R u109 Z2122 109),Z3460,(R (R Z4853 u8 8) u72 72)⟩,⟨Z1216,(R (R Z2461 u44 44) u64 64),Z3735,(R Z5223 u91 91)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R Z6850 u35 35),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,(R u93 Z1581 93),Z2750,Z4219⟩,⟨⟨Z565,(R Z7462 u80 80),Z565,Z565⟩,(R Z1920 u103 103),(R u63 (R u60 Z3006 60) 63),(R (R (R Z4790 u8 8) u20 20) u72 72)⟩,⟨⟨Z1030,(R (R Z7775 u35 35) u64 64),Z1030,Z1030⟩,(R u108 Z2220 108),Z3538,(R (R (R Z4878 u8 8) u72 72) u103 103)⟩,⟨(R Z1332 u10 10),(R u113 Z2513 113),Z3799,(R Z5341 u20 20)⟩⟩,⟨⟨⟨Z315,Z7146,Z315,Z315⟩,(R u49 (R u1 Z1678 1) 49),(R u63 Z2795 63),(R Z4500 u91 91)⟩,⟨⟨Z729,(R (R Z7503 u35 35) u88 88),Z729,Z729⟩,(R Z1971 u110 110),(R u126 Z3195 126),(R (R Z4809 u8 8) u72 72)⟩,⟨Z1096,(R u45 Z2299 45),Z3613,(R Z4938 u20 20)⟩,⟨Z1380,Z2548,Z3883,(R Z5551 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5789 u103 103) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1463 u91 91) u124 124),(R u113 Z2604 113),(R (R Z4007 u8 8) u72 72)⟩,⟨⟨(R u65 Z447 65),(R Z7387 u64 64),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1814 u103 103),(R Z2864 u64 64),(R (R (R Z4739 u8 8) u72 72) u91 91)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7633 u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2070,Z3339,(R (R (R Z4838 u8 8) u72 72) u91 91)⟩,⟨Z1190,(R u63 (R u45 Z2396 45) 63),Z3691,(R (R Z4994 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6798,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1505 29),(R Z2678 u124 124),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z539,(R (R Z7443 u64 64) u80 80),Z539,Z539⟩,(R u108 Z1852 108),(R u113 Z2921 113),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z969,Z7706,Z969,Z969⟩,(R (R Z2159 u10 10) u44 44),Z3471,(R (R (R Z4860 u8 8) u72 72) u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z2485 u80 80) u110 110),Z3758,Z5236⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R Z6862 u64 64),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,Z1611,(R u126 Z2769 126),Z4231⟩,⟨⟨Z582,(R Z7475 u80 80),Z582,Z582⟩,Z1936,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z4794 u8 8) u20 20) u72 72)⟩,⟨⟨(R Z1038 u88 88),Z7810,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2231,Z3550,(R (R (R Z4885 u8 8) u72 72) u106 106)⟩,⟨(R u74 Z1343 74),(R u113 Z2517 113),Z3854,(R Z5377 u20 20)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z7165,(R Z323 u8 8),(R Z323 u8 8)⟩,(R u113 (R u65 Z1704 65) 113),(R u63 Z2804 63),(R Z4591 u103 103)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z7509 u88 88),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R Z1999 u35 35),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R Z4816 u8 8) u72 72)⟩,⟨Z1117,(R u45 Z2305 45),Z3617,(R Z4948 u20 20)⟩,⟨Z1385,(R u113 Z2552 113),(R (R Z3974 u8 8) u72 72),(R Z5593 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18255 ok18255)
