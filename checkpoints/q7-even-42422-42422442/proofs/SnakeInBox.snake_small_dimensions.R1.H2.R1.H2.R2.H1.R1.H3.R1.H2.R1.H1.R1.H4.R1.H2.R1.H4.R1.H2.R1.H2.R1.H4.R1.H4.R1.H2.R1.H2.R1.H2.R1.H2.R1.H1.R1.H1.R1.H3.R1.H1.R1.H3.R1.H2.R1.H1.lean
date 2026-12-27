import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s20900 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 963849490866290704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468967) (lf 1008905279020564532) (lf 7449468967) (lf 7449468967)) (lf 761941) (lf 3342691)) (node (node (lf 11476770955) (lf 8265006121918684200988) (lf 11476770955) (lf 11476770955)) (node (lf 12953526441) (lf 8560117987306438590472) (lf 12953526441) (lf 12953526441)) (lf 16040927463) (lf 107212853313564)) (node (node (lf 29139004465171) (lf 963857187447865374) (lf 29139004465171) (lf 29139004465171)) (node (lf 109964384813188) (lf 134151559610406) (lf 109964384813188) (lf 109964384813188)) (lf 16443662547) (lf 95668450803758)) (node (node (lf 1466531) (lf 900814488306368556) (lf 1466531) (lf 1466531)) (node (lf 1089988771729391762) (lf 135253084520516) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3244303) (lf 117658683621452))) (node (node (node (lf 1409359877) (lf 711654508132024348) (lf 1409359877) (lf 1409359877)) (node (lf 4362444817) (lf 963880277192015926) (lf 4362444817) (lf 4362444817)) (lf 15101321375) (lf 3416479)) (node (node (lf 86321394720901) (lf 810740302507048990) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362575901) (lf 90169349013516) (lf 4362575901) (lf 4362575901)) (lf 132506789388489) (lf 878300893987373086)) (node (node (lf 10671546515) (lf 864786797241565230) (lf 10671546515) (lf 10671546515)) (node (lf 40136939708425) (lf 1622086) (lf 40136939708425) (lf 40136939708425)) (lf 2023543) (lf 98961684070435)) (node (node (lf 127004935774343) (lf 8265105209906579554348) (lf 127004935774343) (lf 127004935774343)) (node (lf 103367511432038389123694614) (lf 134154915053656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3326245) (lf 1080987068958376032))) (node (node (node (lf 1543626759) (lf 774704901438930972) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593337380) (lf 105558754033728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1990885) (lf 878296495001272336)) (node (node (lf 9731956875) (lf 8855211861385427648542) (lf 9731956875) (lf 9731956875)) (node (lf 4362592303) (lf 101164599672846) (lf 4362592303) (lf 4362592303)) (lf 7315497005) (lf 963857187447791646)) (node (node (lf 14564139145) (lf 105564391243840) (lf 14564139145) (lf 14564139145)) (node (lf 128107668906121) (lf 135255768875116) (lf 128107668906121) (lf 128107668906121)) (lf 7852597337) (lf 117660831105078)) (node (node (lf 1044936279962468488) (lf 864786791604420654) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 48934106603593) (lf 3408193) (lf 7379409277394614468624))) (node (node (node (lf 9731907719) (lf 7379508363183486566428) (lf 9731907719) (lf 9731907719)) (node (lf 9002857884217955877012) (lf 117653516222540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7315693605) (lf 711654507528044572)) (node (node (lf 1140957193) (lf 900806791724974110) (lf 1140957193) (lf 1140957193)) (node (lf 12953575609) (lf 134150485868566) (lf 12953575609) (lf 12953575609)) (lf 16175194287) (lf 123156577935456)) (node (node (lf 1288063580368977934) (lf 6641611587432091074604) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 16040681671) (lf 134152767569976) (lf 16040681671) (lf 16040681671)) (lf 16175079617) (lf 1008911876090257472)) (node (node (lf 95119232770189) (lf 98961147215924) (lf 95119232770189) (lf 95119232770189)) (lf 778323) (lf 3424599) (lf 7379472327789397770256)))) (node (node (node (node (lf 1335429) (lf 900799095412162576) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 1080962874132299828) (lf 131403384938639) (lf 131403384938639)) (lf 761885) (lf 3285391)) (node (node (lf 909820592747806859) (lf 8265042150715703230492) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 417835) (lf 8560172030501967134728) (lf 417835) (lf 417835)) (lf 16577847527) (lf 963856087936163868)) (node (node (lf 10537312403) (lf 1008893184392724510) (lf 10537312403) (lf 10537312403)) (node (lf 1630279) (lf 118759604551736) (lf 1630279) (lf 1630279)) (lf 1108019665060905138) (lf 878307492130979886)) (node (node (lf 125905692598437) (lf 1008900880973873196) (lf 125905692598437) (lf 125905692598437)) (node (lf 64327403610133) (lf 118760544075846) (lf 64327403610133) (lf 64327403610133)) (lf 3277079) (lf 123151745384515))) (node (node (node (lf 10000343173) (lf 774711505353801756) (lf 10000343173) (lf 10000343173)) (node (lf 1369155863667130412) (lf 117653516156982) (lf 1369155863667130412) (lf 1369155863667130412)) (lf 1843297) (lf 3539325)) (node (node (lf 6346382602072256233604) (lf 963862689837924382) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 499765) (lf 129751768203276) (lf 499765) (lf 499765)) (lf 1080992019110461608) (lf 864780749256523806)) (node (node (lf 14429642887) (lf 864790095776448564) (lf 14429642887) (lf 14429642887)) (node (lf 57730333745221) (lf 135253218738246) (lf 57730333745221) (lf 57730333745221)) (lf 7986667575) (lf 1008905283517022260)) (node (node (lf 1035923583015338118) (lf 810743595539005486) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804250415303) (lf 134155988795496) (lf 135804250415303) (lf 135804250415303)) (lf 3178801) (lf 702640710331105296))) (node (node (node (lf 10134560903) (lf 774704903452196892) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025331) (lf 963875879145603136) (lf 134702591025331) (lf 134702591025331)) (lf 1990887) (lf 864780748316999696)) (node (node (lf 10671497359) (lf 7379481342685233922078) (lf 10671497359) (lf 10671497359)) (node (lf 4228309023) (lf 127552879132686) (lf 4228309023) (lf 4228309023)) (lf 131957302051044) (lf 1008913529518686238)) (node (node (lf 118759605059720) (lf 109962437754952) (lf 118759605059720) (lf 118759605059720)) (node (lf 1044953874296258696) (lf 118758396592166) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1693418338862825560) (lf 123158389325878)) (node (node (lf 90068884478223274941366282) (lf 8265042160611307880494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5973401673) (lf 3293509) (lf 774711504548495376))) (node (node (node (lf 13490004103) (lf 8264952078723155656732) (lf 13490004103) (lf 13490004103)) (node (lf 65424633258007) (lf 1008923970718318676) (lf 65424633258007) (lf 65424633258007)) (lf 15638241477) (lf 783715955829489692)) (node (node (lf 79724123619464) (lf 1008893184392478750) (lf 79724123619464) (lf 79724123619464)) (node (lf 581699) (lf 135249997512726) (lf 581699) (lf 581699)) (lf 1974385) (lf 810742501865848876)) (node (node (lf 104464276177038) (lf 783720898799976492) (lf 104464276177038) (lf 104464276177038)) (node (lf 16040648847) (lf 9076770962947600744504) (lf 16040648847) (lf 16040648847)) (lf 16107962560) (lf 109956263641155)) (node (node (lf 130303739076749) (lf 1080962874132054068) (lf 130303739076749) (lf 130303739076749)) (lf 1810643) (lf 3440987) (lf 783705503623921680)))) (node (node (node (node (lf 1335431) (lf 963849490866536464) (lf 1335431) (lf 1335431)) (node (lf 1071961176664260750) (lf 900825483422728246) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6510338135) (lf 3408249)) (node (node (lf 24740957921293) (lf 963856087936303132) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548459) (lf 118756383326216) (lf 1548459) (lf 1548459)) (lf 16577781927) (lf 1008913529384468508)) (node (node (lf 12147925125) (lf 8855446048566051340318) (lf 12147925125) (lf 12147925125)) (node (lf 118210990497927) (lf 135252279214136) (lf 118210990497927) (lf 118210990497927)) (lf 958517) (lf 1008901984982138926)) (node (node (lf 6641602578041397330052) (lf 8265006130714777223212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 102762974726248130400518164) (lf 134153707094086) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3490077) (lf 117660831105108))) (node (node (node (lf 11074117765) (lf 900812294920405020) (lf 11074117765) (lf 11074117765)) (node (lf 16308936883) (lf 123151745450038) (lf 16308936883) (lf 16308936883)) (lf 193520556818520) (lf 3441023)) (node (node (lf 774704907278172292) (lf 6641602572536254922782) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953559221) (lf 107761535320076) (lf 12953559221) (lf 12953559221)) (lf 7449976939) (lf 900827138461597726)) (node (node (lf 12416376981) (lf 1008905283852566580) (lf 12416376981) (lf 12416376981)) (node (lf 12101460469257547055112) (lf 1949806) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 135805928259798) (lf 107215269134390)) (node (node (lf 128104447402121) (lf 8855247898978539700270) (lf 128104447402121) (lf 128104447402121)) (node (lf 9076798002144061571270) (lf 134156391448686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424567) (lf 702640712344371216))) (node (node (node (lf 11208351879) (lf 6641611578635998052380) (lf 11208351879) (lf 11208351879)) (node (lf 103916265447573) (lf 8855401031261475225664) (lf 103916265447573) (lf 103916265447573)) (lf 1925315) (lf 79170474893328)) (node (node (lf 96217938911367) (lf 810734797969588254) (lf 96217938911367) (lf 96217938911367)) (node (lf 516127) (lf 135249460641806) (lf 516127) (lf 516127)) (lf 131957302001836) (lf 95668787241006)) (node (node (lf 1279072875734867980) (lf 123156577386572) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 15772246155) (lf 107764488110136) (lf 15772246155) (lf 15772246155)) (lf 208914994790492) (lf 105564055633984)) (node (node (lf 11745452171) (lf 1080959575597350958) (lf 11745452171) (lf 11745452171)) (lf 6510288969) (lf 3457357) (lf 864783497096069136))) (node (node (node (lf 11342585993) (lf 85767007682588) (lf 11342585993) (lf 11342585993)) (node (lf 1515577) (lf 101164197019656) (lf 1515577) (lf 1515577)) (lf 15906676901) (lf 89620667088924)) (node (node (lf 1543675923) (lf 864777995511398430) (lf 1543675923) (lf 1543675923)) (node (lf 1630403) (lf 129753378816036) (lf 1630403) (lf 1630403)) (lf 132507192107241) (lf 900827139401121836)) (node (node (lf 999903581552427150) (lf 810742494550982700) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 130855441318030) (lf 108864805060676) (lf 130855441318030) (lf 130855441318030)) (lf 3227907) (lf 109964249694280)) (node (node (lf 1062944631225090188) (lf 7896071253637961613364) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1728715) (lf 3375457) (lf 7084360451406527102992)))) (node (node (node (node (lf 1597579) (lf 6420178592157042720796) (lf 1597579) (lf 1597579)) (node (lf 7583686701) (lf 1008911876090232886) (lf 7583686701) (lf 7583686701)) (lf 6376054815) (lf 3187075)) (node (node (lf 42334217805837) (lf 8855401011470265925660) (lf 42334217805837) (lf 42334217805837)) (node (lf 104466222563498) (lf 134149546344456) (lf 104466222563498) (lf 104466222563498)) (lf 7584161865) (lf 774708756708950046)) (node (node (lf 30238650327059) (lf 94569274900524) (lf 30238650327059) (lf 30238650327059)) (node (lf 8486466154191170060422) (lf 127556503011396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 134706416615604) (lf 864790095440904244)) (node (node (lf 1368103) (lf 94563637755948) (lf 1368103) (lf 1368103)) (node (lf 65426915254295) (lf 9003056051943247773766) (lf 65426915254295) (lf 65426915254295)) (lf 3490079) (lf 1008923970718318659))) (node (node (node (lf 13221798021) (lf 1008898685977493532) (lf 13221798021) (lf 13221798021)) (node (lf 31339638579221) (lf 1080987063388209206) (lf 31339638579221) (lf 31339638579221)) (lf 123709958095064) (lf 878287698908119056)) (node (node (lf 25840603750407) (lf 774706002426953758) (lf 25840603750407) (lf 25840603750407)) (node (lf 12685058205) (lf 127552744914956) (lf 12685058205) (lf 12685058205)) (lf 1941613) (lf 89620801552414)) (node (node (lf 14564139159) (lf 123156577386550) (lf 14564139159) (lf 14564139159)) (node (lf 128107668906183) (lf 134154915053656) (lf 128107668906183) (lf 128107668906183)) (lf 7986913337) (lf 5637693494)) (node (node (lf 128105521160329) (lf 963865983540707374) (lf 128105521160329) (lf 128105521160329)) (node (lf 9076798002144061472918) (lf 9076843038133824847960) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3506491) (lf 6420178585559972954128))) (node (node (node (lf 13356032135) (lf 7895990175650529263644) (lf 13356032135) (lf 13356032135)) (node (lf 6936804533563976614036) (lf 963880277192114248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8929278100447367282850) (lf 1008885487811190800)) (node (node (lf 6420178585566483398790) (lf 810734799982854174) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105565935485086) (lf 134150351650836) (lf 105565935485086) (lf 105565935485086)) (lf 16175194347) (lf 105564391891008)) (node (node (lf 120956816359564) (lf 131952670539860) (lf 120956816359564) (lf 120956816359564)) (node (lf 12249124504285601153092) (lf 118759604551736) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1711431637323710524) (lf 963875879145439267)) (node (node (lf 3020251173) (lf 8855401021365870575662) (lf 3020251173) (lf 3020251173)) (lf 15101272265) (lf 3424597) (lf 1008898685172187152))) (node (node (node (lf 7379454313395251101828) (lf 1080949679992520732) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362543157) (lf 127552476479496) (lf 4362543157) (lf 4362543157)) (lf 9003074085041038983332) (lf 900805692213452828)) (node (node (lf 14161207443) (lf 900806792530427934) (lf 14161207443) (lf 14161207443)) (node (lf 97926681115941660810297348) (lf 1359910) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132507124990184) (lf 963864889196724268)) (node (node (lf 417827) (lf 7896017206044386557996) (lf 417827) (lf 417827)) (node (lf 5839167571) (lf 127556503011396) (lf 5839167571) (lf 5839167571)) (lf 3449251) (lf 1080973869248479299)) (node (node (lf 1433647) (lf 900818887158333492) (lf 1433647) (lf 1433647)) (lf 6510321741) (lf 3490145) (lf 8855247882485865283600))))) (node (node (node (node (node (lf 1106053) (lf 1008885487811084304) (lf 1106053) (lf 1106053)) (node (lf 7449468943) (lf 1080962874132234292) (lf 7449468943) (lf 7449468943)) (lf 6241820701) (lf 3178857)) (node (node (lf 13624254603) (lf 900805692481929244) (lf 13624254603) (lf 13624254603)) (node (lf 105565532881064) (lf 7305793433487435923464) (lf 105565532881064) (lf 105565532881064)) (lf 16577798375) (lf 89620667334684)) (node (node (lf 29139004465157) (lf 1008893184392658974) (lf 29139004465157) (lf 29139004465157)) (node (lf 1026930679425286276) (lf 107764488110136) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16443662515) (lf 107214061092910)) (node (node (lf 10773348923200854310916) (lf 94563100704812) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 64327135158293) (lf 8560262135479863541828) (lf 64327135158293) (lf 64327135158293)) (lf 3457297) (lf 117653516156995))) (node (node (node (lf 1409392645) (lf 711654508668895260) (lf 1409392645) (lf 1409392645)) (node (lf 7583834157) (lf 1008916274136809526) (lf 7583834157) (lf 7583834157)) (lf 1827031) (lf 3441021)) (node (node (lf 95117487743109) (lf 92369580376094) (lf 95117487743109) (lf 95117487743109)) (node (lf 532541) (lf 101164465455116) (lf 532541) (lf 532541)) (lf 132506789388457) (lf 89620801306654)) (node (node (lf 14429642899) (lf 963865989043896366) (lf 14429642899) (lf 14429642899)) (node (lf 57730333745223) (lf 118760544075846) (lf 57730333745223) (lf 57730333745223)) (lf 974935) (lf 98966985932852)) (node (node (lf 783718705347707014) (lf 8855401020266358947884) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 119311441748167) (lf 135254426697816) (lf 119311441748167) (lf 119311441748167)) (lf 3162407) (lf 5829873768000938803216))) (node (node (node (lf 2617368583) (lf 7084324429206577840156) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337364) (lf 963875879145537600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1876163) (lf 783715955024183312)) (node (node (lf 87420906365063) (lf 6641611579735509680158) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362592287) (lf 108861181181966) (lf 4362592287) (lf 4362592287)) (lf 110016382146554406048989228) (lf 963877533244899358)) (node (node (lf 101165137297544) (lf 963875884648546368) (lf 101165137297544) (lf 101165137297544)) (node (lf 1044953874296258756) (lf 134156391448686) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7852597305) (lf 123151745204259)) (node (node (lf 1044936279962452104) (lf 7896071250339426730030) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 5973401685) (lf 3506497) (lf 711647911062257680))) (node (node (node (lf 92918464454791) (lf 810733699934355484) (lf 92918464454791) (lf 92918464454791)) (node (lf 9002857885867424645268) (lf 131948912214092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6778560549) (lf 878288799225069596)) (node (node (lf 1224988445433233416) (lf 86866519310366) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953559225) (lf 135249997512726) (lf 12953559225) (lf 12953559225)) (lf 16040943791) (lf 123158389915744)) (node (node (lf 1288081172555022350) (lf 783720896786710572) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 13624729743) (lf 135252279214136) (lf 13624729743) (lf 13624729743)) (lf 1966304) (lf 1008913531800387648)) (node (node (lf 130303739125925) (lf 98961684086836) (lf 130303739125925) (lf 130303739125925)) (lf 778315) (lf 3490135) (lf 774698305845559312)))) (node (node (node (node (lf 1597573) (lf 900799095949033488) (lf 1597573) (lf 1597573)) (node (lf 855780147877691534) (lf 8265105214304626065460) (lf 855780147877691534) (lf 855780147877691534)) (lf 15101304989) (lf 3342703)) (node (node (lf 1155085) (lf 85767544733724) (lf 1155085) (lf 1155085)) (node (lf 1414164371881738282) (lf 108860778528776) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 16040911047) (lf 963877533110681628)) (node (node (lf 12147925139) (lf 1080950779504394270) (lf 12147925139) (lf 12147925139)) (node (lf 14430052551) (lf 127555697705016) (lf 14430052551) (lf 14430052551)) (lf 2007157) (lf 95668450983982)) (node (node (lf 99517145063557) (lf 864785691555921964) (lf 99517145063557) (lf 99517145063557)) (node (lf 64327135043605) (lf 127556637229126) (lf 64327135043605) (lf 64327135043605)) (lf 3375389) (lf 123158389325900))) (node (node (node (lf 11074084997) (lf 810740302372831260) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 123151745384502) (lf 1466419) (lf 1466419)) (lf 1585320401457348696) (lf 3359103)) (node (node (lf 702640716170477700) (lf 1008898686111711262) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094009373) (lf 134149814779916) (lf 4094009373) (lf 4094009373)) (lf 1049465172316979368) (lf 864777994370547742)) (node (node (lf 118208171532435) (lf 900818892795478068) (lf 118208171532435) (lf 118208171532435)) (node (lf 48933166948361) (lf 1769560) (lf 48933166948361) (lf 48933166948361)) (lf 135805928259798) (lf 1080962877555081268)) (node (node (lf 101716168335525) (lf 810743596075876398) (lf 101716168335525) (lf 101716168335525)) (node (lf 119311441649815) (lf 135255500439656) (lf 119311441649815) (lf 119311441649815)) (lf 3375413) (lf 7084252365015470014480))) (node (node (node (lf 11208302727) (lf 7895981168451274506268) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 1008911876090396736) (lf 134702322573477) (lf 134702322573477)) (lf 1892547) (lf 900799095143686160)) (node (node (lf 11745239183) (lf 783713202218582046) (lf 11745239183) (lf 11745239183)) (node (lf 516151) (lf 129751902421006) (lf 516151) (lf 516151)) (lf 1080994218402152620) (lf 1080950779504255006)) (node (node (lf 118759605043336) (lf 963880282695057480) (lf 118759605043336) (lf 118759605043336)) (node (lf 1044953874296242312) (lf 135251071254566) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1693418338862825528) (lf 131952334995510)) (node (node (lf 11745468587) (lf 95663149383726) (lf 11745468587) (lf 11745468587)) (lf 53332287332425) (lf 3375433) (lf 783718703803252752))) (node (node (node (lf 9731907717) (lf 8855247889082935050268) (lf 9731907717) (lf 9731907717)) (node (lf 65424633159703) (lf 8855446079352376918102) (lf 65424633159703) (lf 65424633159703)) (lf 15638241445) (lf 783712101566103580)) (node (node (lf 9731948684) (lf 1080950779504148510) (lf 9731948684) (lf 9731948684)) (node (lf 614467) (lf 9002983967960930648086) (lf 614467) (lf 614467)) (lf 7584211053) (lf 94568939175980)) (node (node (lf 122056462221454) (lf 7895990184446622285868) (lf 122056462221454) (lf 122056462221454)) (node (lf 16040845455) (lf 9003056044246666379320) (lf 16040845455) (lf 16040845455)) (lf 16107962560) (lf 109964249628744)) (node (node (lf 130304812884109) (lf 7379562419573154644020) (lf 130304812884109) (lf 130304812884109)) (lf 1810635) (lf 3473755) (lf 7379481334988652527632)))) (node (node (node (node (lf 1597575) (lf 1008885487811330064) (lf 1597575) (lf 1597575)) (node (lf 1071961176664227982) (lf 105558217064502) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 794719) (lf 3424633)) (node (node (lf 42333143965709) (lf 1008892084881096732) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564851) (lf 127552476479496) (lf 1564851) (lf 1564851)) (lf 15503777959) (lf 1080949679992627228)) (node (node (lf 99516339626117) (lf 783720904437121068) (lf 99516339626117) (lf 99516339626117)) (node (lf 15503909063) (lf 108864805060676) (lf 15503909063) (lf 15503909063)) (lf 7852433461) (lf 1008901980485607470)) (node (node (lf 8412490009117514285188) (lf 900814488574951468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1761367) (lf 135253218738246) (lf 1761367) (lf 1761367)) (lf 3522845) (lf 123151745450051))) (node (node (node (lf 13221601413) (lf 92369446338588) (lf 13221601413) (lf 13221601413)) (node (lf 16308920467) (lf 131948912214070) (lf 16308920467) (lf 16308920467)) (lf 193520556802136) (lf 3506559)) (node (node (lf 774704907479523460) (lf 774706000950558750) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953559213) (lf 7969876222341210996748) (lf 12953559213) (lf 12953559213)) (lf 7315742763) (lf 89620801486878)) (node (node (lf 14563860629) (lf 109962437656630) (lf 14563860629) (lf 14563860629)) (node (lf 99135754527523827993837576) (lf 1998964) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16577773782) (lf 109955995058211)) (node (node (lf 101716168319113) (lf 864786790262161454) (lf 101716168319113) (lf 101716168319113)) (node (lf 8191327264458147414166) (lf 135255903092846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3506487) (lf 8264843985735028801552))) (node (node (node (lf 13355835527) (lf 783712100693688348) (lf 13355835527) (lf 13355835527)) (node (lf 134702859493557) (lf 8855446067257749012544) (lf 134702859493557) (lf 134702859493557)) (lf 1925283) (lf 107212048072720)) (node (node (lf 10671480967) (lf 7084360459103108497438) (lf 10671480967) (lf 10671480967)) (node (lf 12953575599) (lf 118756785979406) (lf 12953575599) (lf 12953575599)) (lf 1957999) (lf 98967322124340)) (node (node (lf 10478164998020038557708) (lf 131952670539852) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 59928551710789) (lf 8560172056890246201400) (lf 59928551710789) (lf 59928551710789)) (lf 208914994790460) (lf 105564055699520)) (node (node (lf 15771984011) (lf 963865983540953134) (lf 15771984011) (lf 15771984011)) (lf 123709622509769) (lf 3490125) (lf 92368641032208))) (node (node (node (lf 13490069641) (lf 85767544553500) (lf 13490069641) (lf 13490069641)) (node (lf 35737953558581) (lf 107761266884616) (lf 35737953558581) (lf 35737953558581)) (lf 16443547845) (lf 107212853133340)) (node (node (lf 10134659219) (lf 7896071241543333707806) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 134151425392676) (lf 1663171) (lf 1663171)) (lf 16175194349) (lf 94568939356204)) (node (node (lf 303139) (lf 7084360466799689891884) (lf 303139) (lf 303139)) (node (lf 130856783528078) (lf 7969885260326791331908) (lf 130856783528078) (lf 130856783528078)) (lf 3260675) (lf 963880277192015939)) (node (node (lf 1062952877763674252) (lf 8265006135112823734324) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 122060556353738) (lf 3408225) (lf 7379508356586416799760)))) (node (node (node (node (lf 1335443) (lf 6641539521041959993372) (lf 1335443) (lf 1335443)) (node (lf 4362461201) (lf 1080969471201902646) (lf 4362461201) (lf 4362461201)) (lf 778271) (lf 3219847)) (node (node (lf 86321394720907) (lf 8855446047466539712540) (lf 86321394720907) (lf 86321394720907)) (node (lf 1548349) (lf 135249057988616) (lf 1548349) (lf 1548349)) (lf 13282160193960349040712) (lf 783715955963707422)) (node (node (lf 30238650327047) (lf 963864889532268588) (lf 30238650327047) (lf 30238650327047)) (node (lf 1646665) (lf 129755526299716) (lf 1646665) (lf 1646665)) (lf 16443654324) (lf 900818886352863267)) (node (node (lf 10847144907794593103878) (lf 963864884029259820) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 65426780905495) (lf 9076897071433748742214) (lf 65426780905495) (lf 65426780905495)) (lf 3522847) (lf 1008923977362178134))) (node (node (node (lf 7231862348606289805445) (lf 1080956280015552540) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339638464533) (lf 900825484228100160) (lf 31339638464533) (lf 31339638464533)) (lf 106994141370981130044981282) (lf 734173610343907344)) (node (node (lf 9961448974183116652550) (lf 774706002963824670) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12684992669) (lf 129751768203276) (lf 12684992669) (lf 12684992669)) (lf 7315742765) (lf 86867056287774)) (node (node (lf 12416360585) (lf 131952670539830) (lf 12416360585) (lf 12416360585)) (node (lf 128106595147913) (lf 135254426697816) (lf 128106595147913) (lf 128106595147913)) (lf 7986815065) (lf 13086916662)) (node (node (lf 828755251310133384) (lf 1008901980485500974) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9076798001593970114710) (lf 9076897081329353392216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522875) (lf 6641539514444890226704))) (node (node (node (lf 7305658333200028598407) (lf 8264925057125391384604) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424759972) (lf 1008916274136907848) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7047258181) (lf 1080953530431176720)) (node (node (lf 1187857) (lf 7896017198347805163550) (lf 1187857) (lf 1187857)) (node (lf 1581121) (lf 118757188632596) (lf 1581121) (lf 1581121)) (lf 132507192090799) (lf 11275624524)) (node (node (lf 120958896808084) (lf 1008923975550238806) (lf 120958896808084) (lf 120958896808084)) (node (lf 12249052438445024641036) (lf 127555697705016) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 210014640652350) (lf 963875879145463872)) (node (node (lf 3020201997) (lf 8855446057362144362542) (lf 3020201997) (lf 3020201997)) (lf 123159866687688) (lf 3539285) (lf 6641602564839673528336))) (node (node (node (lf 1006739467) (lf 7379562406379015110684) (lf 1006739467) (lf 1006739467)) (node (lf 106115288703145) (lf 134149546344456) (lf 106115288703145) (lf 106115288703145)) (lf 7047274535) (lf 900827138327379996)) (node (node (lf 14161436819) (lf 8265042151815214858270) (lf 14161436819) (lf 14161436819)) (node (lf 97926681115943859833552900) (lf 118758396592166) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990771) (lf 1008900885470511148)) (node (node (lf 1351843) (lf 8264952087519248678956) (lf 1351843) (lf 1351843)) (node (lf 16309215443) (lf 129755526299716) (lf 16309215443) (lf 16309215443)) (lf 3514795) (lf 10939433036)) (node (node (lf 3154468903) (lf 8265042163909842763828) (lf 3154468903) (lf 3154468903)) (lf 794717) (lf 3514795) (lf 864770297587744784))))) (node (node (node (node (node (lf 1138821) (lf 864770298930003984) (lf 1138821) (lf 1138821)) (node (lf 61026049810471) (lf 963869282075836468) (lf 61026049810471) (lf 61026049810471)) (lf 761933) (lf 3342701)) (node (node (lf 11476787339) (lf 900805693018800156) (lf 11476787339) (lf 11476787339)) (node (lf 516157) (lf 107761266884616) (lf 516157) (lf 516157)) (lf 15638257863) (lf 85767544659996)) (node (node (lf 46732801187861) (lf 1080950779504328734) (lf 46732801187861) (lf 46732801187861)) (node (lf 1026930679425286276) (lf 108863999754296) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577880243) (lf 864786796906020910)) (node (node (lf 99517413531813) (lf 94563637575724) (lf 99517413531813) (lf 99517413531813)) (node (lf 64327403610181) (lf 9002983993249698086980) (lf 64327403610181) (lf 64327403610181)) (lf 3277077) (lf 117660831105100))) (node (node (node (lf 4630814725) (lf 7895918118056491204636) (lf 4630814725) (lf 4630814725)) (node (lf 7583670289) (lf 1080973869248479286) (lf 7583670289) (lf 7583670289)) (lf 14967038111) (lf 3473789)) (node (node (lf 95118293082253) (lf 864783498035593246) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094074925) (lf 1146892) (lf 4094074925) (lf 4094074925)) (lf 132506789159081) (lf 86865915330590)) (node (node (lf 10671546503) (lf 1008901985317683246) (lf 10671546503) (lf 10671546503)) (node (lf 48933166964745) (lf 127556637229126) (lf 48933166964745) (lf 48933166964745)) (lf 974903) (lf 107214463991860)) (node (node (lf 1035923583082487970) (lf 810743594062610478) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 119311441748119) (lf 129757942218856) (lf 119311441748119) (lf 119311441748119)) (lf 3326247) (lf 756690508969115664))) (node (node (node (lf 4765048839) (lf 7379472334386467536924) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740197) (lf 1008911876090331200) (lf 101716973740197) (lf 101716973740197)) (lf 1876131) (lf 810737552788455440)) (node (node (lf 9731956871) (lf 783713200205316126) (lf 9731956871) (lf 9731956871)) (node (lf 532543) (lf 1163278) (lf 532543) (lf 532543)) (lf 132507057873069) (lf 1008895937332641822)) (node (node (lf 118757323341960) (lf 1008911880922333248) (lf 118757323341960) (lf 118757323341960)) (node (lf 972888033719779464) (lf 135256305746036) (lf 972888033719779464) (lf 972888033719779464)) (lf 7852466233) (lf 123156241842230)) (node (node (lf 1400875) (lf 8265006131814288850990) (lf 1400875) (lf 1400875)) (lf 53332287348809) (lf 3522881) (lf 711647911599128592))) (node (node (node (lf 110510650499207) (lf 810733700471226396) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339772698647) (lf 1080981565829988428) (lf 31339772698647) (lf 31339772698647)) (lf 15906709733) (lf 92369916755996)) (node (node (lf 79724190736521) (lf 86867056181278) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115624304824) (lf 101165136543766) (lf 106115624304824) (lf 106115624304824)) (lf 16040911023) (lf 131952670957680)) (node (node (lf 1288081174635470870) (lf 7084333445201925619756) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 16040681615) (lf 8560262128882793775160) (lf 16040681615) (lf 16040681615)) (lf 1966272) (lf 1080969474624847936)) (node (node (lf 103915460010125) (lf 963869282075590708) (lf 103915460010125) (lf 103915460010125)) (lf 1558297154291384394) (lf 3359067) (lf 774698306382430224)))) (node (node (node (node (lf 1138823) (lf 8265042144118633463824) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260774) (lf 8855401024664405458996) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 15034196124) (lf 3482023)) (node (node (lf 15944059559947) (lf 1008892084881031196) (lf 15944059559947) (lf 15944059559947)) (node (lf 1564861) (lf 7969885227341442498568) (lf 1564861) (lf 1564861)) (lf 16040911015) (lf 1008895937198424092)) (node (node (lf 10537312389) (lf 8265105202209998159902) (lf 10537312389) (lf 10537312389)) (node (lf 15503794375) (lf 129754720993336) (lf 15503794375) (lf 15503794375)) (lf 958565) (lf 107214061338670)) (node (node (lf 99517413499013) (lf 864785692092792876) (lf 99517413499013) (lf 99517413499013)) (node (lf 102762974726248130400632900) (lf 129755660517446) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3391773) (lf 131948912148547))) (node (node (node (lf 13221568645) (lf 92369446158364) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 131948912148534) (lf 3691421747) (lf 3691421747)) (lf 1585320401457348696) (lf 3383707)) (node (node (lf 774698310208405636) (lf 1080956280149770270) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 499757) (lf 9002749775282748817420) (lf 499757) (lf 499757)) (lf 1080992019110232232) (lf 878307491057238046)) (node (node (lf 963857191810515078) (lf 98967321411636) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 57729259970569) (lf 1900648) (lf 57729259970569) (lf 57729259970569)) (lf 16577872102) (lf 105564055535670)) (node (node (lf 101716168335497) (lf 7896017207143898185774) (lf 101716168335497) (lf 101716168335497)) (node (lf 135804116164807) (lf 130857722298476) (lf 135804116164807) (lf 135804116164807)) (lf 3424565) (lf 7379400270195359711248))) (node (node (node (lf 13355786375) (lf 8264916049926136627228) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573461) (lf 1080969471202066496) (lf 134702322573461) (lf 134702322573461)) (lf 1892515) (lf 89619861962768)) (node (node (lf 10671480971) (lf 7895990176750040891422) (lf 10671480971) (lf 10671480971)) (node (lf 4228243487) (lf 130851414065166) (lf 4228243487) (lf 4228243487)) (lf 131957302050988) (lf 94569275613228)) (node (node (lf 1286173) (lf 1008916278968844360) (lf 1286173) (lf 1286173)) (node (lf 1925323) (lf 9076897053841562697766) (lf 1925323) (lf 1925323)) (lf 1693418338862694456) (lf 900825483422752832)) (node (node (lf 11611234443) (lf 963865983540887598) (lf 11611234443) (lf 11611234443)) (lf 6510288981) (lf 3424585) (lf 810740301567524880))) (node (node (node (lf 11342520453) (lf 864776894657511452) (lf 11342520453) (lf 11342520453)) (node (lf 93696104730989123407855654) (lf 7969624018563054534664) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16443613413) (lf 810737553593761820)) (node (node (lf 9731948680) (lf 7379562407478526738462) (lf 9731948680) (lf 9731948680)) (node (lf 680003) (lf 9076897045045469675542) (lf 680003) (lf 680003)) (lf 7584211049) (lf 107213926875180)) (node (node (lf 122058542669974) (lf 8264925065921484406828) (lf 122058542669974) (lf 122058542669974)) (node (lf 130856783528134) (lf 9076843020541638803512) (lf 130856783528134) (lf 130856783528134)) (lf 3195139) (lf 109956800512035)) (node (node (lf 846771849111306380) (lf 864790089602433076) (lf 846771849111306380) (lf 846771849111306380)) (lf 1827027) (lf 3490139) (lf 783705505637187600)))) (node (node (node (node (lf 1204363) (lf 756691609286066204) (lf 1204363) (lf 1204363)) (node (lf 4362461229) (lf 105558753935414) (lf 4362461229) (lf 4362461229)) (lf 6510338079) (lf 3449251)) (node (node (lf 42334217707533) (lf 1080949679992766492) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564843) (lf 129751499767816) (lf 1564843) (lf 1564843)) (lf 9076870068535266164902) (lf 1080971123422527516)) (node (node (lf 810733704834072708) (lf 810742502201393196) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 14430036103) (lf 1605700) (lf 14430036103) (lf 14430036103)) (lf 7852433461) (lf 1080959579020197934)) (node (node (lf 8412526037914533249156) (lf 900814489111822380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 65426915254343) (lf 8560262136579375169606) (lf 65426915254343) (lf 65426915254343)) (lf 3359007) (lf 123158389325908))) (node (node (node (lf 11074183301) (lf 92369446404124) (lf 11074183301) (lf 11074183301)) (node (lf 1089970077883973778) (lf 1008923970718318646) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 15101321433) (lf 3539327)) (node (node (lf 1171471) (lf 7084324430306089467934) (lf 1171471) (lf 1171471)) (node (lf 12953559197) (lf 9002893890470824935436) (lf 12953559197) (lf 12953559197)) (lf 16040960235) (lf 86866519416862)) (node (node (lf 12416376969) (lf 11274977334) (lf 12416376969) (lf 12416376969)) (node (lf 128106595147973) (lf 2015350) (lf 128106595147973) (lf 128106595147973)) (lf 7986913385) (lf 109955995164726)) (node (node (lf 128105521160357) (lf 900815587817996334) (lf 128105521160357) (lf 128105521160357)) (node (lf 9076798002144061571222) (lf 135256305746036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359035) (lf 756691608480759824))) (node (node (node (lf 11208417415) (lf 7084333436405832597532) (lf 11208417415) (lf 11208417415)) (node (lf 134702859460757) (lf 109956800544840) (lf 134702859460757) (lf 134702859460757)) (lf 1990851) (lf 1008885487810928656)) (node (node (lf 11745222791) (lf 7379508364282998194206) (lf 11745222791) (lf 11745222791)) (node (lf 12953575583) (lf 107762072190996) (lf 12953575583) (lf 12953575583)) (lf 7584210991) (lf 11274731555)) (node (node (lf 103914386137229) (lf 117659019165780) (lf 103914386137229) (lf 103914386137229)) (node (lf 59928551710733) (lf 108863999754296) (lf 59928551710733) (lf 59928551710733)) (lf 208914994659388) (lf 105558753960000)) (node (node (lf 8633859947400709554314) (lf 1008901980485746734) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15101272279) (lf 3375445) (lf 92368641097744))) (node (node (node (lf 110512261177481) (lf 963856087936057372) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655861) (lf 108860778528776) (lf 3825655861) (lf 3825655861)) (lf 16443547813) (lf 864780749122306076)) (node (node (lf 12013707411) (lf 8265006123018195828766) (lf 12013707411) (lf 12013707411)) (node (lf 1728707) (lf 135250937036836) (lf 1728707) (lf 1728707)) (lf 16175194345) (lf 94568939421740)) (node (node (lf 319523) (lf 810742496027377708) (lf 319523) (lf 319523)) (node (lf 130856783495310) (lf 8560181070686570725444) (lf 130856783495310) (lf 130856783495310)) (lf 3350935) (lf 963880284506996808)) (node (node (lf 8707709974640019669132) (lf 8855301945472603127860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1810525) (lf 3440993) (lf 810727103401459728)))) (node (node (node (node (lf 7158066364012550996100) (lf 711654506655629340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834159) (lf 109956263641142) (lf 7583834159) (lf 7583834159)) (lf 15101321431) (lf 3375485)) (node (node (lf 95117487743115) (lf 774711505488019486) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362575925) (lf 8560262102494514708488) (lf 4362575925) (lf 4362575925)) (lf 132506789404873) (lf 878297595452440606)) (node (node (lf 47832447049751) (lf 1080958479844114476) (lf 47832447049751) (lf 47832447049751)) (node (lf 48933166964805) (lf 130855037943876) (lf 48933166964805) (lf 48933166964805)) (lf 134706416615604) (lf 900818892459933748)) (node (node (lf 96218610196615) (lf 1008900880974053420) (lf 96218610196615) (lf 96218610196615)) (node (lf 103367511432038939215151174) (lf 127557845188696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178789) (lf 1080981565829988419))) (node (node (node (lf 1105927) (lf 6420241642551826022428) (lf 1105927) (lf 1105927)) (node (lf 64325255864357) (lf 7896107289032050409536) (lf 64325255864357) (lf 64325255864357)) (lf 1892581) (lf 92369916657680)) (node (node (lf 87420906365067) (lf 7895981169550786134046) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564735) (lf 82472901722126) (lf 1564735) (lf 1564735)) (lf 7584194637) (lf 107212987596830)) (node (node (lf 14563844233) (lf 900825489865244736) (lf 14563844233) (lf 14563844233)) (node (lf 119310502109321) (lf 134155988795496) (lf 119310502109321) (lf 119310502109321)) (lf 7986815033) (lf 117658683621430)) (node (node (lf 1044936279962468516) (lf 7379562416274619760686) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1777753) (lf 9076897090125446414440) (lf 1777753) (lf 1777753)) (lf 3350935) (lf 711647909585862672))) (node (node (node (lf 1122313) (lf 810733698457960476) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759956) (lf 1080973869248577608) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7852630117) (lf 1080943082922860560)) (node (node (lf 1140973581) (lf 8264952079822667284510) (lf 1140973581) (lf 1140973581)) (node (lf 4362592313) (lf 108861718052886) (lf 4362592313) (lf 4362592313)) (lf 16175194343) (lf 13087604812)) (node (node (lf 120958896808076) (lf 1080981569588297814) (lf 120958896808076) (lf 120958896808076)) (node (lf 12249124496039062568972) (lf 129754720993336) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 210014640521278) (lf 963877535526600768)) (node (node (lf 7315234853) (lf 864790088797044788) (lf 7315234853) (lf 7315234853)) (lf 778333) (lf 3359063) (lf 774698304369164304))) (node (node (node (lf 2885787659) (lf 864776895999770652) (lf 2885787659) (lf 2885787659)) (node (lf 12953526453) (lf 7231952413996934955016) (lf 12953526453) (lf 12953526453)) (lf 7986864231) (lf 89620667269148)) (node (node (lf 945853788350218387) (lf 8855337962174994251806) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 125907571875973) (lf 129753513033766) (lf 125907571875973) (lf 125907571875973)) (lf 7986913395) (lf 1080958479508570156)) (node (node (lf 1368227) (lf 8855247897879028072492) (lf 1368227) (lf 1368227)) (node (lf 14430134419) (lf 130855037943876) (lf 14430134419) (lf 14430134419)) (lf 3547567) (lf 5637767235)) (node (node (lf 7449468971) (lf 98961684267060) (lf 7449468971) (lf 7449468971)) (lf 6510321693) (lf 3539297) (lf 900799095143579664))))) (node (node (node (node (node (lf 1204357) (lf 8265006115321614434320) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 1008905279020630068) (lf 61026049777679) (lf 61026049777679)) (lf 6241755165) (lf 3211631)) (node (node (lf 13624270987) (lf 7896107269240841109532) (lf 13624270987) (lf 13624270987)) (node (lf 516147) (lf 7969876220142187741192) (lf 516147) (lf 516147)) (lf 15638257831) (lf 963856087935901724)) (node (node (lf 10182981059645083369476) (lf 963857187447930910) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 125357547602052) (lf 1507384) (lf 125357547602052) (lf 125357547602052)) (lf 16309182643) (lf 864786790463569966)) (node (node (lf 95119098552453) (lf 963864884029079596) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933972254741) (lf 9003056050843736145988) (lf 48933972254741) (lf 48933972254741)) (lf 3211543) (lf 123156241842252))) (node (node (node (lf 9463472261) (lf 8264852999531353325596) (lf 9463472261) (lf 9463472261)) (node (lf 7583834129) (lf 5637767222) (lf 7583834129) (lf 7583834129)) (lf 1826975) (lf 3506557)) (node (node (lf 95118293049477) (lf 92369580621854) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094074909) (lf 118756651761676) (lf 4094074909) (lf 4094074909)) (lf 1080992019110461640) (lf 107212987351070)) (node (node (lf 14429708439) (lf 98967321231412) (lf 14429708439) (lf 14429708439)) (node (lf 57729259986953) (lf 134153707094086) (lf 57729259986953) (lf 57729259986953)) (lf 7986667575) (lf 963869287243235380)) (node (node (lf 1035920284480454790) (lf 7379508373079091216430) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 122610110881991) (lf 130857453863016) (lf 122610110881991) (lf 122610110881991)) (lf 3326251) (lf 6346382602065745772560))) (node (node (node (lf 9597689991) (lf 774704902915325980) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740181) (lf 1080969471202000960) (lf 101716973740181) (lf 101716973740181)) (lf 1925351) (lf 89619861782544)) (node (node (lf 96217938927759) (lf 7084333437505344225310) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228309039) (lf 118756785979406) (lf 4228309039) (lf 4228309039)) (lf 132507057823917) (lf 1008893184392585246)) (node (node (lf 118759605059732) (lf 109962437689416) (lf 118759605059732) (lf 118759605059732)) (node (lf 1044945627757707400) (lf 8781397866791225835556) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7047159865) (lf 123151745310774)) (node (node (lf 3154485291) (lf 900815588623450158) (lf 3154485291) (lf 3154485291)) (lf 6510288983) (lf 3547567) (lf 8264852992934283558928))) (node (node (node (lf 11342520455) (lf 7896017197248293535772) (lf 11342520455) (lf 11342520455)) (node (lf 65424767508503) (lf 1080987063388209228) (lf 65424767508503) (lf 65424767508503)) (lf 16443580645) (lf 774708756574732316)) (node (node (lf 79724123619464) (lf 963857187447685150) (lf 79724123619464) (lf 79724123619464)) (node (lf 565315) (lf 9002902903167637831702) (lf 565315) (lf 565315)) (lf 1080995317913796782) (lf 783720904101576748)) (node (node (lf 1288081174635470862) (lf 783720898263105580) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 14966907023) (lf 9002983986652628320312) (lf 14966907023) (lf 14966907023)) (lf 1835200) (lf 1080969471201927232)) (node (node (lf 130304812884133) (lf 1008905279020384308) (lf 130304812884133) (lf 130304812884133)) (lf 1827037) (lf 3391835) (lf 8264916043329066860560)))) (node (node (node (node (lf 1204359) (lf 79170474967056) (lf 1204359) (lf 1204359)) (node (lf 1071952929991475342) (lf 8855446060660679245876) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1826911) (lf 3252619)) (node (node (lf 42333143932939) (lf 1080949679992700956) (lf 42333143932939) (lf 42333143932939)) (node (lf 1548467) (lf 8560181037701221892104) (lf 1548467) (lf 1548467)) (lf 16577781959) (lf 1008892084880957468)) (node (node (lf 12147990677) (lf 8855401012569777553438) (lf 12147990677) (lf 12147990677)) (node (lf 13490512007) (lf 134152767569976) (lf 13490512007) (lf 13490512007)) (lf 958549) (lf 963865988708352046)) (node (node (lf 125906229502117) (lf 7896071249239915102252) (lf 125906229502117) (lf 125906229502117)) (node (lf 102762974726248130400632852) (lf 130855172161606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3473693) (lf 117653516222531))) (node (node (node (lf 10000375941) (lf 864783497901375516) (lf 10000375941) (lf 10000375941)) (node (lf 12148170899) (lf 117653516222518) (lf 12148170899) (lf 12148170899)) (lf 193520556818524) (lf 3408255)) (node (node (lf 774704907479523466) (lf 6420241643651337650206) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 499741) (lf 101164465455116) (lf 499741) (lf 499741)) (lf 1080992018976014504) (lf 900806791725080606)) (node (node (lf 10134659209) (lf 98967321477172) (lf 10134659209) (lf 10134659209)) (node (lf 57730333745161) (lf 1933420) (lf 57730333745161) (lf 57730333745161)) (lf 16577872086) (lf 105557613084726)) (node (node (lf 128105521160359) (lf 8264952088618760306734) (lf 128105521160359) (lf 128105521160359)) (node (lf 135804116066455) (lf 134156257230956) (lf 135804116066455) (lf 135804116066455)) (lf 3359031) (lf 702640711807500304))) (node (node (node (lf 10134610055) (lf 8855211860285916020764) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447589) (lf 8265105220901695832128) (lf 103916265447589) (lf 103916265447589)) (lf 1990891) (lf 107212048007184)) (node (node (lf 11745222795) (lf 8264925058224903012382) (lf 11745222795) (lf 11745222795)) (node (lf 516143) (lf 134149948997646) (lf 516143) (lf 516143)) (lf 130307833233580) (lf 107213927809068)) (node (node (lf 1279072875734867988) (lf 117659019165772) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1663115) (lf 7305793459875714990136) (lf 1663115) (lf 1663115)) (lf 1693417238545760312) (lf 900827140743299136)) (node (node (lf 15772000427) (lf 1008901980485681198) (lf 15772000427) (lf 15772000427)) (lf 5973385289) (lf 3375437) (lf 92368640851984))) (node (node (node (lf 13490004101) (lf 900805692213346332) (lf 13490004101) (lf 13490004101)) (node (lf 93696104730989123407855638) (lf 7969633025762309292040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906676933) (lf 810733699330375708)) (node (node (lf 9731932296) (lf 864777994974527518) (lf 9731932296) (lf 9731932296)) (node (lf 1614019) (lf 1343524) (lf 1614019) (lf 1614019)) (lf 7584194665) (lf 864785697394393132)) (node (node (lf 122058542669966) (lf 8855220876281263800364) (lf 122058542669966) (lf 122058542669966)) (node (lf 122059348295822) (lf 9076897063737167347768) (lf 122059348295822) (lf 122059348295822)) (lf 3219847) (lf 109956800512067)) (node (node (lf 1062952877763674276) (lf 864790090139303988) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1827019) (lf 3318163) (lf 8264925050528321617936)))) (node (node (node (node (lf 1335435) (lf 6346391615862070296604) (lf 1335435) (lf 1335435)) (node (lf 3154485265) (lf 963875879145439286) (lf 3154485265) (lf 3154485265)) (lf 778327) (lf 3539321)) (node (node (lf 42333143932933) (lf 8265105201110486532124) (lf 42333143932933) (lf 42333143932933)) (node (lf 1466539) (lf 130851011411976) (lf 1466539) (lf 1466539)) (lf 1908841) (lf 92369916772382)) (node (node (lf 1237015) (lf 864785697729937452) (lf 1237015) (lf 1237015)) (node (lf 127008023044231) (lf 118760409858116) (lf 127008023044231) (lf 127008023044231)) (lf 16443654372) (lf 98966985687092)) (node (node (lf 8412526040113556504708) (lf 8265042159511796252716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48934106488855) (lf 9002983994349209714758) (lf 48934106488855) (lf 48934106488855)) (lf 3408159) (lf 131948912214083))) (node (node (node (lf 13221666949) (lf 963862689703706652) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 1080981565829988406) (lf 1482805) (lf 1482805)) (lf 15101305049) (lf 702640711203520528)) (node (node (lf 25840603766799) (lf 7379472335485979164702) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058221) (lf 118756651761676) (lf 12685058221) (lf 12685058221)) (lf 1071986469458493610) (lf 107212987531294)) (node (node (lf 14563860617) (lf 117659019165750) (lf 14563860617) (lf 14563860617)) (node (lf 110514274869385) (lf 127557845188696) (lf 110514274869385) (lf 110514274869385)) (lf 7986913369) (lf 13086851126)) (node (node (lf 128104447385737) (lf 95663149203502) (lf 128104447385737) (lf 128104447385737)) (node (lf 9076770979996205891734) (lf 9003056061838852423768) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391803) (lf 6346391609265000529936))) (node (node (node (lf 13355901063) (lf 783712102706954268) (lf 13355901063) (lf 13355901063)) (node (lf 134702322458773) (lf 1008916274136842312) (lf 134702322458773) (lf 134702322458773)) (lf 1990819) (lf 1008895936393117712)) (node (node (lf 11745353871) (lf 810734799445983262) (lf 11745353871) (lf 11745353871)) (node (lf 12819226783) (lf 118757188632596) (lf 12819226783) (lf 12819226783)) (lf 13503521126143666995246) (lf 11275624502)) (node (node (lf 103364630315148) (lf 123156577386580) (lf 103364630315148) (lf 103364630315148)) (node (lf 59928551661581) (lf 8560181064089500958776) (lf 59928551661581) (lf 59928551661581)) (lf 208914457788476) (lf 107215269298240)) (node (node (lf 1417261) (lf 8265105211006091182126) (lf 1417261) (lf 1417261)) (lf 14564384969) (lf 3391829) (lf 963862688898400272))) (node (node (node (lf 13490266249) (lf 1008892084880850972) (lf 13490266249) (lf 13490266249)) (node (lf 4362543159) (lf 1114120) (lf 4362543159) (lf 4362543159)) (lf 15369543845) (lf 864776894858919964)) (node (node (lf 14161191059) (lf 900806791993557022) (lf 14161191059) (lf 14161191059)) (node (lf 46734412161093) (lf 107763280150566) (lf 46734412161093) (lf 46734412161093)) (lf 16175177961) (lf 963864884028997667)) (node (node (lf 352291) (lf 810742496564248620) (lf 352291) (lf 352291)) (node (lf 1071978770662473870) (lf 118760409858116) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3416479) (lf 1008916280780783688)) (node (node (lf 1062952877763625100) (lf 900818886621462580) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6510321749) (lf 3473761) (lf 8264952072126085890064)))) (node (node (node (node (lf 1089541) (lf 7379409283991684235292) (lf 1089541) (lf 1089541)) (node (lf 7583686673) (lf 109956800512054) (lf 7583686673) (lf 7583686673)) (lf 1843423) (lf 3391869)) (node (node (lf 95118293049483) (lf 783718704742776862) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362575917) (lf 7969633027961332547596) (lf 4362575917) (lf 4362575917)) (lf 132506789404841) (lf 810737553727979550)) (node (node (lf 10256777044238822162438) (lf 810743601713020974) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57729259987013) (lf 134153572876356) (lf 57729259987013) (lf 57729259987013)) (lf 16443539636) (lf 98966985867316)) (node (node (lf 127005338443943) (lf 963864884029325356) (lf 127005338443943) (lf 127005338443943)) (node (lf 103367511432038939215151126) (lf 129756868477016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309861) (lf 1080987066810892384))) (node (node (node (lf 2617319431) (lf 6641602571436743295004) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864341) (lf 8265042170506912530496) (lf 64325255864341) (lf 64325255864341)) (lf 1925349) (lf 774708755769425936)) (node (node (lf 96216999387275) (lf 8264916051025648255006) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362592311) (lf 91268994875406) (lf 4362592311) (lf 4362592311)) (lf 7584194605) (lf 963859941058854942)) (node (node (lf 14564139157) (lf 105564391178304) (lf 14564139157) (lf 14564139157)) (node (lf 128106595131529) (lf 134156257230956) (lf 128106595131529) (lf 128106595131529)) (lf 7986683961) (lf 117653516083254)) (node (node (lf 1044928033423917192) (lf 864786791067549742) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53332287348821) (lf 9076897093423981297774) (lf 53332287348821) (lf 53332287348821)) (lf 3375425) (lf 7084261372214724771856))) (node (node (node (lf 1188989884648439812) (lf 7084360458003596869660) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9002839869819446395028) (lf 8855401035659521736776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7315693637) (lf 734173611149213724)) (node (node (lf 1140973577) (lf 8855247890182446678046) (lf 1140973577) (lf 1140973577)) (node (lf 1441187619047702584) (lf 118757322850326) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132507192058031) (lf 117660831776854)) (node (node (lf 1302559) (lf 1080987067146436704) (lf 1302559) (lf 1302559)) (node (lf 12249124504285601103884) (lf 130854232637496) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 210014103650366) (lf 1008911880586788928)) (node (node (lf 7315234829) (lf 900818886352879668) (lf 7315234829) (lf 7315234829)) (lf 761931) (lf 3408215) (lf 7084324422609508073488))) (node (node (node (lf 9597722763) (lf 7896071240443822080028) (lf 9597722763) (lf 9597722763)) (node (lf 12416622761) (lf 7305739390291907379208) (lf 12416622761) (lf 12416622761)) (lf 7449927719) (lf 85767007789084)) (node (node (lf 1220629) (lf 86867056361502) (lf 1220629) (lf 1220629)) (node (lf 125357748953282) (lf 130853024677926) (lf 125357748953282) (lf 125357748953282)) (lf 16577896691) (lf 810743601377476654)) (node (node (lf 1400995) (lf 864785690750533676) (lf 1400995) (lf 1400995)) (node (lf 16309182611) (lf 134153572876356) (lf 16309182611) (lf 16309182611)) (lf 3178761) (lf 13086916684)) (node (node (lf 3154436111) (lf 963869282075770932) (lf 3154436111) (lf 3154436111)) (lf 6241820749) (lf 3195235) (lf 79170474786832))))))
set_option maxRecDepth 524288 in
private def p20900 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x122e24583188c4311bc182461587da0fc41b7460d869e0072300c09b003917ee210816e8bf3102c0ac45ed89ea12b22f5cc55083e328a2c2c585000117a623284a68927124c18c45e7890a0c622dccc55083e16e224dc47b093512be2578c1a8b8f14d431542fb85ce0bea0cdc27317f905d60ba819a81a30b5c06845938b8e164a2d3c5fb0b4d174e2fd85f88b7b17ec2e941c98b7a07222e8c60d0ba1160e30685828b9b18542e645ad8c2a16b22b9c6210ae50a2e310828a8b6f18b42db45af8c5a16ba21dc60108750f962f483e48bcb17ac1f245b78bca0f922d3c5ed07c915ce2f383e4851716dc14541c98b4e0722000c573000115c62b88000994f102c635460980ae1822645c2f119150e9617a83a48adf0bbc2b74c0b85a6302a625c2ef189507560bf81d4834b05f40d2419782f6065a0cac17b0329064e0bd8192834705f40d1430185de0c0218cc2f1063108d60c0823487030bd41c0419182f606425efc2af17bd329602a8c4489af123c26b4c3580b230d22d0c2ef0b410936090801c83ef093414c41f183e20a440fb4ca387d60dca650c0150151327e1f385b987d60dba128c46f04a116462c8828b0bf616e20d3c04b02fa12340d341ad809606b4622449b82ea0804276849a98a3104c6284c9d87e20eea248c17d09220692622c17d1889175e31085d6991b03dc1f942f985ce0be202fc46d18650086010805e819f033c00e461b82ea32322f0c39d07ca178430a85e88c17020c1f9460781e2047a2c4c0570b1117fe1b383f289af0bc402b83af06310dd626b843b0c0e186c2ff437186e20fbc1ba45a589ae16942de860a8b6b18b42da828a992f121464b4c9b856e098228fc17d0a3d0c1617783048b53120c25445a387e20fbc1d843038b52168a128c2ef00660c0a123c251048e0a622c4c48505e20ce42c44c9788d2325a64cc17d034d325e19a84a6992b022c0774c93819603b2648c58d0b2d323e0aa81148913122460a844f09cd3236100819a8773113c28b43b7876e0fb41dc4c8b891e013418c460f88ce12aa2c0c60f0b01182622a84490b130eac18c42638c12162212fc263051e097a644c41305a21574643cbd102c93216211830b076130c620e84388a3f0164618451b82f600c40c844d18a3e110428d44cd89a210fc2664c8386ea0db404380d8990301fc0544c7f819a007263ec43d087e139a63dc4ff182931e603f80d898ef01fc056453389fe1472297c52f089214ca624c2ef189106a60be8491035130f61698c3c98e70f9c6394c75883e10e4639c3eb06d90c1e177830698e3102c62a45bb8c6a0a2c2e385ba84df09bc31885b18c2a16c2637c2ef08e60c1a61bc2d7186d31b616984e698d7108421c4c6980fe02aa633c17f039a0072632c2d305c92f7606280ec96d3004422c42ff85de0bfa2a0cbdd0a8615045b44bdd96de151c5dd4b6585de00b4183462b8a7214dc5b2461982fa123422c457f97ba15fa1d2c0f9074a0e02301c5110a1e1fd224dc49b03362f7430145a98c3216a22eac62b0c5a1752631c1cb041524be288850f125d31861c68c5f8c46176630a85d898bb12042544c5b8a06145a30fc40918b615de30f85770be610b262dc4090aa1316615082de8c27188c2a685798af2184a62bc3fb0aa1060e0b981828a03140428b4c55883e10e2280c50107e5170e0e5808501b102ce55280dd158902be057800501650f7e15684c10aad0d7e2fc85fb0b850d761ae83df06bd314e1fb83cb085515be01b83008adb00042b7856c98a310bc627c55f189b2f3c2f84c4b88d20bfa5d1cba316b22d6c29d8b6297472e8c5ce853f17552e8e2a3853d174531262378306987f072c0f645a188ee00e418145758aea16822cdc187003915f62cd842f0afa17f22cacc3f0b29311e2698210988b12440d34c4382fa06a25e1c40b1785310606b8210987f18b42f84c3d8396084261dcc2d085d30e61408c0a986f109c06b816e986b05f424981a88b0b18242c24c3389fe145a618c493034d177631685dc985f16342f94c2d97ae17ca615c5dd0c5a18722f1c5fb0bc517be2bc85e08b930ad40ae459f8b9217bc2cf4c2985663012613c127029126f616282cf1379309628882a90aa916ae315862d0b55308e0e5820c9843120c2534c1f8a4a2d1260ec4670a3211242534b0b887a14b2257c4af0a82150c58444af9616151459b44ad895a10f42574c1b961e2ce42a38b3c983315ec3134c17811612e46024c15891214b2609c2d111c12fbe1558bee98232f3c30e4c0f8c5e30365eb8bfe98170acc1724bff854e2ffa604c28105c92f2613e8bc8980f05fc0c08298980b072c0f94c038a7214dc5844c018a6e14d459b4bff881214442aa4bfd857e2f825fdcbe905bd2fe62e0858d8c4216325fbc185056e07b2068c0d102dd2fd617982f507e52fce1e18379071d2fc61bc839e97df102425f855697db072c15b829897d710240a74be997ae17025f3c2b917cb043c0ad4be3856e07ca5f0c22d04dd2f7e20485548b3b16745eec6190b4517162be85c497b70b4c2b24bd981e600725ebc6210c3d2f562df8bd38c5a16525e8c6330b3317ec2cc4bcf8c5a18aa5e6c08b03e52f2e13d8bc985620b925e3c2b703dd2f16315862d0b7d2f0e15d815c8af715ec2c8443380ee052a218c43307ba10c25e0c34d06d9) (ReplayFast.packedGroup 6 0x377e0c281c29b7f108c1b94dbd856e063c26fc1cb03dd136e26d84df08b134ee1658d3a9a5f37bc6974d63854636f262bc41318ad35361678d4c97e310445f84d218572348268fc2b71a3d0086197802085f3009417c41c982ee0722676c2ab1b7d337e20d8dfa99ab0b2c6764b67855e377a316c2ad1ac517ee15d8cde8a830b542fd45358a8214d429e853b16cd035e21380d6892706dc66a433f867e18b202cc0590925380e1688bd3179e380a702c2d51b69380e20d8dfb02ca148408b83b49b7f101c6df4e018b4209440f64dff883618745e98bcf02ce37f61018d769bf70b442ae4d71855e10242c68bd7029e35c45ef4ced882e33b26fcc4031b4537de20d8bd3179e376e0b282670ab905c62038dda81af0b5c06b8170875b123c1d683189beb104c2164bc385762f0a6f9c19f08b208c45f64df1845e344a6f7c0a51ae5067e0cf84df1845140e087827f04be0964281822f08b2137c6894ded852a37ae14681ee820f01ec011810698270b2c6094de9884e379e064816e9bcb10b4626855c97e30efc5f84de3852e0a3c0c281ee9a270834108807f1a2533fe15b8cff04b537861518cfa9bbf10240a8417582ea0dca6eec57d02cd376e049815089370f3451d417598f2014c1b6403f807e05d20f3c47103ce064a22dc45b0652126a6ecc2810375375e012846303052da60098b689bab11bc01983069ba730ec2ab4dd18836059a6e7c409055e155a5eacbd505bd16160ff87ca820f16140834dcd85e20db26e5c8090f5a02643f04dc9890e12a2683c41b1a0d16762ce861a9b8f11bc17f4619889e133a25ac4b50c31111e22384ce93271f8442280931325245611d89149b8b10546d44dc380ea12941a34dc185860b7a6dfc09902a136f61fd8bfb0aad36ee0e882109b73104c6a88c4d085936de224843d0a3905ae212812702d536d6212812702d936ce1fe8da29b630ff46d18daf985e10b26d6c3fd1b4636ae617842e87df0fc41f783b49b53059c6d3c595085936965e78bd305a235dc0b384d3016a0dda64ec423193a0dda6d1c2ab012205426d0c43d088e367e26784f89b3b022c05a80ea80c7018c0764d9b821e097a6ccc07101dd084e211831506ed083e1098295041d35ce15c8d729b2f0fe41efc57707bd365613c827713bd364e1ea8c709a3b11ac0cb4cf58aba33d413c8d1c9b23148c6af45df8bbe363e5eb8cf89b1b102c5f34d8b816a17aa6c4c4d303320b4c1064d8787f630926c2c1091b070df407e4d8185a630226bfc02900f135f602881a29af7147c1b84d7989aa35de168841b0abd35d61a780889ae7043c0ab4d7181fe346a6b7c2d3179135b620285568b77149411685bb0ab903d628280f49ad7184c5ef4c47816a311a6b4c6310c4617941ee8556919314944648d091acf13542ad4d6587ee0f342154d63898210142ac4d61880a0f7a6afc37907860e7a6a4c34f1a91357626384c508b134de20b8d369ab7148c6acc2c50ab9355e065820a9aab18a467c4d53830a08bc12c4d5188261792697c2bb014a055c084810d00c201c46338d2e8bab0de41e18523071e17542ae4ce588320b442918ce519f1352e0518d4a9a9f061412c4d4d89aa157a6a5c09d0039352606080889a8f169c3134d45845a350e28a8d289a83106c2f245bd8b7a0d625e1c40b1786056c017809f0212007269fc19904d934a61548d289a7b12340d24d3b8a4a157467a854a9a6b0aec69a4d3989c208322edc5930bb534de291855c9a6b102c66f4d33879a2212697c0a51a5d34c630e8c249a5f055c0f981ed021a34aa696c1ed1a5711c40ca4d29848616b4693c6230aa9349614080670291348e15784090972155a690c10f04b9347e0c2825a9a3b144c2a64d1b8a160972510c525144134663178bd717be143c52e4d1787d2315268ac3d518a9344e028801c9a230f54687c31502520eda686c50f0a2227e262bc5e50a1e18bc5eb8c569a1710046124d09859e0b444644ce785ae339a218c3c70861341e168855d17a2059a682c62f1a072f5c6124d0184c233fe14b81ee99fb0b9414a81ee99f71004287855499f3143c5ef4cf79822155267ac5790c6133ce60885e499e317641c64cef881632aa676c5290ab9179616585250ab9163e2f2835886b7163c1ad4ceb854a0ffc04c8ce9820a054a673c0c70bf53396608855c8b1f17442c74ce38bc618ca2dec5bd0c4d33862bc854e99bf02940ae4cdd83da336e0e784c8832300d40c84cd98816172266bc40b02b933562358cd38056064a5fec33b17f92f660278bd881eb03d411a420980a20822668c0310325323e0178c8e999f00cc180447788ee00e418341d583aa0a62666c3a707460fca2f2c5d10bc917fe1b185fe8c3711fc30d4ccb88ce129a664c3e70769331e15b8c04998b11ac19d84850955330e09180fc998311ac0c94cbf85a62f2a2c0c4810b0132f601581f085f3118c0c1859f05f132ee15982e5052a07ca65cc02b032132de213816c804300fc0104209841212346214cb5885a15cc2f94cb387da0fc41b94cb1888e1322657c48108ca13c42544811878e0f34408457188ca12a205dc571017532b624184aa99570ad40ad458189ea129a2b8c5810ae132a6210816a8adb01ec2b64c1b805a0c025fec04d0bcd18b6016847a8c57109c0b5447b88d20c120bac47b02e9)) (q (ReplayFast.packedGroup 6 0x39565e78d4084970a5c12581ee8a9b14942a64925858e249263fc2b7031a31fa70cc2b7031a36f2278c4831c3214b2025c04b04fe397a025c04b09e20b4c03e8293056e397c0c28d1f04b2142c72a4e5f80fa012c27882d31289397604f80889cb70abc0b84e4981a618aa6f8c5231a0d2b261578bea89e3159c13e8563009637c461a82d5052a0adc06d84f1030a07bc27b84f303862b241b84e37821e050a6f8c04b052a0adc2b184f1030a07bc27b81bc89e324e402582d509e135f66ae8e3708b12b260238e208097012c72484e1009601f45648a191be223d420d82d10396084405a8d7d02cd39265648568990f0b4420d8c871aed2b2613e8ac89be330dc0254cff8a4628d2623c2d119fd2b26605804a958309fc4a2404b809609fc03e8ac112892b0e3148558958309f40254abd815607b2529c16d009e05ba089c2b70226029c0ab49c58c3a2f3c66a476387ce0fac1bb45038b8631e40f944f18a0622ac243c5251a0d099e18580f388460db2025c07d1c92061407982b705ca271402581c3090e310c028805502d223d405b8ac4809703cc0258df11c9206c461a82b705ca28644e280db00da01dc51f8e5b11ea388405b8ac315a22b24560826706462af409b8ac681e70adc1728a19056e0b944e28e49030a06f40dd876301b601b40338e5b11ea388405b8abf1582087c100826514a62b3455e84f101e6311a72dc75f0ec61e82724c2b705ca25123cfc4230f3d391e3178cd49c6b03fc12c4d55855e2fac2c98d549c57011c03c800501b1389e1c083f29c3f10641688cd5023a321a70dc2cf1a6d386622084a88f43109c0b687a102dd376e1668dda9b7b009c0f64cff8396082c61180b509a636f46e8418f831e33fa70ac2d505c9069e10881a70415384e0258c989be7070c0de8df1809606a26edc4d5049a36f65e88d769b371484269855a9afb16643198d409acf072c4ed4d3d898e36f24edc2d713b531fe05381ec988f319c0f74491892234f461a81a31afa015464e4c418c2a0eca5f6c491186a068c02a83b681e708bc079825897cb0a8c2aa496d917e09344b649db89c23102492c5251acd0816102855a9223049c0a3489b830a07c23d0c12101a51e7e71583b28f370c2c1a246e38316097a370c11104b11b26150817080fb01f4138827f05460b1416f85c117ae3922281c925016e22aa26dc047009e0512262c13902d9130e707863486bb0d744c440d185260a5c6f8407d80fa08844c48277160d02360c08e3280fb0234151807d098a043c1138e130f3e1e8426180d1122208ac51c44c580fa02340e582a3113501f6046807d021e0b140e582b70546136c0c28bf70986366c0f78259014e1874314846d098a06041498bcf0b8a140c16f87491bee33543648db50f35136e15186e10dc624e44a8840501a222ac115855509b6142c1498d2084570b1411544db821e254420286e10aae155425c850b1b7a348411884da81a30adc16b8d7317ca027c05383e701a22fb400e46919aee311c6e8407d89d20b140e582b7054601f40c28bf703de022c25c84c5098e22342ab861d0c4e18a42bd85c516ce391c16f86910d1a37dc6f982d7104d01f616281f9054620e449c807d18fe0b7c317859719aa256c06b88ab0836376a06bc12701ad136e26186e313b6136c25c8e349bf70d5c5a8489b844e384c70a889b17ee12e4204808b0aae331e60c8b6698ff2f5c2c6840916ce155c04584b9198d276e2ab84c3080a2542046c9db011a389a1aecd41117d093620d8e1a845718743148df71c1d0726092824c811b0adc151808d021e35cc045821b139e275470c81851bf6130c12c89c90c4a378c17b85d109720d72046ce1f09d2086c04689ba80fb102415b81d70b8208ac2c68bd716ce05c45ef855700fa11740e44605808e01e2261c2b7030a130a046c85b08120a8c13b82df0b82023472b450d92da382442d40d381a631fa261c25904be378c28584b90aa512ce0c281bc851310242ab408d8b822f5c2c682b703ae216c5ef8b6702e208ac286808d039312cc0e48605098508ae2e085bf1ae208ac2da4205851208141364e59859a059a72bcbd70aad033e06a80ce97db08bc5f64e5581fe043c4408e5388120abc725814e9ca30f5c0a44e4f877a0522726c18d0222097a725cc1917bd39266f089569c8f21dc0b88a2a9c8b31e40018c769c87145c12d4e418a2e09726fdc4a51bf5276e10d822713b538fe14b829104b538f6085801c9c7708c42844e3984b6097401a8192911b1014204888c9c6f0d3425b4e3583960adc6118211198e07bc0be807f00a206140c68c9917da112c719c22f003938b6716858a9c6338242c9862919f2292a717c2ad0812382460c85569c5b2f4c0b34e2b87e20db2711c20d1c460842056c15b015a0572714c10f04c1389e10d822112d9387e1608e1e9c4b17045eb8de0988b01446224e2380a23262056c02f015938862e18c7917ed387e15f89ba9c3b08c414c4e1b816e059a0b0c11d02c114c6220843d0a6107d60fa82609b9b0bcc6e64e198436249270bc04b0345091612282989c2b0adc10d82271c26276c0c284de9c27089c4af4e11857e2fea707c5c505bd383616181669c170adc0c28de304c135b625e8d6c9c1310246d14e0797de102460c8da283eb0a5c0fa44d989b2137422c4dfb80ee) (q (ReplayFast.packedGroup 6 0x1b9a238c47119a5330e1178cc2888f10f42234f2d81be29da06cc00500060362795c2b704b93ca60a58149021604b26fdcdfb16b934ce1e88d329c7b00bc71e4f2782fa06ea186c4a50386070423b830d18853c965c48b9d064e2a42680c2b71a013c8e149828d04c13c860148e3c9e3f08bc130489d913a229201dc111007530ee20a8c3a9b4f013401580788b2b16540b2461f90221ed43ea861f0f49208620a8da702c9181604a80911041093e0158604848b093c1224f1d8222042c06941f5856e00cc01b81f49e372a940708a769e330a5c14882609e2f378c13f8d1e9e2b0f1c1e68a4887030c6422483809e27042c08880ce9e2308bc08580fc9e1f049c1eb83b28c3f1054287861e9e1b0fec5f24f0b842e270a48bc7cb122d38ce6038e3305313c260a5814307560f6a259c27f09652bfe10181ff15fd3be62e9842e9023204470ac30b10170f341e8880a92430f344078d610fc9245e4908ef9122d244e67f8e1518b611b423384f88f97244c3e54f07889210f428b4f0582f6390e0c08e42913f1ed4452821b113d390e22b84451c853c0e6f082a317f53c065eb8d609dff10541618ddc9dfb0f343e24efb97aa059a24dc3d109353be610b87d09def0f343f24ef5879a23fa779c3e901f9227644f8215113936a620a82c31b510dde1f8837689ff097427f84748f973bcc3e549138442086c4894e41878e0f444a5447588ea39024b2c2ad12c93bce10a87c89de303240b54eef801e000c08a451d88aa110c28e4eed80e203b2695c1f3006a34aa774c41b1dd22ffa765c31307750a26157858d17ae2d9c144808b1d953bae6a68c111ad93ba66088d4c9bcf109c16a8de68aff30442ab451b845a3b4201fc51b0322055a010c03f0afe0082503c511140d2da67668b6908b13b9e0538ee5821a055a771c015001e03625b4cb6900320362770c36906853b7e0de81bb00ee129a70bc0d5041d33a6153840319d1068e0d18e1700aa050a76eced71a613b6e72a8d0a996f0b5465b424d859e09320cdc1170335016e18a805a9db30a8c2ab4ed785523aea731c0d31cc6007276ac37d07e53b4e348861c9da3071c152828a99e7101461245598552156250cc0b506e123d64f988f5083628646798d0b14953a6e1538e9a9d9f06240de4ecd802e004406c4ecb897207c2503c50f140d3a061578e808a0f141c1be82349d9309cc7414e8d85a60acc7464ec7978a3502650cec7194227ca763c27904ea2862120c22d0481328e1f38ca29ce70b147394ec586fe1422761cdb50a5d3b0611982989d7f005400380aa8d232f4c5e786909d7b0a747554ebb845a081275cc30b06913a761508e9c9d6f0aa46b64eb59d0e3064685423f855e08fa759c18700da070a31acc191cb508fe3178635047e383a758c17b02fa06f2757c2b318113ab601380aa98130b5460442058a4a0812755c2c51d313aa62df8ea7979e34da69fc525059609d4116841b19be341c2dd8631016a07142d88d3f04153a9605a8d069d4718bc69b4ea1872e0592650c27713cd323e0178ca1191d3a7e27f8db70a593a761628e9b981a170474cc27905bd08fe157823e9d2f0b2c294826f19a93a560e58c051d2707bc0188e9188d60652747cbd306b93a360e58c170c5e165c3484e8b8b2618a46124e8997fe304469b4beb88d607c211fc58d17ae2fac11f8bde9d0f0a9c2018105029d350e20481051a853a162e08e83857e0b7a60bc2af081216345eb8c168d230b443484e819cb630646b64e4b8a22392a60bcb67182e155a73fc4091cfb34146a04e5f88ce1462561c409055e2b0c5b34df7802e00240554cff806200bc12c496d8a4a33fa370c96d0b7d062e0c586e09ba3106c1688164948b0b446fb435d85a23742186c49d061a0d1a025c35d186e012a4c8c4e50056096203ec10f0a1a35ca025ce5f009601f44c48221143101f672f804b00fa264447a8a4b148a143c3168e559caa187272fc27d1cbd39ee2338517089212a273cc2b118c9397e2b38e5f057231941ae4e5f8096397c5e4835d00960b4c72fc07d1322286447a88811cbe382273bc46b08ce097a620c423188139d626980b5041d35ee6bd820e8423084430e4e738986157a738c17f02fa0832272c25908ea064a271c4e309ca1162108cbcf042239be2698d7684230b245e98bcf1ba209a405a85b5038a0842730cac100aa082a134c2cb0836337c13481649c2b00bc018825e95833984108435d9c2a0d7403e8ac09c2b09f41ae4cd189fe2c2c28b4b118a4a2c423c5cce30739140612e84750a011e1e3c3878b0039143623a8cd104b10d76286835d0ace0ae470a435d86ba159a690cbd719f5273e30e8cfa86bb143408782b900960b9414982bd06ba348423a82170a2e273c4dd844f09fe130429284cf168111d612c847504b938c612d84711c7127561568cfa92db2f3c66f46e382221b8a286c50d10b6012c10b884c8a1b01f42864205858e2f3c2d782050b691436025850d1c622642286c2b10a1a38544b6450d809614342c9862919f22752736cbe917bd0e7e2938379078604741cf4e6b8af618ca725ce4b1c1125b602582cf042e0d764b685990c660d72734c2d517912b0e2c98ac283ab021c1a681d497f32fe416f4e6796562ccc1c28b149ccb31e40018c689cc704943154e6189ca32641054e5f8b16) (ReplayFast.packedGroup 6 0xd4e1e6850f080a0de42088d650be217cc2eb8bd7071a15441a985b681a308c427180d0958f0b4469b4ac5853a3a6254fc411078e10b2536c2a7029d0e7e20c839e82c30b240b046e384fe1b8a446c3fb111920461198ec48faf39c468947bd883636922eac4170ba916ee16585ba8f730fec6e9469d858a33d2306c4430955170e16589b289cb0a842724589819203b20c7c467031d1436167869c8a030b046ff44b78826313c216436b888611442674057855a1552001c05709ea1624001827f04120702001c429096e162402b836b06ca000c06080c509e610a42868567056e3cdc6f78bc919760a4c2068bf51c7a1402286c5890006030406284290ace0ac45e480ef052633fc286810b1e0a007422a84431c6108ae1158d608b1303b400143c5878a1dd41df87708077063401d45858546395a1e2c3c507961e4202bc42900ae159a272cbf902a10c360858c7680af000c158827d1bce03bc076807f018a015c0a58f291e0a399471e417587f610b202bc2b1000603bc13e82e5052633fc07680c51ade10a402b810f1bde13941868f0880af0ef4158800301de09f4172829319fe03b406282bd00fe379c1fd80b11e0a02d403f85c31c7a09640c28dc51e89000e02b84e100061ef40ba84d3077a0fec53f8413085a17c45e787b8893b35c45b382971799015e21484b700ad0fb61618c5880af10a42b3805707da07040ba82b105ca07d41b843ed80060ef40ba83fb14fe1f2219cc05906e1069605b8e5880af000c0ba8429061e12142c483391e8e050c088810b07b6015c2228f270955015e1788dbf062a1832001c17500063d1c79e8e7900ae13d426e8ddf034a29fc1f6880b10220d221f6cac70b0a2bea187c4f506e1015621183b280073d1c0a5810b022205243de817514da3cf41588f05061e0fb4001842302521274306836e8007052c08781491e52015400181c11c821f5a187c34906160c3c79440579e8e052c085811102921ef40ba837105e2015c79e82b11e0a00741a78dbf1e5129b60ba84f506e20fb653f881116550dde1f683768007003400180a88b2b165421747d794da1f5c3d287d519ca1ed2537c4151b5529b65368a6f01c22a7a54ecca5076129fe7968ac4896f09f42b341d383a612da53eca7d063e29fa546cb5306422d5a0e7c459039e35f2543cb73150e2a3454e4a6d81ba037c5364ef99df218ca7a5c4c115753d262098d5892270a4c146825a8f7b109c0ba842902de0b542b3436786ae2a920bac36702ea13cc79e82b704fa0b9416a89128f7335dc2af87b9058e1ef279bc17b1e6d0d9e7a3817509c213d479e82b105ca082416a81c11c8a3c6c1b34f4784fa3cf27a2cdb9114539962118dcc9c6f36e43de4e21865a2dda489c2b704fa302c65d85031cca013c71b449d85ea1154225852d076105d67a18e2100a631cc0ba805101aa244c79e842904fa3d1425c84f703823c24732849c9e8b09f465d8be71cc938864898f3d1c4209f46054e2192260adc2818e2118f212e424ecf1b09393d0e7348f3c9e8315f41ae424b856e0634726824b04b13cee17a8455089614b41dd4b83854205425b9cb7317060c845ca4f3782fe07ba77bc58d0b82330e16282de951b0c7c5464b73864e0cb45b94c7786fa330a490c9211086086c41e49218442085c42a49138852159c1588c77181209fc0ba80b512263c2478d83fb12423bdc79d8ced1e6e1eda676cced0b2618a46b04f3b9e6e1f0a77bcf370f4524864908ef7079a189c3d8880f0af633b2784c27d17ce043c7848c7298ef05d4214856704fa31da79cc1dd03b62aea1bfc37f08e93cce6b087b69c73168417f856f08e6097a718c5171c7131de2b382b10ace0b941498f3309f238c41dcc46d0772133a489c91318ed3cce79984ab1c72112428b4f3388ce11ac12d4de5882610ba6d0c3f71b7112763ea8c570f9d07562f38da1063105d60ba84a503aa0d1c79e827b08ee070a0eac175094a075479e41f585a630d20eac27b03820ac46c08c34807300e40fa417582ea075424e87d3868e312427c449d9e7a127415b81d509ee1f4c5e4829518d207ca670c52510e92f061e383cd120d1f4e0ba8c7317cd092e15b824a8beb0fe41fb877e8b8737146dc86a6893b07540ba849d068e312427c849d83aa12746408175016a12841838345077a3c6c79e8bc905aa104c1fd87d2893b0ae40ea817518e631dc0ae41d582ea000c0ea82b7031a12741a38349006600dc0f68297052a170c12c8427098912760ea818d056e05d424b84f703e207bc0178033052e34041a282590a160ef413883fb082610b467085f483ab05d40ea834705fa00dc01c8f3d1b3e113c28b827d04bd07562148175093a12840ea8d6f0acd1f4e21685f10be62f4c2c6835d1e650756004800b01b2109c1b68bc108b208c42b382b105aa07523e4cdb90f9d187e2098de486cf1f4c3e487d51e721f3a0bacf3b06ce0d8c79e8f4109722f2416a82d302ea3c6c30f4f41856209f4782830b00a60bc427c833904fa052c78e8f289e7f0ff41fb87b09c4f08bc71346198882186279ec4290acd389e1188e269e77014c21482b9021e055c2b38bc905aa0b4c63c4f398982315a79bc2d11b893cd61518dc09e673ccc3db4f2782f63c9a799c7a319da1f0a798c093102d3cbe7978643042a18fa797c2210436)))) (q (q (ReplayFast.packedGroup 6 0x2bea1b6c3c505e20bcc213836c8897148c34e400b80161d5c22886ad05a201143a483f700160f1417883cd1b8a208430f80b5022e1484291844a88a3002c571875d008a1d241fb83bf1bea17c45e78cd50e61112e64e875c8887143c20085d4868336a410184b683070a84661400b8016060a0b1c2d31845004e5df82011699002e225801308aa002c2968c430a1a058c2258451001611542218b690026310c1a080450e920f142ce8aff0e061c342fac3cd1b711676009844b0016310c22a852d078a2afc5668ad104021494381400b80160f14225801305a6308c64c800b0a3b0acc6c0416380160acc1e2844b02c60b4c0e58d811c45058e22584550a5a004c62181630a1b0b547028bc90e821474392800b09d2075c16d83c505e22e6c5df82291699058e00583c505e2058c63985fa82c701143a4841305e20e2428686730cc63544319859902c6058408b868b08463cea286c389078a0bc4179836d08461d0468380450e920f1417982f106da108c3a0841306820abc631855d0c5e2f5c3508557000612e403880730b3a13e21c4c0b5078a0bc41b8436b814a07b21a0c04507f61d2218dcd5105f331346b242ef878e36c2107cc25078e15da056c0cb041d006617882ef094a01dc1a3400b80160dac597400b801601143a485f50c9e00941de8019082610ac2f88bcf0bca1bb200cc0450e92002c3278025077a17d42608413085617c45e785e50e6d002e0c182f90d9e002c056801901621b741c442f98016006405680b1008a1d2418d850d0d9e12941a0849315de114422184cf05de18e45cf8b7b15760f340ed82f88a1b02b4286800b0032103e0588f1a815b006420782b5078a0bc463980ac881f1e140228749078a0bc4179836d081e307c5f946dd868203ba367c3c508a2110c6cf464f8ed613043784641827a056a31cc6dd09821b3a1e2c3c5008a1d221e2c5f5078a1c22286c6390032002c055864f08a2110c32084cf01323d2a1e2c18309c2134c20985f50a1a3814663818305e20bbc1de83c509ea0d0a286c5f50a19331e21585f1179e157c631c2cf05961c0a384c4130e1210ba286c41309a63be46bb850d0abd307e1de83888e13060c26985f1179e1c2260cc3e70775303e0ca81ee8aff15fc6bb47098abe0b1416784e10e112fd61408b7297e71b3c6cb86dc86cf2c541b38b2e8e8314943a04be980e603b25bac2ab03be05425a7c2f105de2d3a5b9c2b505c92d3e1a2844b08860bc4177834300ee12a21afc35f05bd0f6e1ed80248d43198c5ff86a0968b340c2f94b298a4a2d02571c2f1084a049c79d4a8d8806144c5f94a819dee053a53ece870bb60e3a3caca7d151a2a02143c2790a220a8c6128d290c520a1c70747498e921e54225844308aa145c5714ad795aa2b5a575cbe91b812b7e1628ade95c714b42878c1e94fb29f4193832d169d29e61908a7894e329c4581832116092b7e14e8ea91d552b0e2918c0f19bd2a961cd8aea951f10947874a8980e6052a3bfcde31a3d1c9628787248eef061412f4775859e12da392c5110e491d3e0db81948d6f30446f0469595ba2b7a340c2b319f919ee1698c628ca7076c561460d83ba375a2cec44b0c1916565b98325065e0cac5ba445f863a0c8c54443f386522a3a17ac415059216520c1c563008b0114228844303060bd420584c90d021a5425e8b2e86ab0f6462a42f585e60bd420f83f2830701142b0835508be060a1aacb4505e20bbc1a184f506a9060e5a2818305e20bcc17a867b0e9e102c65382c507e61ac4207841d1aee1dd45fa86330a46166459d8ea11651117e2698355883e37320c1c2f305ea009421a843707e50096178802515c501161778b1506aa0094022831f165901161788b20804b0bc45908c1906420c6c22584430956129c2c084f7166229dc59781b70362117c5778af9004a01142ce81828b7b1ddc564438586b6396a145c17702f20a2a1abc4090b7a373a1aac35706aa1e5460c8d550f2a110c22a838b0a2e2cca1aacb4506aa0e141c4c2f105de0e221c2cc19029a002c00c80ab16560e143bf865301262a921c4c07306890d5e1c48c190d6e17cc2c68bd716ce0d5c6e746b7881237921c4c35508121adc60c85f307121dfa1adc09306b51e1617882ef1b851ade217840f05e20bd42178431082a1e1478786b698330bbc58a4bf5889611542954b45886e10d45fa47779832373a1c4c58d17ae2b241c58bde86ab0d54221845505de1dc428b850f1aaa0e2459c43838a1603fc729435586aa1dc41c9844b0886115428b852b0a1e148c5a24355877a1dac66384090eea0f543bb842d0be616345eb8ac916ce2f7c6e783550ae60e0c3b84cc7882e1dd41ea84130eed32966638dce870b0e141c38e528a6711b42994ae3994a2caa56ecae315ba0e645944ae3872e0e545714ad587122b541c28ad887130e241c38b1e99eb11840c14ca5965a0c8c5904bfb855e2fec6e74c778852158a495c9490a2a24aa62cc52313711d062918740989f142c25c8550830707740c14bf9856a055a2ebc2c507f6175a5e6c3cd07ee37d23dcc2ad097e1ee25abc41507f637725a9c4150f712bee13b8e828607108416a816c84530114100861b060608a217dc02505f5167e7778d7e85f7167c17d45d7854637d430f85f30bfa2f5c2e28be50a720b7a271c61317c9) (ReplayFast.packedGroup 6 0x6040bd82c50e7a060c2df85c1179e16345eb8d370df62b245b38bff0a1603fc3938261056e1e0404c86f88e7b0b140bd82770e7a148c69b8baf0c5e1bac2c68af503b62d9a338c5bf17a62f3c37946678cce19c2541c4010a1e0f0c271466784ee199a3b2c3fb0e8b0a8c13c8aeb18491cae6168a9e8ccf0afc333471d95a22aa437ec1df03ba2a8237dce6d05bd1bce1ae8e751aed1b4637d82150e211a0e16182bf0d45199e78186828ab305f40bf82d70ab1194e14e829f0dd118ee209855e89cf3a1c6fc86e8899705f40bf8d3885c70b8c5e6863f0446196a171c6490eca0894377407580ea1b9c38282230e2901d603a86ef043a1bf203ac21504321d92009c01304fa05ec03a828d1c86004e00986d700ea004c16982d50da21a5c36686d308360ab4171401380ea0b4c00987010dd618ec55d844d088a05f40bd82e11dbe15843a286670c3a2f4c12686530c8d004e55d807505a6113422284570a5a146400986ff04ea14941708b6e8027111422b84cb0a322aec03a8457089a14b40be852500260b8427a8eb089972aec03a82d308a61134222845709ce14b428c8453088a132c37986e70e2a12fc59446f382fa1494009466787f6015a31dc07505a60b5434c869b042e18ec329c071184516462c88cea881f14441e2c5250e2d0b8e0e385ba815309f4782407580ea0b8c6034075878a0b9403a80a90dfa12f437940a985621ba415a86670ac21bec5ff861d179e3544375407585ca103c1e2844508ae05ec14d82b1056a01d433286d3081214645718bff0ca62a0a03ac4bf08ae3ac472f871d089a1114004817b002e1cac2538a8300ea02a238ec4571d62397c004817b002e12942b0871d0cda1444541807101511c762048aad0e521c741e8841303be10b46178b66955b00240bd8017178602a45418bf301222da2541c1df03ba2ab2207c17f03020a6415a840f05c63c9c15a82b105361994369863d081203bc5ff86538116189c2bd81508ab3031c10543c5980e2a0c15a82b1088a115c0bd8559078a199436986cd0a32144432943c5856a0ac4140845302fa00240bf845702f6005c7588b4d1cbe0f1405480e5161a2bc457e8b3f04162b2c11e81ff0dfd194e3298af28ab3308c15a82b1053618f433286d3081231342c986290a221562626c409192a0542541cc0715060ad4207c009002e103a611c17d02f63762541cc4d15052d362298c2295070ad41588009002e036c0548a831699313662682e31d61313615a8009002e036c05482b108a606e4611c3c508ae05ec5548b0d15e22b4472f86e9047a2cfa60fc17f03020acc14c472b8a221caa5f9c5110c892f8636981050cc92af6159800902fe05ec00b8abc97b309cc5df4bd589923cda5e6c221044e1bf25e1c0711e4d2efe1448e84975f105c6ac82890c5d2da6550823d15452aee2888aba969f14443744b4d8da6111422b85190a222aaa571c5110da52b460ef81db15e11c7e38f85150ef52aee287872295071b340488664950301b40c381ba94fb14944014a398a3e058a519c04b1019286e22f8a829433047413a852705922f82501cbd502c925f6203809309c91e4620085728c570a8431786330b1a16640a880dd06b91756064862a82d30b5c06381688ad31e442ea856891d70f3c17b83ff07211f5e62083710f7b045c2698c868f231e4451947a1879e0bdc58b4791881636344f48d0b1a2a28dc30e85d514361dae1628ea68bab0ad43b588eb146628b41ff82d118ee28e4205815b01fe345428785d5146d1e162338c328ee33c042f9476b8e96158c3a4c2b50816335c3a4815a8dbb104436e475d86fa04ac1da47579a6e1d3e5e281828e930c0c36f8540834b10540d2474188260fdc2bb8d0a8e770c2c02a473788320fe4398c42f0be22f3c563472585422a02386c0cb1dd91c26038814a8e07100c0828a7c8de3120c28284588ddb01bc034801c8dbf01fc017800a82bb05bc146815c8c37072c6f58c228087010c30d46dd87ee10b2083cac9020e2d9a005c00b17b1034600580d0839f002c0e7408d80160232367c00b1e391b0e0058f128d7b002c71946b1801638f2356c00b1e411a9e0058e628393002c0e446a18016392226cc00b09b11a7600587a0819f002c06740d38016034a345c00b0fad12d600584b48ce7002c5e1466380163572327c00b1a9518e60058d2e8c03002c63344598016116200ec00b00391676015874e8b372f7c286cc1119bd0f6e1ed8975097a25f21edc4c1097e280a1e2c46509ee132a1c4c40909c90db622284c885e7002c0f981ef00fe166a178c29705220962022c00b01421802012c539175d00660878d4e801701143a4801900160ef401283cd0ee1002e178838900150bc600583c5008a1d2417882f30a4a1cec2118bcd0f7a17c2005c00b058a01143a4836d0d7a0fdc31c861e878b0064022836d078a0f6c35843c58e820e261c48d0680330f141788371016a00646f88019078a0bcc133800b058a01143a4850d0c9e0f1c30f4019878a1674179826700321b7a2cec6630b3218cc2ce80450e920fdc209800b078a0bcc1338d5b0f21198e2ce864f078a0bc450c835c8c9f01143a483f706da1af231cc36d0a4a1a9a286c36d0a19167600582c5008a1d241b68b4f077a0f5c30f83891b52143629186c288ab0e6c59144518542)) (q (ReplayFast.packedGroup 6 0x6ea008c6d10ebd00262658075057201d40098457089a05f42968b35078a0aa4008872d0d461c5c2808009042a1c02008c44d08ae14b459a84450a3205f4008801b081e09ac2b38d93025909ae580826b15c101d603a80138026075c00440758ace01d433a84cb055e12a40458b670b2618a467d8752895305ec31a827f09522f0c37e8e2f0c9118d6222845702f61c6428c851115e62aac0ed80088c27149c59a459d84420022265c44d08ae132a2c2c3cd1b89154e6b685530c3915a625e8bfa8aa72f3c6bc44cb8dae14b422fc5251669114e2918b3487bb37843b5861c85bb33dc56342b985720b721b6c19d1c2d063628f8a9c811b063404641bd838200ac0de40bb808201ec05d435f87f614443098c248583342c411425b9a4217ca125c279015108fe29b8f4882ab05546474239820a2a3210ec32508bd06060c086f0840b10943ae42018ad221e20fec46b0b39077e088824a839f13640e7418f88ca063a0c5c27f031502a61af842c8013081411f800905663cdc0bf817b03da077c05280a908a6111426484b903fa1bfc3858701055210142ab861d179e15846a8871083fb05f460382d51d9a13cc57f820083bf077c054c2b30151077e0bf817b056607b40458f37097211140be8457194a19a433682a9157a1c8c33e84050aae18745e985110a3215843468de70cbe0b3420a816703fe2c02004c20502fe05ec0048f3703e22f1c15d808b03be07f40fd867483fb077c045866703f7102400bce8b16cd002611f820504b6002414682bd02fe05ec0f6808b0972005c0fd870b054610142ab86290b8a0b7c13882791e0a1bfa0fdc21b0c9a0a8c20285570c52171416f827104f23c14322401782fe05ec1b58ca50ccd002625c817f02f607ec0fe836b0012199c03a8407002e1c446528289011617cc0f682b703be1d9454f869b1b6a1c3a00bc17f02f60dac00b41fd897207ec0fe8c070576005a0fec18102fe1c2c1b68299057619a20fdc1fb03fa1c5434f864283fb086c10e865a83f705ec0bf836b0e46199c15b81df03f60874265874a83f705ec0bf836b0cce132c38040178582199c15084b902fa05ec6e78bfb0c3a189c138857b0f022b240ef8239047616d40fd81fd09e62d1a004c17b02fe0dac03a80090022006c00b870b0f0e0b046b186db04e22f0a1b6c6430126329212dc23f040a096c0f5808b0e0a12e42298445194a19d43a884c9080a161430e86d906da09c413f872d1dae1c621b6c6d909ee3ac212dc20502fe05ec0f68205057619d415b87191d6a1d4a11fc205047e0f7412d817d001205fc0bd836d1e6e07c414682bb18d2082a1b6c64902fa05fc0bd84b906da1d44202855303da37dc2c2861d17a62f3c37989db0d5116160c0817b0aae1544154850b1c521c622a9c40505360aec2ab86350ce90db6229836c87bb1ae4102425b82f605fc1b585590cea1aa40be817b051218bc2cb86f2847f08140be817b04b615641ee82c50aa609c45e186970da62a8411f86f28aa70a840bd82df051217021eec17b02fe0dac2ac817d0cca197c5e1827f04e219b414e850084b705ec12d83dd0cce0a842a98271177e191c113874a8aa71134222817d02f6154c1138edf0c79154e226844502fa05ec76f86e489970a845ec43dd82f605fc6fb81ed051a132a12dc2a304b50b7613f8f0484b70aec79b8453088a132415d8f3704b60b741388f050e2d0b760be850084b712e412d82c505ba0b7c1ee85850b810b760be817f058a0b7c2df85c1179e2f5c2af84d3041a0b5c35984051db1096e25c827105ba18fc2a9862f17ae096a31fc413082e18fc3628d930d7d18fe0bf89da8aa705f40bf855f09a6083416b82770d45096e0c0817b0aa63b64285840504b61c7a1b5c2bb06d5081610286cc8a0319c46e042058e4e081439442e39bfa0d72102c0130dde09fc37586530dd22bec2df8bcf05c6004c3778afb0b7e2f3c5e9822d0e4e140410286e68a0305f42ac86f485c7004c377863f1e5e0b8c28082d71a821a62394c44d08ae14b458886ea8e4f004c37782770dd51c8e229844517a908065668201157d1bd637986988d730b4c60f469f844e087c38246838006012a295c3d318a9140606d873c89cf0f5448841df83be1c62254c7810e4e0ac437741df80ea077c3948723079a175a0efc667157609e415082c50df501d629580750cce077c25482710542111422b851709ce102416f85c10b1a053c07f87570dea33b43bd44e78a5601d41388f0309530af46da868283bf09c455d82a103be1bec15e82c31b6a1ae20efc2a10df63ad415e82c31b6a1a7a03ac07503be14ac1ea844508ae1464226844502fa05ec76f84a9095d077e03a852b0cce0b140ef8acb17be394c313857b16ce022c5688eb50a02139c5f08bc30c8914060bf817b03da0a346da84cb0dfe140434f4ad184f21c8a565c0751575077e20482a102f60b7c37d8bfb09ca17040ef8289169d1c5e13c82770e2d01d603a852b1e0a0a3415b873d1e0a0adc1ea841d089a1114004845702f6005c2968d1507d2145c1da80b104be04bc07740759e0a0a3415b82db00e92ab60458ce895430a242cb46d38da61b343c0c2b70e4d1d5e0c0817b193501d60be817f00ea355c171473d89963cba393c18102f6096c1c182588df30b143ab452b88ae113429586670542) (q (ReplayFast.packedGroup 6 0xe1613383cd07090e8603f814509b6009c00d40c3818605ac086810901790e1620983fb02be159c17682eb1c0a1aec2b9862f1a821ce21abc55d0abe148426985a284cf0d5c13340c3824e36d40b5801305260a34061815b1de601121abc3fb08260bb41758cb486632d1421642678662057c3cc82671c0a1b1c20d815f0c8a1e4a133c15f04ce1e4a198c35702be0fec17ec4050f1102f606180bd00350ba616a817c85cf0fec3958c2484cf057c324876082bf0cc4200815f06620b9c13382e90ee60f3c1ff864f07c90ba619883c306ad057e19882e702be099c17682e90e9a1d6c1e084170e5e0b2c29482fc86630b9c3c7838504ce1dbc35d82d106610e161c2858f08720b9c1818457022e1a241d085ef0c6230dc70d866a8b1f057c3aa443985ce105c20d83e58d12115c360438582be198c3aa435b893215221abc2ed05d20bac20b85230bc10b9e1ea82e7083a10e40af82670e9a102c2c7867685cf0b9c2058c3085cf0f9432682e701b6169c323835a85cf0f9432682e70ac20e1417682eb097a0d642e78e050b6e106c1ab43858cba1a4c17382eb07090f962b0878d0ac2099c3b484990b72099c1f287688b730b9c17486728b4f099c2b087970d26172c332458f8eaa0ffe1e7866486b7057c17382ed05d619fc31b86771bce198420d84bd0b1d057e1ad815f0efa0f3c32443e5879e1df21adc26702be1da2198c3c90b4d057e198815f0ce20f941ff840b0d0a0d6c328865f0f1e1ce429280c90baa16e41d78b3a87ff19c463543e58c92057e198815f079e0f94133864b04ce1cd4162867104ee25f4653867887cb099c1e783c31de21dca0afc33104ce1dbc0af865107923bc43c7415f82be19c41ad83e486630cc41ff86bb04ce1dbc1e4878f083634541fa865a87ff099c1ff83cf0d5d0ffe1ff841b0cb5172e1e78778866319c432486bb066231c434243318836099c3b782e705da0ba4175840706b616dc2b986510b16172c2cb8b8306ba022c05a80e900ba0cc2289c513167119d62978b348ce30ef432486708ce72c5c59b8c97164519c61de83d50cbe1e3a337c109057119b61e78b2a86af0b9c17586b506ae1982334c4e90ac9197e16285a68caf144c38146138a5e184a2d3c2ed05d2195a17ec78b1a6d099e13382ed05d20bf41de83d3058a169c3c786578a4634dc20b878a8b4f099c1de864885fb195c13382c50b4e197c33482fd0f1e3c0c13b873e8cd30b1435d8f0304ee1a9217ec26705b6159409382fc8ccf09dc78142fd861601543cf8c4106f60df427a8ee102fe0bf4069465f858a0bb417584170ae63a8a32bc5a7081210041f2c685194e1aea1cec3e90e75099e1ce83e5055e195c331866718d615841f483eb0cbe105c33486470f0632141338c37091119a6702879c8ccf0ef4332c40905ce0bb467c850f18c1198e3be86470ac21e5a32bc5a70d6a158432386ca87cb169c32b8661081614ac36083e50d75195e17484570d0a143c3318645082e1a2432b83d30a562e5c63983e918f63212331c3c31c0a1a22323c2e705d60d5a1f2c41708020f0c1f2439d8c8e1d6c20b85a70d560bb4175839d0cee10242db861d19f21d521cec523082e0bb41748ca7077a30dc1ce87070bde18c470d4647861614ac2d386ab07d22a3a1adc2e705d61b24203835a87430bb417485230741190e32380b502ce341c2cc85210c6639bc2d1c30b0b46099a2d3c5a70c86198c2b0841b0eaa0bb41758401078616dc3ad861d0a5633e420586768cc7190c20f841b07b20bb4175843907ea102c2db85730cc6187431786650cce0aa4157866f0d2635bc6a6866a8ccf197c6b687968ccb1d9c32986768cc71df433f82af0cbf0bb417584010b6e273a32dc2a305da0bac2db85bf0c3a37042a28be48c87169c32183d918aa0fd41f583e905b6159432d830b04ce32142dc84f509ba3b841a4802d060e1104296465b85da0bac3c78de10836351a321c3d918aa0fd416182a305da0bac20c85b70b7e18745f2854505bd169e32183d905d2169c324878f06162c8a32bc30b0d11193620484050cfd169e32782ed05d619343aa85610a561e5c1fa840b0836169c3be86850c4e194e25e8dce8c9f1e3c326c41b0c890d5e25e83568c930b9c176850f080231846f0464786161f5a322c40107c9190e20c82ed05d2148c1ce85ef0c622b1a1f2c2e705da0bac2878cf107c918fe0c484a303850b06160881a85c72f4c5e782e28c7b0aec0528c048c6b0a8c7088be48b3b014c2f34559933225d475a88468a330424022450187f634146a844d9858a0a8c2eb83fb05be14fc2a28cf71e91132e1fc8de4898b28cc4fd44a984be124c0a5400980121b7a22cc0090dd9115e004874885e70024179404580120112005c0090015034600480d0839f00240e7444d80121b3a222c0090d85103e00486b0878b002435642b980121a9a0e4c009039109ae00486a082ff002426c417d80121a72067c009019d034e00480d282f7002433141598012193a03ac0090ce5007600484588037002400e401382ae0564146801187ce05b2004c00900263cf2004c00900ea004c00d875f0022167432b401182fe05ec1b58559002104b60648eec8037132c03a80090816006c146815b025a04fc653412d82fa05ec0dd813d194d006e210817d02f605b463584c5026e) (ReplayFast.packedGroup 6 0x80e204862b19bd033e01f8011096a30dc0678227121e080c44c84090c56350451b42038816363415d815b141a19fc07f8286819f30dc10188f3019e21fc126c24d0c5e350450b424d97ae305c5ff82b713e1033e0e585cb00ea003c0ce8bdb019e082a101c64b1285046620486c912fa164c29c862917c9015e11682751a8500fe25a852f08be2cd410d865e802312d40088057049a0b4c01f89a112b60a045b985cf112d00fe25a801100ae093408c820305a60ad45e4867909a23604297803f166a2bcc33281dd126e315c4aa4119802212d402b824d05a609641408b730231096648d822512b9093618d89a1042e275a08dc11b13b208944b5411b843e085c4d140dd8c8e226202bc011096a015c06e88970236275c61b82f482370acc4ad8c09121a09340258597181a282a06ec05700220acc06e8d6f186e104c08d40dd80ae004425a825905d20374335885885d3104c41282af0b4d037620a83fb14de2d9c06e8f4084b33abc29781a5966a0346292893680af12ec008864d05d219846b786790aad00460088057096a03440d288970096282c51a8273045a350c53441a587f6104c0d28a6f0c6e2d9c11fc55f10e9069620985b881a3004402b8a4f10fe23cc157845c80af004425a823f034a034402b8221117a268420a855f130d015e0fc84e9149e1d644c788f30826015a068c01106da03444868a350836157a068c36d034a08fc008837508260fec068842f0be62f5c33c8f0c81a30aec0e5810f1a7a09fc0c28c7f17ee034412c4375858a0a8c454894f099617c42fe85c505be291449b436d834a08fc33b8a4e834b12d42f08659002212d40d2821b13ae233449183fb082a10bc2f985fd17ae17147868f350a1609c41ba85a2834b004425a8a4f138623cc0d28bd30be2293c479841507f610ba11fc14d002212d41b6868f0d1619cc151822714d6243c4ae83fb058610542398a0d040209cc31a82df047e02a2339c4b50ce60db21bac10f0eed004625a868d00220dd46b386910442212c4d0865113351a464c7887f19da290a32cc96b0436263a1bac375043621644eb86511399004661b84b500220a8c10d89d70cb2274a008c4b50bc200444c7468f84420894528468d896a30dc1b6468b931e089c4d1436d86da270c11389d886db086c10f8a5081ab01d427080d506da35ea0a8c2a702a1144e1e685128d13381c3328b348d0f14bc32f8b348d0b08b46a1436d86da01d233fc401080a298222fc45f142d19e6288850f1409172e15d8ee68b73157c473431b86360ab42dc84c1042e274c62b89b88b7329842c38a288637267c4c38413063516de6088d0a8023293c0088a170a0227c217ac8971d1a2432101c3fb09d20b4c0fc8c37082610bc2f885f30b1a2f5c10182b104fa0bd47048d71117a0a5c34842f5904a212c343805684070fec2e58e090405046e1fd85cb0b7210ba08cc4b5186e046420a890f117a381c412411987f616dc21786790be60abc6d6858d17ae15cc61286f7130e0b2417a81190236041c5ab467d882a198a2e5c3fb104a30ec2e5467991321ee44254677948619dc4c78671082a30dc479467787f6359c4798415085e17c45e785e5142d19ce52784b514a2290c61b8e81097a23cc43f841516a61ee4154898f13e211cc4a1467187f61dc4217449d8b1a1272335c0b719c2341a332c525130d0dd643f82af149e104c1ba428997ae0a245ff818511b5198633084b48cc70ab42b946618a5e2cd42c7865f034a2f4c2cc85f10c66132c6a08a288cbf149462c465d8a4a28a232dc2ad0cb3104c2b9457d882a15f40d246519cb616342f984ca8c9f043c0a3464d821a029c5fc464b844e2572324c185178d057e07e801a8177057c05d410782be041a000c15f000110ee0af843a8c8f089442546458a4a285a2abc4d1166513f61a78e5c8977117c51a4203984a25e2071c20301c5117620a83758ae6292211fc5bf179e08fa02bc15f055a0b441fd842f18a217c42f98bcf17ae337c02b855709fa11f422e84bb06e918de06e8efe8bc3088478545cf8096392c50545cb984a219a2dccc170be516de45e87b9121d169e2b989068b4730944d6458f8a4a239a089c3fb066100460898be71ae6043c1f4809f0392004414980fd0571161e67d8c111aa115ce67d8c2d1ac915b6743858d0be635920bac5bf0be2187416f81750a8a3c32134c2d117a62f3c13485b48abf0a8c2f28bc515f5040e6e8810306b914de204858b0c3a2dd46e744db83961a4469844b59002117e297845e88e70aec0c284df039631fc5fb810f04fe097c12c8293045e08c42368c47096a1a2a081c15f0a2201045ff8e530c4e03c4081857b023e2d9c2b6858687df011477243e58be210ba074c07101d10e1623982fe85d70ef41f242679aee0d746e88cdf09a602d408b852107c9057e1c2815f05d61d84133841b082e1b1c3cc8ef101ae0fbc32c426782be1d1c0af82eb0ec2099c13b85250e9e356221cc2a1023a106450143ff8586139217ec37b1c750bb629b855484cf057c1c282fd0d8e1a3c133879307861e646da80c305da0b5c32c876107df086c38942fd870a057c133841b05da1d8417e865a85db0e14175c15f04ce0bb4175879307861e6470286c708361e443178d410e8d0f961f78dbe87830c5402a438584ce0e141e383cd0f1d))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac076834f0c9d061e0e5818706d60b4c5b982b50c7a06742798162830f02940c3466b819613846bd43e587f20f92327c02701611926156858686d70ad4052836b1a562fe228dc2cf0a3519062b9880e8c27143c424460b812a3cc22d3cc7d0b01164667d88fe82370b2c08d4439859210e21f7c00707dd142613e864e8a070adc6a9401984fe006227ec3bf0db9137e1c98612896f102c1aa44b3809e0042214c1b71989061e60581cb05a60acc0c343a985421bea1bac2c314050db602787e285d7105431785970be6337c6bb8dd106ba10b429084d3022e02d4175435181e202ea0aec1c702b905be0ac80ea82bb0aac1168590811305bc14a808902b9074e1a881d284b30b4c0e583c100aa1a24560404f9e7a31dc027842904b106560e581951c450966270825918790c3e03b84a50489093e5eb83a8849b12141d8404f9e7a31dc1598e0506da13dc0278bc9052a07bc32484f50846000c1268da7049e0c3a027c04f09a2180c599436d9e7a31dc25b8bc9052a013c70283fb00060db470c8e3706ea0c540fa830b096601e225bcf3d0566013c702841307f6137c17282bd06da10b42f885f317a62f5c2d38167096e0dd46dc84d303ea2bfc3f444df9e7a0a0479e8e05009e0fec3e4836d9c2a0db21bac2d11e7a381402783fb06da208425b861f1b8a045c1ba449d8a6a2eda246c4f1076111e620a85728753348c24e41ab89aa1dd20cfc5a11c0207ba0cec19f039606ac0ce8c3f09be029c760817a874f0e9c1db43a384de19aa1bdc60103d90076251801c85e711b4130424585020702027cf3d009e10a412c8244832b065427981ee84b30acc6c08c0b1ade072c16985070846158c27081630a3e31141dd8139076109161598d81187a19ec2468e1314fd08a628788d8830f09140f640d988ca2faa055c29701fa1802027c0ab1e7a08a463b804f008e061a027cf3d18ee013c21480d8845302ac1858f3d0d3a18540598a7f0c1632ac097866a830f108c1598e05049a13cc28140ab88523cf402781870156158c06cc6831c0a03620c4c4411615061e0278f3d056629fc059802700f20034024804d193e31043208eac81b3104c1fd842f0be62f5c6c3891f0afa2282055ce051c55013e0278f3d05661a5c17282d5052a108c1858c77094a02ac771868f05e613cc64140ab80ee29fa027cf3d05661a5c17282d5052a0a4c211804f18ee02ac023850318f2131c27984f717ee320c18981cf06f6134428483a9095d02ae79e82b30d2e0b9416a804f18ee13a416d81d71e3631e402880530d3608a2027ca7f00ce3cf4159869705ca0a5406c804f08460a4c21480ab027a360c00d84fd069e35d41d1836e815729fc0338f3d05661a5c172829501b231dc02786970ce619bc21484230166310418981cf06f602ac12c80a681b3061c6de404f88463cf4159869705ca0b5463b818901b23b8c027869909e613dc64183ab075e2e8a0c4cf3d05661a5c172829314fe04bc6a78f3d0d2e31dc15982e50d3e09bc1a782951aea13f42148ccf09a206221d3c37b0a590e8e1d383a3186a2a0405541899b7e1a8427984f5031211e2350c4231b7e02ac1bd817e8d3f3acc5408c35061d1a761858c9e8d3707040dd846b0b0108a65908af904522cc234cc60105e5037e56780df14f51a5e1408f3c8c17108c1b7834f1d5902ae206860b015507ce74981f28d270c4c24080f28d2300b4637468f80a2011c0e0468d83960acc6968c288d1710f4658468986d228e21c5cad716720e2c58b44ed8d122e942768bac8d1313ac2778ba68cff33740f84677830a38fc5fb4673986a06a41db428998f2013c14445078a0e0a62337c4a31d9d19ae1eb873a8cc30cbc1948a848cbf285450982f7142119661f08d648c6b215c2fa88528b9f049c31a4105820a1c921b6c423077a3bf42e787bd06d909361eb824c8c4300b4310436186c23332325c64b0cb20c7c53c4659964a0cb453a464b96262c641938a728c8f16840f84637805a00dc0a246358e760dec18583b7182a1e7a315c349068a17f623483068bc30b0c56245cf877a202c126c30b0499170e1e689c08b73144428789ee8b4f1f1468587ba8b470fa466445758f8a37843df438f8a1e0e3a2afc2c5059e170a25dc0d306fa0c5e2ff805481130fac04441a1862e068424a447386f6142222fc5ff07750dde1bb805488bb027c137443b853a3b22137c12904dd029e04f80a686eb148426980b519390db61db85211a0e02d4620431b852a294c30042f5879a23c2174c1291a490a2618a83b6850f1404472426f8246006a131c311068909660918109028d093664181290f3d087e0f681f108ca336a0d2cdb5052605ac09380cd057219bc6c140198576006208fc5750875046e292826f1aa1046616680b70b09037629c8b32814f029c00d40d5823e00061318000807f1b842284011896a004401f80d50ac212d4008803f01aa0464169825905022dcc06e852f166a1a2406741198ac2046a06ac52f166a19941108644807f00fc159852f01aa36040d240d5802200fc25a85610a5e2cd432f821f019f149451b403f819e00fc06a82c5096a08fc12688a9040604644a7424d849a0b1410181190cb9093614485c108a2239a11fc825083608fa01fc0cf007e21fc06a824d11e5035661b803e819f00fc00880d5019d) (ReplayFast.packedGroup 6 0x212a1afc3c706bd146e61b89c1142a146c723415d9bce053c294858f186e37a477882bd1486263c4e1815d142d163e21880d713e114a620883bf04aa175408b8529142625fc6d78cea819303242ea81170a523bb441645838ffe1a94358435f84ea0d7a28dc98d0a362852265c8a30b0e229a12acc370861047608e8528829f08dc12a8431009e104426583fb07262f040a7842c89970fec265414f8be22f3c70d814e899708dc12a804f029e0b3435a44b38be217cc5e78bd71ac2238c66a890080fb3224683807d19bd041e0838dd0881f105421685f3055e15cc145863487e7143c439439b8c16181445c42559e8e0952179cb5507362d8a12ace791e7907de12a81f6834f069c076421d950e0bcc2ca821d07e50f961c982ec874f36444394119874e0eca03ece6b020d013e0278f3d056210c403e84b304fa170c1fd84130a5e0b9459a8293057a163c6708d710b2e17cc0b28167085a045c05a83bd029203ac0a38061013a103a03ecc77009e3cf4008852f166a199403e8ce119da1972027cf3d0232039c2188c77009e105417183e480b712941a4404f84fa013c265830d000601ac030807100b5132e35980e319da0abc1b6c8b30b0e22ea071c8171046192440e404f809e038c1b68ced0ca21eda071c04f04fa2f9c0878d730116391426585f10be617dc5e78bd70b063ccc167863b09a6038c02e814b02860eac3b1457d97ae0baa1b6c7a3042e205a08ccf3d04fa1a1c15881190d662f2414983fb06da35c4175436d911617d4438411981ce1a1c1b683fb082a04642be82af0c810db620a8be707ea15f432082ad06d904661fd87af0232222a359c30d021e35cc04d80a1008a09bc03081428d53041c0b2468788621a1a12dc413055a096c629469d80d61a72343c3fb11c63bd46dc400980120522248c2690c39016e02d84908cb70fe40ba4635855e10546e28821085a30bc08345c39bde12ca2c2c3cd11750dbe1fe83f710450d4e7838cca86830b341a0424f81820dba073c431029e230c20a80e710a20abc35f40e7829e0fec21888c306a6093c4d282c9014a18e407389ab016a1612127c14f049e25821a9c14f06a625842598431029e230c39b89a886a7053c127c4311186105415686be80fb2f24149827d05621b0c03e414f829e10c41a985c3082a09f415883fb0cb637bc31a82af049e1aca32dc41504fa0ac45e4868705261aa432d82af1ae21ace2b9862f1a8226da354c27d0562043c5fc86a90136028413745c38da610c40a78353082a170c4b48d650be22f3c6a089628b87105415685730ce2272a1a9c27d05620d4c36b88af1bde231440c824f0c5e35421a9c6d70db1053e1fd81750b8610c40a7841507f610b42f98bd70da21b3c4e08def09660d4c4df414f8d66231a083c041020e053a36cc6d3115d1b5e15684130ae6232a369c04f0d0d1b4642a8cf913811b3e4638415138225942b9443188623cf470286868cb720f432d8856886310c46f384311e861acc0648eed12511b36259804f05d910c63668e0508611b367a186b313da0fe44f785f513b91b2e1e689ee886310c400846458a461912363c3fd0d69149e1e6887c8863386c31985d308610ae613b8526824b09dc4b840898192109c6f485d5051a0484092804507de022415c4537979e14da362c3c7079a2242361c0710005033e29180ce8d830ef4355c6ab02221aac093806b02891afe2b989aa8a4f149c54146bb87fa05d235cc3c700211ade0138c808d6b2a7c75385f08d670fec0ba45298a5233546718bf08d6333543ff415f80d604ec0af46af95221986330867a8b572a4c7928323151512460e6801a84c701841eb826284830a7429282410b5635621ddc42304de0eea02dc30d00b601840ac405b813a0c34137849100b60562356c07301dd1aae0b5830d01791aa60a18071132102b627080ac817f02fc6dd46a78dc2060a082c40302091a9628d862e8d4701cc72846a18a5e25b459a44d989b20324051806b01cd031e0e580c68d3f029415d81570212172c31c80e7039a031400d45db81962fa226ccde90baa0a540908125039205646a4423999d2176c11c40e98bb208e452540c782d20b5c0638121024a13640ac80e88d3b018400d405b818a016a21cc10b0222006a0e6c1cd1a9105e613b843882ef05dc0bc85b48d3709d476e4699882e148c6af8c2b19f5177e28882a905b914ae20b85230bbe357a1c7c30b18e614aa0b0cbd102c10de61bc838e8d2f328c2458c9e8d1f056465e80ee825717540648589009204aa1e4c3d306850d6e5638523079218c42bc835a8cef061413d8bcb1bda313c48944c38d6e3502095c12b02dd018e06280628707120c29884aa85e306145fb867707060bc205cce1b017108461088d6084570a7c115419d9d8e3af2078c4c31ab103560ce8372817337441ae8cdf01e202e429280d48d0736745c1467f87a61e6a01fc525007d19ee5bc8b9d06562a4a179ca870b2a286a0f1c1e305e10a5e33f829705e5041e078810686bf149c1af46738192328a337c29705220972327c1851c69187e17680108baf14a430f44d9818e39840b442ed8a5e114a032c0c500c905d615182c50826175c26c81750b822f3c5eb82ed1e9118f614f82a1108d040e5ff861d17a6040a032c06501d90dae26088c0869f1e8c04c87b6833b)) (q (ReplayFast.packedGroup 6 0xabc2b9852500f901060fa8d0907fa1ad402085010e66040a020c50111c100066f380bb029e07d44de83fd0d6a013c020800113d6039c1a083cd04c5000602089bd019228ec0008a54808326f41fe86b5009e235406488f8800300fc1fe86b50542104c13c8ebd09ca1c941ba8efb0b7e023c04b81010082181c0bb80008177046c04484d9017607d41e880e707fa36e416786b5009e103c46840bb83ea0f441fe841306b102e605c80ba83eb022434f81f483f709e477d41f583f6022463b807301de028c04e806506ae13640fa820900060bd2104c003103507d60448c7703f601cc07780a317d20dbc2528f3d061e30e40fa82090fa50dbe0fd80730112136407780a3013a01941ab8815106e0b4469b86310b622864416436d84fe10e428141fb811231dc26c811b03f6207c4418d0907f220c477680b51a6637120fdcc7703f620cc03888710006140443141fb811231dc08d84d906de0fe420983d106da07ec215804f0be62f5c6c3885c86df20741b6c3f907a236e208dc4e101963bb46bd40e38236038c6dc435786fa0e8a188c6b5009d0196356806502b10bae13783b485cf10041c842e38786112a143c40106f1099e2008d4484b70ef4330424b81ce26ba027c237009d073604e81cc82bb108c22f414f89b20222063c0c70861040e73f810281c7045c727408981c602240a789770a022612044c0e307ee022420a83cd06ae053c6dc89708113038c044814f11620aa41b640e3829e092c0ae80e304b6099c14383fb184a140430e82e3136d0a1e15282b505a6360469f893484cf105433889fc84b7053c0ae8089050e23620fdc4150e61038e0ae80e30112053c12d81fb07f6105417583fb10ca177c612857d112107ee0a7808901c6057412d84150fea3cfc61282e70c4e00442e9842d077a07ea12dc7c506de23644118e8b1b6507ee30e8bd3179e099a0aec089029e07ec268825b02ba0f5c289415d855a11e40ae42f98846046212dc0e30022104433141fb8112053c12d867d079a1d0446a4191862a0eea089c1911972052a071c24b01c60ef463b81fb02260c440398be9023a03bc17c8281078e2552188c11301c6053c13183d10a02287a0fdc24b01c60ef4044814f02260c440398be901de02d404582f905020e640fd88348733219446c89e3082a0b24198ce2d16cd0c46089814f01c602246998263078e0f4428888f90eda2f7c30e8bcf1a82040a004c00902950be603980091511098e1e889f882270f34071c3fb01c610541988112823b01cc1eb8be901de01fc050826f028a14641318311060e12841a4411381c610541fd814f0aee0ab46b08cfb13f9038e12580e3056a0474044814f02ba0be45fa80631b320a4c1f78045013614641378d8281c7038c08982a5082a0fec28885770aa9044e071841507f6053c15683990ae60e82071c1130112053c0ae808901c6361c313857b0a020e9c47243bf8af60e9e5568d98855721942868cfa8227022415583a7082a044a1d3c08918ee0aac1fd814f055a19ac07382cd081e0e66432858710b90be615284ca8557038c15584ca823b04741fc83bf023a0fe40448413096610b20aec8d90c92234208ec089029e04741cc815d0a0228a20aec15d08220be456343a18e420b4431a4359885a30342f9411d93c2235c4fe811d13fd0bd64328867023a2172125c24b029e0bd44b9898d011222d420a8357855215ca17ac24b01120fec1ac83bd1e2a126c17a8415085e17c45e7835686b3092c044814f07f60e9c26885b916720e841eb8359077f10541ef435986b223b21d0c24b074e0fec04483a107bd0e9e1258089029e23bc4f68a41082a0a942b943599ac218942e886270ba613041ac8d97082a23c21abc2d106ad03ce27080f28743104420a88f28497092c1d08765029e0a8c20a857312ed092e1d0808911720fe42c2814f049622c21d0c65b07410d661fc82f718a60f8c1ac43a1829e02241d08415053e1d942b989fc8743235c1ccc50111c50e4628a8d0b18be0e421afce8f0b150bbe4698eb511e10bae6d18db10b1a0bac35c429d8732004212ac1290781092e14e8413058a092a107cc8d0229046e13a822d023505761af8a268113022461b843107f6104c79e8e05041e0042054ce050acd004e003810d0742004a044c08901510326743858d0be60f3432c8656815302a40ae82551c0a30dc064841305de36b44c642ef8442086c4b440c9986e095470280a901921fb43f28215100909560ae80a90192095400882ef09be2612177c41305dd095661b8431015203243f684b50b061f920aec0a901921ec44248c37042e215a054c0a9082615b412a40a981520574702886d0a4e36820aec427015230dc1fb80c90826057416a86c502da10b408b85f1179e17740088cd5074d05761fb886d0022157c1df85d6815330dc21882db01922484162815d00220fdc3d48413087602a42df83bd07962f3c1ab87ac82bb0fdc20883bf01530a7416d80a9124209cc3d440c9986e03246f38ef1086205744cf89d3042a29220aec51b02ba261410a89b682bb33545e2843a81930fdc61b843101923a1c153858b0b1a2f3c2e085f302ba13f421883f70a5236d415e812702d60b7c13884131ab237d429083bd040a052403580bc8a5310ec4dc8215130d03266f38c371de2032443f8859042a) (q (ReplayFast.packedGroup 6 0x7ec0fa886a83f707ec1f28a0c83f700046c98a0e83eb0004507841d141233e430e83d503e7380c1f48d1483bf30dc10d89b083b3150c29e859a839f0624610405d839e21b402e887507ba21ca02ec00110ee0f54000805d18aa21da08cc11909ba1e7a02ec00110ee01742b0886c80bb000443b83f307ea0fa41628be50c3a2f3c02e886f071e0f4c6cd8c8480bb0fcc4398871079e07cc0008877083e07642bc85cd0a9e1524138852107aa21c40fa83e907623214184886f05ee0ccc02e81de83eb000468a887683e721cc6f0861d179e10041e783f3058a07642ec82f7071a0f846ac853d1e05077e00081d90bb221dc1ea814b10e203fc47541d98c46077c0ec886c83bf000443b81df0ac208020efc62310e60fcc2008551097a21c20eccde110e5073e000856110ed01d620d864280cb019403a41a18aca33bc2b1419b80fe0394756418b858a0e220bec17d10520254419417d8122024c48c4175809a0c62053c0a7056e09fc75981df0316127c118817a814f029c14a817c814f31a45fb401981b600f41f2827f0032043c008822f1ae6172c04f80a704de019c0a1416986c63332074c00100fa2204527800113e62ffc074862282af342c1df862680fb000403e817502ae282c44b827917fe187431485af0b8a0fb410a890d13ae05a451a807b0335055e0ba81a119ce01f40e78ce703b209e410a815683b3339c10a89ac839f085442c41a180fa05d40d08e9d04f20a7c412841b0a2221d42dd81d9048106864338ced13fd05d60d0807d0002073c0ba841705c6224a0e7c001058a21a429b8d368343068403e81cf02ea339c10a808910ad073e0d0807d19ce0f7410a89aa834301f456f829f03420a7c40d8523055506ae56e84551669069603984ac832b01ac0a9407d80fa06544338979034a136446d41a5807e27920cac523032a069440d82a30555069615081a1858a34dc317828b0c6616642c684170a4610241ee88d90d52341a0cac4d907ba25da03ec07d058a065474d884a832b105c1718175109101f603e84d91d3a08fa03ec4d9058a34dc3178bd7082e0b8c0ba82c100fa222a0bac2c51d11055e4e986851371054e0ac80ee829f1444114402194f62cf459c80211601023e1e787f5011e1fb2099c0f3093a14d45b5853f177903ce28585c70a6a2ee42a28b6c80eb2ce403a8b3c81cf00044a640758a762cd2020c6af04b6388433d403d823619341f28011057600f40e582d31b02141c346809f04de096408d803d18160aec6c082d3039619341f2801107aa04fc0ad856305320fac0208235001e2b0434480f2808311042248194807b046c32683e5002201041ea8075007a04a4692856109a212dc18084ad062a34445f6848906ee011c10e892b01cd010600080411d3e281c5994041823619341f2801105761344020814f021204cc0a980a70c0217242d181311a5a32ea0a9c04107ca343c008413387ca00440a7810917ea0a04149856308e60ba405385c919760fa41f3817b06260ec2020c153023613441f2801107ae158c3268e05057604cc03c804104e204fc0ad815707ea31e453f80010fee1fbc76e8802808300040a9811b0c9a0f9400883d700f22dcc1498041013e3c6c3ec4133884619345fa828105260104239809f17f2172465d813307d23b2c0bd415382360f94008864d02a605d20c8c129027a01340ad83e9183105fe27b81f282eb000400683d7077a06441f48cab01fe25444988957129a0bdc173415387ca004408d84d10ac62fd414080670c7e0a4c23981cf02fe127c0d041518b6e337a0a7c5cb0576056c0ab845d0b45039e0738b3c8237159c080c40b07ca345400840f1938e269c13389b481cf2c0458f8b3908b62d0a071c7f1100a099c3fd40c9800223d2063c0010d4102ee16280f0817327142aa404b8002012a04ec0011025025e13a8eba811f203c3ff840504e63b72044c41705c501f620285de80f725b4000c0010d9a0222032cc011669004e0b581a5024e004a027c52319c101061378d850035005e27080ad01960ce2001cbd70b1a0abc6e781530972022c65d40018002176c0014015802a0db2001c0010006005c07382cd03ea0ff404486b5009e07340328be9000e02d41ab8d070a4a279200bc0890006031c00081cd00ca001c1ab8017009e236a001c001000610540fa83fd05a22fa435680b50116059c64881508007000c0448041000201cc0fa83fd039a379c032800706ae239c07182811151000e0fa800301b60f1c03d80178082005c16782cb1bce2312020c00303ea0ff4047804101ce025c02786bb13ea1b2c0d540418006023c168804103ea03244e08ee9149901060fa82a7082a036c2f0827900fa16fc2e083750b1a010204bc2d1002d000e000807303ea0ff4001841501de03b404580b5012e039c1668330812f0d7c0a840178d8e07d2001c001011201cc0fa80ef0116028c04e8017018e000c03288d106ae137c46d401787fa005a047c1f507fa022404b80c702ea023a04bc08903ea0ff411b84d902ea0bba047c0e711a60b3c188407d882a0b0c0fd407b88260ff416888211b8a36e421686b50be217cc027858d0082039c0d589e88003000463b4041979e2f4c1fe82a702a229b40bb807b0046040405c4001823602ec0008d09082607d41fe86b5009e010446a871b13be) (ReplayFast.packedGroup 6 0x284c5088a150cbe21b43fd809305830f3c55942a9845a31541fa85b91a51038e702816b089a049c014814904e203fc0098ef11d7e3c6c071402982d60334226801303be3bc40938e05033604ec01484bb01a6168c1ab8e9f0b720aa4587827513d619b44f742a99426197c43687fb01262ad214bc06d01a5081614583cd0672015c04e41df824e18dc0b580cd01a60d5c0ef820484b30adc0f8829703d9008e15785530836008a128c5ab1e4a0cbc1928b8a81a3148c068423f817a32a2119c07d0b71067e2d18d14832b067c516823f0466030c6c6888f032a298a0cfc19f14ca291c11f82330186363444782a1082e148c05d82771459067e11f8233018636344478a4707aa28b413b852514c62cd420189530e4a062413f819e846705e452382331c0a241453184011cfa28b2119ca47145a299411980e9120908ce50c85b30bc60e7c531419f81fe2c240a5838716ca2c0a0cac409055e33e4287861d01722f3c5328d411c0a24120c0c61d0c4e2f4c2bd86831c1905e616d856482cf379c33441659b8e191a011c4bd004501d60b38075102e21040b280d7107a211c202869a82cb212c0b38075102e0b04420822d046e10840b28e97022e0c0c0b6884305ae01f449087a682cf05e40b388430582315442083bd04ee1494424817f8a1e1004271417982ce210c41f8075102e0b0421b8c3710920f7442589210d561e9a0b3c841058201d440b81671096148c20b8303022e335431885ef1abe21220b3c0751c0a205a0b2c275108101d642482c102ce210c20081651082149470f8e7d166a212c41f818919a20f5403a827d184212ba0b3c165109e059c11387a682cb059442441679092059c427816582ca210c261884082cf05e4421816708360aa441f8d6f107a35343178bd7108e12f420286130aa105e6151816782f22114274884902ce212c287835a82cf21141608849079e0f540b34179908e106c0398eeb192620f20bbc0e50011059e42784cd108e12f45cf407585a201d20b2c56105810586288850f12ed057659a85230021055e07482e2825304a44b784c113a104a625f84bd12cd048e25e84bf1171042e1b58904820f02742008339079a03a473e836c81d338146f3861e81cf036c30f407b80f60f7c13b804b079901ee1ef804b0781018e31786331a0e16345eb859919f2041a011c2af0ca616f4652861d00462f4c0bb816506a2059a01dc0a30075017630a848b196501562b381cd00c60154094826f0246065202ac063056601541728293039a01746c1869d0285017634f81cd00c6015420682b305ca0a54351819f0ac6108c63280ff00f6052407680ef077a031405181590872083c1be83e109a20d8c0ae85210352039c0e0849701d2017413a8b6080bb01740ab838c81d30a9c1a08549080e000c30840e782fe039c3ca82cf04ea0b9a03dc1cd00c20f141bf40638d3e379c03d8375059e0f5c44685df00e2018c1d3801502a501ee02a82b305ca01ec2978b6305261a7c6f381cd04ea042c07680b5018a054c07482e3002a0dba074c275083603a419981610bc903a600a843905de03a4131410b80e21a7417782e304c60b9c08580e9911a0abc68d82dc80ab136434f805504fa0a0419840a59e0e183a02ac69f00aa03a413f84d905de098c17182cf02f20b3202ac055025204d4091815280ab0154211827101de03b411980a3014a032c0628153061a0df412c83bd027e360c1f0840d1daa05741a683650352060427c8251036a3a420c0c521014a131c0f48181037e35ac131425980aa03b4062815301de029418b8144846701540e680ef01da028c05280c500360c341ab837d04660c5c12885a1081a057412c82810ad50c5e1be813f081a0c5a128c37d1b0602ac14781ee8467015407780a3039a03b4062801b06ae032c34581e90466310c2f481be8467015407680ef01460734062801b06ae09441be830d014a103412c815c80ab073434e813b06fa108c0a083b51b0608cc02a83130a590dfe31c807109b20cc613182e305ce39fc167425984b20b9c12d80e704ce12f417b851516f614cc5bf415f826a057a15cc37f1e2107d6781826683bf062418240c383ea237c06187f90662077c4fa40c394120cc44fa81f511be27a41f3886b01860ae450643e7866227d40fa88df029a3bc403e433183ea237c1988e050606115c506811710d614ac5044001800213121f1c00114f90f860008a0687bf000465043d7800228d21e9c0010e850f460008654879b000440143cb80021fba1e3c001119d0f060008806877f00044dd43bb800221da1d3c00113cd0e8e0008a2a8743000451143998002296a1c8c00112110e360008a308713000447d43798002209a1bbc00112050dd600088e886df000446e436d80021f1a1afc001147d0d66000897a86830004500433980021fda199c00114150cc60008a0e862b00043f3431180022622187c001117d0bd6000899c85df00044ad42e7800224c2171c00111550b3e0008938859b00044a242c18002213215dc00111010aae0008888854f0004434429f8002224a145c0010f65099e000895684c7000441c425b8002254212cc00112bd0906000885a847f000453342358002295a114c0011019087600089fa841300044e441fb8002265a0fac1f5141a07ec4358ce5141108062cf814883eb)))) (q (q (ReplayFast.packedGroup 6 0x12b2079c367032a2cbc074c4ef1659017602e80fc817301845ee40a78a4612d204fc7d507ba1f4204ec34904a20002025c3470c96000201ec04b004500a617b8000804700a404e8023079a17943178bd7007a275404f83148047106c011403d820e00a608d8028804707f41b640018002058c011803d055e03a451e8a3b080602e405340e9804600f4074801311d902e628780b881d3008c01e8a3b014e00040b18525012b337c6c7862e8127062465640238002058c0118561012633b411a40238046381407480a70002058c15784090ac60c0c08b82cb017214ac04a89951a1a09f4158850b0606048416a8ec30a8210847028eaf1c9a12b40e4831b01e6021c14c84371c4d03a6008816714bd025600081631a6e14ac3178bd717de2972011c023014e00040b188f71a8218bc6c78a548127025c0fd40238002058c67682af014e008c45b88fd1d0235b43e0861d02322f3c46440238002058c6a08d1905a23a040114001830200f41af82350ac603a41c4810304120b4c000818703f6029c1568210800300f41af810304120b4c0748389046a0004202809309b607ea049c2290096024c04a862c820700f41af8235012e07ec0e381fb055a1304202803d06be03a41c480a70922040a095c2b51b01040e6b085510a1e265204ac61d179e053201ec03d0256058a01ec095007a040c3f081770f8205c44044177820600f43f08c37042a1faa095c10305b6046a01ec19905b600f40958162807b00f404ac0a7081211442e0858d012900f60bb823702060b1401e8e9b02c505de0538277020605dc3e080a703321fcc6c68163030616fc5e78cd5052d05de053819902061fcc6c6803f02c5040e081819102ee3bb405a835d1a0e165c2918bd71bc229620c8c1991b2606440b14103858a040c77888f91e0609dc053419d8c3a33e20ccc0a704ee0afc7818398832300fc053414d9a82029a04ac0db029a2e0c04580950d9206442e08bd71bc229520c8c2c505420b7c138894705e2029c21d89f681770a8c05d417792920f744a541718456029a0b5c39b069e1f0a04ac0951325058e0b8881f02c621ec1558303022e05ac44380a70a46335420b86310bde357c442417182d6221c70f80a682d70aac1ea8883080a05ac40f81710c3a3584422816310f630944308677106105c6155841d03e505ae0b18e0510f5058e16280a70cce2212095cd350235029e0b18a11014e064447040a782c6284405383a119ce26d4081812b042a26020b1c3a10ac2287405383a101b628940b388e11826101425e802310de34d44c084cd055a05dc2bf40a7814e28441d0816302e2029c50883a102d621bc07488e119de1ff46ed89b505a6302c0e58247007905c63fe898102e208945124171814e28442b083a082d70abc0538a110ffa0e8450e81710b2618a432981638ac22892053c2db0ffa28741108981044e2894162816311c206646ca811b1266029c0b5810283333c0c50f4191943a058e1d081630303364c081416390de101c15082c302c61ff410186c912fa164c31485390aa9058e20d818119f2287a087c7fb100a1eac34287f0820719d42918a20812f025c02a805681930acc74a8caf08ca058a04fc09700aa012c014409780aa1934159803d07ca043c6b98be704fa004404f83eb061a09bc00d85090286064402384ff04623054109405783be00a4025805706f20eec153826105a20674116827519be341c15d8631016e16c4120826d05a634fc0cc82a5188e01d2031c525059609d41168bcf0b5e025c2da855b04da0f1c0e28d8880af00a4031837500960dbc02b839080c7018c01483d3009601ec1d34063890e00a405b804b1caa2ffc125803f01923a34069402987a20a2c014836d079a081411b8409055e0f8c0318d4080f72b0c0814029851600a41e082a100f60802014ce6906720a2c2048c250c3a2f3c0148e1b03ad0b0628880c285530f540a2429780260042130c52507750876292838c8437086c10b831104ea0d6210dc3bf04ea092a100c3c107c602ec0fec41703ad077e00980c683af004c25a41198a3a072c08c41639b92058a0d3c1b9095905de2758b2e82bf01840af415185021c22092cb4109d62eca08cc2d30196069a078c8ad02a2256206bc3d90d5a01cc0bb80ec81a70d646b08340819b033425f84bd123103360ca84c1123902a61ac82a719da0d0204ac1d7012a372c0488882812b023c6e5401d893e0072049c5110439023e049809500e900a661b83ca8027381400983d50acd004e09380a90052004c668819e805338142b2401381a6173c06680a90052035c093816b1b6a0a54146801303be3bc4212819f02320624189852d089e023a069c5cf019a36d4149816b024e05146c18296811f31541fa80ff089a034c0a48271011e03c410d87f30d361ff2047c041036a13dc0f780af1e36180c0478ba081a7066c09d80d303fa12ba069c1ed099e2bbc79c8b0704f20492066c0a9002605ac77881271c0a10940cf85650232062461980cd089a0a0c10040cd9b6a0a3414981271c0a05142738da704c20a0a014c12702d603346da829303be381401481451b06034c22c806d01c724f449f87a1128100a609380a902d6004c0ef8ef11c0a03fc22680290cfe052413880e301a600bc16e82a910be1fc44f589ed13de024c17b82c085bb) (q (ReplayFast.packedGroup 6 0xa0417182e7059e3b6c133417f8a4605e606d801082570a04095824482e32e045c981db153505b60d781b50c35055e5968205162905462b3813587aa039a095c1c300b20642091cb1f164e075c59e411b87aa309a08cc0db002600441c980e6808712c4021847f040e169208bcebf0229041603b804e8113080459c403b828204dc15c400f856e061413f800f01ae38e401d8170802b266471280890fc60b6c00a863d15f6260a044c10512ea09e404482f4820b260c17a8d8d00ea09dc01f8525117226641ee817f0d82266a044c1051b260222082c97500ea04144cc4089933602244cc40ff9a6e048c31780ff17ae33bc0598cfa81c7045c18140bd9da218bc6a0400381c623c41c8856101c623c408c88bb114e0acc47280bd0f8a242c14080191b0230e441188cb05261024492869b0c5e23643278002823302f43e2821701c623c41c881190ac2242a08cc0e311e2232c45381190256208a08cc0bd1c0e1f12078c30b0791038e16d80bd0f8a005441180bd0f8a088407188ba817b229c09a88d911ca08b4078890b017a22ec25f811b11e20a940a78d6904ea16b42bc82430a9a03fc1de8150817b0e4469a882301e202f447881191196102409a88d90d36239209ac0f112160e44453811b11e232fc47288cb124a18bc5eb8219117634d433b84091045046e16d856501e30e4407888bb1a6a208c071856111e103c61c8856111e2229c10a870d1195038e16280e31d362362071c0e30c522f7c6e7850b097203c40c5808b1136229a078c2710efe229a071c5c50b26060c5b3827101160bc445340bd92160b1411188bb114e23fc25e856911ca3294138827301160bc446c40b3855e0ab403a407b87aa01f2027c157009e158409a8303016601ec05e819f0a4203c205ec157009e02b403d852f00e6158413e81350282004416084d1017a05e419d8064817b046c5528bba80f702cc09d8157009e33bc09a830300f6205441682c9083614942ae862f17ae3adc419407b816604d40ab804f060609c403d88a3045a350c453407b816639fc36a807a8167055c02780ad0ac201cc13e813b19de030c3e6882b1d0224b2056c0ad026a055c027827d027633bc1818271125e071405e841b1a7620b40598926817b205445080b397fe144431185790a96153c2928201126902b609a8157009e02b413e813b19de0c0c06188ad127639fc41d40ad809e15840ab404f809e306c02780bd0aca02cc0718157026a050409d816d00c2345c0f6869d030234542d181ad015a073444e418184e2084c05d80a5033a208c47886f9120d05b609d814101c602cc05e804f02ae04d4138816d033a02946688f070176067c0ba404f817a02cc0718157026a050409d827100e6345c0f68459030207cc0e8821102da06742858cd10492094c59a819f0532191402782bd07510846268819d114d06060a0815700e604d419b8235030107ce03980b3017a227a0b6c82311e205b4472419d95aa0e2a0b6c2bf054211442e08bd70aea25f42c8410b815e042a05dc1f3164a2cdc0e48b18816f2c541018b2a8167159405d824701c6055c09a814118aa0fa41f581ed016602dc030869d042608a2059c157028204d462a83e903da107c05d824701c609c42d182550a4205b403c8027016606743d5416d883e31541f4869d018203ac595808b02da2d9c701858a8177055c09a814104e2315410885a30a42106c05d42118282091c108804d0bce0c646458f0700c908460ab8141048e306c071813518ea07cc12584f50422089a0f9c24f03e6080c589424f9646075c58b424b828204d40c0c0110a5e0602059cea50165091e0718157028209c40398247002210642b280b705463cd473985bf09a62f4c6c58e0c816f004412580b719ca201205bc4df1be202d405b85eb09c226ca125c7ab0a46341c05a80b710aa13842f5424782ae04d40a08246833b1a9c4028e030339091e1ce8c54846b107419b8d17076508ae5c88b7f03922e82114c41f049d084e2458212844f08cc2688b87176e07245cc4213818217aa108c06100e6315468b8f110d3a030434b41ed9e220a0a0b6c20110f9057e0e288ac82370e5c1ca8aec81c7055c08d813b0816056c14785f90282026c68b815e817b04ec0a0813502ae08440a0802d00de038c09d8141026a055c05e842102da0b5c013802b052a0a340f687ca817b10840b68293195201ac05e8d1701f90846210816d05263154779826a84130e0c59a41f581b6015a0abc15704e20b3416782bf03e9055e104805704fa0b9c167813b1956055c1fa8e7c841309f4173814100e601ac288830104b61344133802904022e12000c32b00010816196800084070ca40004201879e00020fec327000107ee192800083e70c8c00041db864200020ebc31f0001072618e8000838b126400041238786048a0cfc3d5033d06ae27a85a682cb333c0b2403b80d600ea0ccc0e50d6d005606d811a801f003c00a41918b42012a0c3c1db1229018e1b783750ace025c18782a500c6187467d8390830306ac34a417997362e5c57383b7053905ae0e582b305a60a62091c443050e143c20082850bb2349a085c4cd02d62aa4091810a82ef12140b4c169063105c60ac837a82cf29c40004163801203ba020c041069600020a6c169070104860bc8a4c820f19bc35e4103836e) (ReplayFast.packedGroup 6 0x1dc02a4133875e04ca093c15702ee013c08281b90165043e0bb81c51b8e3ae40e28c4901c611bc6ea8dc708ee05dc0a58271028a049c0cc81a902fa125c19a84f70762133429085a904b20a0478d821f021e180c14d854b0c22185c5eb85c51b8215d20e2c1770082070e27b84650d161e6c25341bd806e31220ddc0af01022f1a08ec11d007906be5ac8b5103922d52023cb771712075c5ce4023808e008a078c0f1004506b6154802280f701ec011400f801e008a08dc11b004506a66c9802281af035c011419f833e008a0d2c23f0045066668b8022832f0e3c01141918cfe008a0c6ccef0045062e6c68022830f3454011418399b2008a0c0c5eb004505fe2fc802282fb10740114179886a008a0bbc3d50045047620f802281a70f6401140c78ac2008a05ac437004501ce2058022807b2cac01e8073017a02a659081c9162900f6011807300d601c40548bfd090a345c01e84f5095617ac0c480c105d500f601e80a980e602f4059409797022a6c1028baa80c709ec2b2405798aa008a02ac4ad0186129a01ec0710349008e2b18567007a008c04b80c70846018c05482b1179209f414986b300aa35c4317859700ad02a60318567016a034c02a8567012e02a475a821c81a700f401180c7023a02f410e83e109a22c7c0148525074502d601e8023012e337c683862f016a2f5c77680d280c7159c06381df00c6025c0ef830f007a008c13e86b300aa33b41bb40d381a633cc12d416b81c611ea0adc589026e1752071c02d01c500d60dd81c1006a34720abc46f16c903fe683814e802b1c7400a401d82a213dc0e9801c81c700cc07740758fca01d43ef82c50cce1f7203ac0e3096a1f9470287b70fba350460880231a1633e43ed8d8d00e9038e0ab87df0fca008c07f828505a21a6407187b682af0f743f240a78a5e029c59a41558f9e1f3473f87a482a317b40618580826b03941b484f901e504a65bd8ba503ae2e3208cc545164d030e2328b2f0946030c2b2401586ce0052061c0c308ca128c233846b02320ac40a885111665030e232846b0232128c2b28cfd08ca119c251856508d62bbc0618119087e10f409a82e502a20b4c636815509aa04a20aacbb1047a2d7a0a8c5650d020f6a061c11908d6119c25181510186128c08c8467046e0b045b0410d821a2dfa0a8c4a3023211ac23380c308ce11ac577823d1665030e061813592262f2c2b24117822e2a5a096c2fb0c1900060008b77150a07ec5b84001825a00040ed8b88825b2a2c0e48a908137026c5bd4117822e2df208cc28109461592086ca9900022e8204dcb8d03b62a5202ec2c10201005600a898a808f011c20580b90aca068428c85c8808f363420585fb00ba0424086867909a2011c04d85190d3a03b408c805307b218aa02ec40b02b60a3c2fc809b1b1a19e4268812d01ca1a74039806118e204dc02e412d881617ec1aa811981da02f4080805306d20752023c10901de1ab407580470d3a04f410980bd0455045e0ed8b8e822725044a1882f047224a2085c943105e24a456188a482032e4454c81db16fd03d60a5856f0081039e02980c106c610e400d8109041d0386230846316f5036e6fd8aae81ab055c53b40bd999e306c07740b3816e2cb202bc35d1aee02d426980d480ab015c059805500e902ce1dd80b3057602f41bc84c3053d02f605e8023025a098a05ec0b304420aea059c0bd048202cc6b782a681670eec05e8241186e0de41698097016634fa05ec3bb01b60a9c116809700ea0b1c07080bd06f103860fa8de70045036e0708379012e01d40e380b3077609a430e80da81c30b545e5826281bf2d6c5a881d716a9036e4ea829e81932c8458a81d7165902460298176811f143c4a04089805e31a2010cab11572080c55b4019807a04d4047802105020464048801901122cd200cc561091214bc00c838f039d0066140852f05d206a40c485210ac2036c6f981c1037a01dc18280bb09ae123c0a3852d089e141426480191b1a2f2468f8439052a042c0578ea51ae9006614080db032e006408b8cba812302446688b34812300f40478021026a14840bf809105022e8a048c2810ac20ba42688f0706a6310c03b843304ae06ea047c021026a023c59a80910192037c5d18e7b0111037e09a811901b609f402784d1125e29ec06f80e105122aaa064c08f08a605e2048c5610079023e01e8561026a06242788c33011e0b84257408f979224bc599408998062c3c29f8b38804300f41698021181604045e4813501b6134406480f5086602240c080af01cd02262688561011e089404882c101122252047cc0b011d03d601e82d3179213441728c0b0ac2040409a80db02aa2ccc1608225011e039e5518545154d023e047855881930b4c5e484d100420b941488c0b020204d406d892f019205540be8aaa81932c3c0898af3028e052c730819915b2061c5554021807a0b4c5e481f9026a0a0402781510566072c2b080c901ce107428384d101ea05140c6892f00422b6207ac2b303960b4c2838131076a03d40b541518502013c08082d3179213440a880db14f603840c0c0af155505461408bc9125d040601e80db020100f606d803d07c2155a09ac13502a2060406d803d09a20f8404b8119161e018c10d82d318ca2dcc14d8291111a3b4c2aa4181826a036c01e81510232))) (q (ReplayFast.packedGroup 6 0x3ba014c13700960eac26b8028809f097412f82b7092501360688b34804b122c012404982ea0322021c52f0053034404b402781da012c1b48025807613e200dc0d3017a03b40bb84ad0096014c18c868b091e01a4005c01b001613b407683690096034c05e400b81a6006c274800b00aa12140b58028803713a406980270036010c0d381cf00aa2d745a08db70049010e09484ed009a122c05a8360804f034c26880e909d2069c0e7800b024a13ac5af85391761006e19e8c1a800702f405980390006121402a4003816613d40638039061200f402b801b07ea01cc3398ca30196000c00e8163021a03bc02f855f04e2053c04584e50a220fcc26188648037031c00e84d08017120402a4007800e0dc4076804d02f20dcc0758083004e006c659803b001602c40bb813d00e204dc18c80fd1e2202ac21e828f181d002e00380ed027a0682003c0430182002c003803b017a012403884ad019a04a2024c0bd007603bc0258029095a01241a981a10dc602c2003c0b50bfe010c00580c1016a00ec048804f087a01640038305034202c409a80ee80b302d4062814c8087002c09e80c1018a03bc017801b021202c2005c0c1018a02d401d804300360164005856f01ee17fc0258055005210e4783805c8053045c275809a801700ec06280430016030400d803b00b2010c05a817702860c040148ded00c613b402585ff075a01a6067809680c712b461c8564805300a40da84ac805303bc0f281e1016a00ec276804b032a17fc07d829905c204840148b1480b303940f88477020603ca021c0070d1d002e06280c1016a00ec005801b01f217fc09b8043095a11ec04d8059009213ac08b405980c6140a024cc1d00b9010e0b2804a8077012400bc4f7018e005c02180b5008e04dc09c8dc70096016430481c1074a17fc076801114fe027a00bc0470c3e010c024804709ee031c0bc80b5007601640ad801701720c642238f070d3e073403480ef01da054c04580a303d607a407381bf1e3e01ec08940698d3e050409e807100d60b64034807b021501a615b81068077010c02480471b8e13cc27b80c70096050409e807100d600ec09180690b72097c0f3825d0a5e08c40364069808e14bc038813d028213cc27b8179016a01a4497806d80d601c4030825f08e2079c0bd8475092a0a4c04680bf034501a603080470c32204434f869d02de01f40438e271e5500ee0358071027a0504063846d18b613441dc851703c60adc70e803b0cd6069416c40499b8e012434580550191019e5c98bab03ae2e02024c68b0091013e029816880930c2402480551b8e0352024c621000605d2021cdc7016613dc3458054807b2ff42ce80ec807302a45954033818e00ac0378005061205dc016c17d03320d0c1838189076100ae03b8005061205dc0be81990919008614080ac800b000c002807700da0c0200ac1770175000e002800300ee00cc00a81b1037205dc0cc8013008e049c0a8800109d213445818b1b15ee2c7458f80430a7203fa001c00502ee01dc0238003016606dc5778463002a2cbc0968e670002134200ac1770332031c093400582ee05f40108199009e0014078833b07621e1459181191609003627a8196800b05dc006802102fa00f403c802b005a02cc0d48177008e05f401e80051d5a121409984ab018e036400a402d833205f41d8809301750036010817700920134034800d01750086016817d02ee00f4010804f160900b619f817d02ee00f40108b250a8e05f40bb803d00420cfc5ca86910a862e5a010c02d009a0cdc03c400d876e120c17c4005800a003403c400380e200e40d4807700521ec42038c1b008e05dc00180af0fca1c7404c84930041000e03880770ffe06a4023817700ce07c40018eac80cf06cc0db81850fea09d45ad820316b1000e04081a9008e37b40dd81ef1b6a1fd415980030e8a201201cc077183601c40368047035205dc01c81b7037206c45778b150052019c6f681f11d7e3ab40cd80810376082c08a8b0700ea2b4c5a48adb047607fc4d540758a8a155a033c0770352011c0388c1b007206dc0dc8b15005202bc38e80db130a006413b898c807301dc60d8033965a05dc03b80b6800300741858000803b0004242817700aa00cc255827f0072046c0a5814909ea04441d7826f03020074042844505fa0b640fb40398002121401984ab061a011c0d4833f085201b40338071003606ec0f88014806700040bb817d018600cc027804d1cee00f46bf40338002121402a8189006609c40bb846708d20434061846b008e06a40c3819f07ea13d40988d011e323c8c711855f122e03bc045808f033a139441a40338186147c235846702ee38fc48984f5031e08340c08163122d0006023817702fa06641d8878500020cfc23b85fd01c600cc01c8f1b0e3a01d2000c17d02ee06641d8818902fa05dc0cc83b10f0a120c00080470a5a141409784ab068a013c12f825d056e334a097c27f1c1612a2000c17702fa04440cc83b3025e17f41a280008267049c02a83f10d25049e0be8055039e0932087c1550f69017e26885b90219011e0bb805f028a011c0de81c280bf011c0de8177008204ec097819f00be05dc2574047821e05140238177021e049c02f8ba2808f043c0938177028e055c0a28133068608ac0d78545008d051627b868b0ae2) (q (ReplayFast.packedGroup 5 0x2400280d30002001c13e82810042006a003c00501a6002c0018001001a01c409581ab000d00360068005001e034c0018001095a00a465b80110a5e03442568b6315d22d2c5d5826502be076441640118016068a006c00501a6000c000813d001a12b42b78042801b001409e80ef005e03b40698003000204ac0b5859d039e0d4c00681670a7205c2007c00500060004039861f031606340c185fb021204f409f8045003603b402880348017001406980030002003c6b7803b09a214bc00580cf05822ed2007c003001300640534005800614bc0018005001e0572002c281009a000e0018001000a05dc09940058002000c0028281005600240cb4005800600040158177003d000e0088003002600141848014802700cc60d40038032004c13e82811c0a06a408781770022000a009c17701ea00460bb80331d71003e06b80028013120402a8c5d08d20642000c00105da002400080110026002400080c700221ab404580d704e2003c01188a9002e007443a84c310fd007620183ff0c8a025200bc023149228bc01f88908027034c08e8588801f002435680d3023a2fa4252800f00820da46ea84f8801f0024069807700b50036080847b0095002600780010006187a000c00900020e14625817705fe06240324009800205dc0048041002e02ea004c177018e061c0d480010006007426880090072054418483af194600140d6810d01123c6c301400982ee0004001818707d205f41d88309000a13440868603008e06a400981511e36060414480af001205b4497400181a60004006801f82960c2c04e8345006e17f2006c0d300de0014184800d0059005e1848004800304140698eb9018e12940008282801f003c0bb852e801f003c0bb815c801f034c05e800f028201c4030813702ee005c2688025007a0e0c10480dd16c22b941798678802f003c00b80d3017a0504030813d02ee007c0138025804a0322013c25f009e124c1178158803f01c406981770061005e0698017017a003c0a080c700d601c4030813d02ee007c01380319e0e0294024402784be19bc5f18193198214c401280df00ce14e4091401f82fe05dc26882331665003e07680d302ee02f4013803d00a6040423380a50f0a145c05c80cb02e2113c27d84d101a602f40bb803d01da03bc03f818b001e06ac26780b1022e2cbc00f8031096211f4577817301c2047c67a405380a6034c05e8177004e03bc06384f704662cbc34f80a11a3a2bbc0ee816080a7062c28580d3017a009c07680ef00fe13dc02986e31e2e02c2029c0d302ee00f41c180d102e1008e011801080972ea459381fd14f500a60148137199e) (ReplayFast.packedGroup 0 0x600042b240038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20900 : (runProg 6 (evenMask 217) (s20900,get4 s20900 0) p20900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h62 h63 h64 h76 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s20900 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4843 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1155 24),(R Z5620 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u62 (R u45 Z2335 45) 62),Z3774⟩,⟨⟨(R u65 Z226 65),Z5143,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u76 Z1456 76),Z6833,(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u113 Z2602 113),(R Z4156 u102 102)⟩,⟨⟨Z465,(R Z5279 u102 102),Z465,Z465⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z7420 u16 16) u80 80),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u113 Z2927 113),(R Z4374 u91 91)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5444 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z2133 u106 106),(R (R Z7746 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3385,(R Z4598 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5064 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1215 24),(R Z5666 u91 91),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u109 Z2412 109),Z3875⟩,⟨⟨Z284,(R Z5195 u20 20),Z284,Z284⟩,⟨(R u29 Z1503 29),(R (R Z6932 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2666,Z4204⟩,⟨⟨(R u76 Z539 76),(R Z5329 u20 20),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1822,(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),Z1822,Z1822⟩,Z2999,(R Z4441 u106 106)⟩,⟨⟨Z972,Z5494,Z972,Z972⟩,⟨Z2215,(R (R Z7800 u40 40) u104 104),Z2215,Z2215⟩,Z3496,Z4696⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5090 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1329,(R (R Z5718 u102 102) u106 106),Z1329,Z1329⟩,(R u113 Z2508 113),Z3992⟩,⟨⟨(R u103 Z330 103),Z5218,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1555 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u62 Z2754 62),Z4231⟩,⟨⟨(R u76 Z611 76),(R (R Z5366 u20 20) u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1864,(R (R Z7481 u16 16) u80 80),Z1864,Z1864⟩,(R u60 Z3066 60),(R Z4492 u91 91)⟩,⟨⟨(R Z1040 u88 88),(R Z5535 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2244,Z3615,Z4774⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5117,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1358,(R (R Z5796 u102 102) u106 106),Z1358,Z1358⟩,(R u49 Z2529 49),Z4123⟩,⟨⟨(R u24 Z365 24),(R Z5248 u91 91),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u128 Z1639 128),(R (R Z7304 u16 16) u80 80),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u103 Z2823 103),(R Z4294 u20 20)⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5418,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u103 Z2015 103),(R (R Z7709 u40 40) u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u128 Z3310 128),Z4535⟩,⟨⟨Z1127,(R (R Z5589 u91 91) u102 102),Z1127,Z1127⟩,(R u45 Z2302 45),Z3719,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4859 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,(R Z5634 u106 106),Z1193,Z1193⟩,(R u62 (R u45 Z2339 45) 62),Z3823⟩,⟨⟨(R Z244 u77 77),Z5152,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1477 29),Z6842,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2612 113),Z4167⟩,⟨⟨(R u76 Z486 76),(R Z5293 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1765,(R (R Z7437 u16 16) u80 80),Z1765,Z1765⟩,(R Z2942 u125 125),Z4380⟩,⟨⟨Z922,(R Z5449 u91 91),Z922,Z922⟩,⟨Z2152,(R (R Z7769 u40 40) u104 104),Z2152,Z2152⟩,Z3427,(R Z4603 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5073 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R Z1223 u20 20) 24),(R (R Z5674 u91 91) u102 102),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,Z2435,Z3879⟩,⟨⟨Z294,(R Z5202 u20 20),Z294,Z294⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6941 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R Z2676 u124 124),Z4210⟩,⟨⟨(R u76 Z547 76),(R Z5341 u20 20),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1832,(R (R Z7459 u16 16) u80 80),Z1832,Z1832⟩,(R u63 Z3018 63),Z4450⟩,⟨⟨(R Z988 u91 91),(R Z5512 u102 102),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2223,(R (R Z7805 u40 40) u104 104),Z2223,Z2223⟩,Z3545,(R Z4756 u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5095 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1337,(R Z5732 u106 106),Z1337,Z1337⟩,(R u113 Z2512 113),Z4006⟩,⟨⟨(R u103 Z335 103),Z5225,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1565 29),(R (R Z7076 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2781 u102 102) u126 126),Z4236⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z5375 u20 20) u106 106),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1869 u104 104),(R (R Z7605 u40 40) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R u60 Z3073 60) u64 64),(R Z4496 u91 91)⟩,⟨⟨Z1065,Z5546,Z1065,Z1065⟩,(R u60 Z2250 60),Z3639,(R Z4784 u20 20)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5122,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1376,(R Z5838 u106 106),Z1376,Z1376⟩,(R u113 Z2551 113),Z4134⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5253 u91 91),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7375 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2840,Z4318⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5424 u106 106),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u103 Z2022 103),Z7716,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u128 (R (R Z3314 u126 126) u127 127) 128),(R Z4555 u102 102)⟩,⟨⟨Z1140,(R Z5594 u91 91),Z1140,Z1140⟩,(R u109 Z2314 109),Z3737,(R Z4814 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4883 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1198 u88 88),(R Z5653 u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2383 45),Z3859⟩,⟨⟨Z261,(R Z5172 u106 106),Z261,Z261⟩,⟨(R u93 Z1486 93),(R (R Z6856 u40 40) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2616 113),Z4172⟩,⟨⟨(R u76 Z499 76),Z5303,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1800,(R (R Z7442 u16 16) u80 80),Z1800,Z1800⟩,(R u62 (R u60 Z2959 60) 62),Z4402⟩,⟨⟨Z930,Z5459,Z930,Z930⟩,⟨Z2162,(R (R Z7773 u40 40) u104 104),Z2162,Z2162⟩,Z3456,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5078 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1287 93),(R (R Z5688 u91 91) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3883⟩,⟨⟨(R Z298 u102 102),Z5209,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1527 93),(R (R Z6993 u40 40) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2682 49),Z4216⟩,⟨⟨(R u76 Z594 76),(R Z5347 u20 20),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1840 u40 40),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R (R Z3049 u91 91) u124 124),(R Z4472 u91 91)⟩,⟨⟨Z1025,Z5517,Z1025,Z1025⟩,⟨Z2236,(R (R Z7812 u40 40) u104 104),Z2236,Z2236⟩,Z3575,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5102,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1345,Z5739,Z1345,Z1345⟩,(R u113 Z2516 113),(R Z4023 u106 106)⟩,⟨⟨Z343,(R Z5235 u91 91),Z343,Z343⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7080 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R (R Z2786 u102 102) u126 126),(R Z4258 u20 20)⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5385 u20 20) u102 102),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u109 Z1917 109),(R (R Z7689 u40 40) u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z4518 u102 102)⟩,⟨⟨(R u93 Z1082 93),(R Z5555 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u60 Z2259 60),Z3675,(R Z4788 u20 20)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5129 u91 91) u102 102),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1413,(R (R Z6782 u16 16) u80 80),Z1413,Z1413⟩,(R u113 Z2555 113),(R Z4142 u91 91)⟩,⟨⟨(R u1 Z408 1),(R Z5261 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7406 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2867,Z4332⟩,⟨⟨(R Z776 u77 77),(R Z5431 u91 91),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7733 u40 40) u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z3321,(R Z4564 u106 106)⟩,⟨⟨(R Z1144 u88 88),Z5602,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2322 109),Z3758,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5059,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1205 24),(R Z5658 u91 91),(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u45 Z2395 45),Z3866⟩,⟨⟨Z267,Z5179,Z267,Z267⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z6860 u40 40) u104 104),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u60 Z2645 60),Z4194⟩,⟨⟨Z524,(R (R Z5318 u20 20) u102 102),Z524,Z524⟩,⟨Z1815,(R (R Z7447 u16 16) u80 80),Z1815,Z1815⟩,(R (R Z2994 u124 124) u126 126),Z4426⟩,⟨⟨Z936,(R (R Z5474 u102 102) u106 106),Z936,Z936⟩,⟨Z2199,Z7784,Z2199,Z2199⟩,Z3465,Z4675⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5083 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1310,(R Z5698 u91 91),Z1310,Z1310⟩,(R (R Z2483 u80 80) u104 104),Z3980⟩,⟨⟨Z317,(R Z5213 u102 102),Z317,Z317⟩,⟨(R u93 Z1532 93),(R (R Z7010 u40 40) u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2734,(R Z4226 u106 106)⟩,⟨⟨(R u76 Z601 76),(R (R Z5358 u20 20) u91 91),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1852,(R (R Z7471 u16 16) u80 80),Z1852,Z1852⟩,(R u60 Z3056 60),(R (R Z4487 u91 91) u106 106)⟩,⟨⟨Z1035,(R Z5526 u91 91),Z1035,Z1035⟩,⟨Z2240,Z7821,Z2240,Z2240⟩,Z3595,Z4770⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5109,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1354,(R Z5768 u106 106),Z1354,Z1354⟩,(R u113 Z2521 113),Z4031⟩,⟨⟨Z347,(R Z5240 u106 106),Z347,Z347⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z7199 u16 16) u80 80),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u103 Z2816 103),(R Z4270 u20 20)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5399 u20 20) u106 106),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1945 u40 40),(R (R Z7705 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u62 (R Z3183 u61 61) 62),Z4529⟩,⟨⟨(R u24 Z1096 24),Z5573,(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u76 Z2286 76),Z3710,(R Z4794 u20 20)⟩⟩,⟨⟨⟨Z190,(R Z5134 u91 91),Z190,Z190⟩,⟨(R u60 Z1426 60),(R (R Z6787 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2574,Z4151⟩,⟨⟨(R u65 Z447 65),(R Z5270 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1736,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),Z1736,Z1736⟩,(R (R Z2889 u88 88) u104 104),Z4346⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5437,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z2084 45),(R (R Z7742 u40 40) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3333,Z4575⟩,⟨⟨Z1148,(R Z5610 u106 106),Z1148,Z1148⟩,(R u45 Z2331 45),Z3762,Z4834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4844 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1158 24),(R Z5621 u102 102),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u45 Z2336 45),Z3793⟩,⟨⟨(R u65 Z227 65),(R Z5148 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1461 u91 91) u124 124),Z6839,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u113 Z2603 113),(R Z4162 u106 106)⟩,⟨⟨Z476,(R Z5280 u102 102),Z476,Z476⟩,⟨(R Z1761 u102 102),(R (R Z7434 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2928 113),(R Z4376 u91 91)⟩,⟨⟨(R Z906 u20 20),(R (R Z5445 u91 91) u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2146,Z7748,Z2146,Z2146⟩,Z3395,(R Z4599 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5066 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1216 24),(R Z5667 u91 91),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u109 (R u103 Z2419 103) 109),Z3876⟩,⟨⟨Z285,(R (R Z5196 u20 20) u91 91),Z285,Z285⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6935 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,Z2667,(R Z4206 u91 91)⟩,⟨⟨(R u76 Z542 76),(R Z5334 u20 20),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1826,(R (R Z7454 u16 16) u80 80),Z1826,Z1826⟩,(R u63 (R u60 Z3005 60) 63),(R Z4442 u106 106)⟩,⟨⟨(R Z983 u91 91),Z5495,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z2217,(R (R Z7801 u40 40) u104 104),Z2217,Z2217⟩,Z3498,Z4751⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5091,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1330,(R Z5719 u102 102),Z1330,Z1330⟩,(R u113 Z2509 113),Z3994⟩,⟨⟨Z331,Z5222,Z331,Z331⟩,⟨(R u29 Z1556 29),(R (R Z7073 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2757,Z4232⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5367 u20 20),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1865 u104 104),(R (R Z7483 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u60 Z3067 60),(R Z4493 u91 91)⟩,⟨⟨(R Z1041 u88 88),Z5536,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u60 Z2245 60),Z3618,(R Z4775 u102 102)⟩⟩,⟨⟨⟨Z173,(R Z5118 u102 102),Z173,Z173⟩,⟨Z1359,(R (R Z5798 u102 102) u106 106),Z1359,Z1359⟩,(R u49 Z2532 49),Z4124⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5249 u91 91) u102 102),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u128 Z1645 128),(R (R Z7305 u16 16) u80 80),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u103 Z2829 103),(R Z4296 u20 20)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5419 u91 91),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u103 Z2016 103),(R (R Z7710 u40 40) u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128),Z4536⟩,⟨⟨Z1128,(R (R Z5591 u91 91) u106 106),Z1128,Z1128⟩,(R u45 Z2303 45),Z3722,(R Z4804 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4861 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1195 u88 88),Z5638,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2359 109),Z3825⟩,⟨⟨Z247,(R (R Z5158 u102 102) u106 106),Z247,Z247⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6848 u40 40) u104 104),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2613 113),Z4168⟩,⟨⟨(R u76 Z488 76),(R Z5294 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u103 Z1796 103),(R (R Z7438 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2946,(R Z4386 u102 102)⟩,⟨⟨Z923,(R Z5455 u102 102),Z923,Z923⟩,⟨Z2156,(R (R Z7770 u40 40) u104 104),Z2156,Z2156⟩,Z3451,(R Z4604 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5075 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R (R Z5675 u91 91) u102 102),Z1254,Z1254⟩,(R (R Z2456 u40 40) u64 64),Z3880⟩,⟨⟨(R Z295 u102 102),(R Z5203 u20 20),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u29 Z1508 29),(R (R Z6943 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2678 u124 124),Z4211⟩,⟨⟨Z551,(R Z5342 u20 20),Z551,Z551⟩,⟨Z1833,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),Z1833,Z1833⟩,(R (R Z3046 u124 124) u127 127),Z4454⟩,⟨⟨Z1017,(R Z5514 u106 106),Z1017,Z1017⟩,⟨Z2224,(R (R Z7806 u40 40) u104 104),Z2224,Z2224⟩,Z3563,Z4757⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5096,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,(R Z5733 u106 106),Z1342,Z1342⟩,(R u113 Z2513 113),Z4011⟩,⟨⟨(R u103 Z336 103),(R Z5228 u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7077 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R Z2782 u126 126),Z4239⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z5376 u20 20),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R Z1870 u104 104),(R (R Z7610 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R u60 Z3074 60) u64 64),(R Z4498 u91 91)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5552 u102 102) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2253,Z3652,(R Z4785 u20 20)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5123,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1380,Z5853,Z1380,Z1380⟩,(R u113 Z2552 113),Z4135⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5254 u91 91),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7380,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u24 Z2844 24),(R Z4322 u91 91)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5425,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u103 Z2023 103),Z7720,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u128 (R (R Z3316 u124 124) u126 126) 128),(R Z4556 u102 102)⟩,⟨⟨Z1141,Z5598,Z1141,Z1141⟩,(R u109 Z2315 109),Z3738,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4884 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1199 u88 88),(R (R Z5654 u91 91) u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u63 (R u45 Z2385 45) 63),Z3860⟩,⟨⟨Z262,(R Z5173 u106 106),Z262,Z262⟩,⟨(R u93 Z1489 93),(R (R Z6857 u40 40) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2617 113),Z4175⟩,⟨⟨Z502,(R Z5313 u20 20),Z502,Z502⟩,⟨(R u103 Z1808 103),(R (R Z7444 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u60 Z2962 60),Z4403⟩,⟨⟨Z932,(R Z5464 u102 102),Z932,Z932⟩,⟨Z2189,(R (R Z7774 u40 40) u104 104),Z2189,Z2189⟩,Z3458,(R Z4655 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5079 u20 20) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1299 93),(R (R Z5689 u91 91) u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3885⟩,⟨⟨(R Z299 u102 102),(R Z5210 u91 91),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1528 93),Z6994,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2688 49),(R Z4218 u102 102)⟩,⟨⟨(R u76 Z595 76),(R (R Z5353 u20 20) u91 91),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1842,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),Z1842,Z1842⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z4473 u91 91)⟩,⟨⟨Z1029,(R Z5521 u91 91),Z1029,Z1029⟩,⟨Z2237,(R (R Z7813 u40 40) u104 104),Z2237,Z2237⟩,Z3578,Z4763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5103 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1346,Z5743,Z1346,Z1346⟩,(R u113 Z2517 113),(R Z4024 u106 106)⟩,⟨⟨(R u103 Z344 103),Z5236,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1581 93),(R (R Z7145 u40 40) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2787,(R Z4262 u20 20)⟩,⟨⟨(R Z696 u13 13),(R (R Z5386 u20 20) u102 102),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1930,Z7691,Z1930,Z1930⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z4526 u106 106)⟩,⟨⟨(R u93 Z1088 93),(R Z5566 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2273,Z3677,(R (R Z4790 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5131 u91 91) u106 106),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1414,(R (R Z6783 u16 16) u80 80),Z1414,Z1414⟩,(R u113 Z2556 113),(R Z4144 u91 91)⟩,⟨⟨(R u65 Z434 65),Z5262,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7408 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u128 Z2868 128),(R Z4334 u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5432,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u103 Z2027 103) u104 104),Z7734,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z3323,Z4567⟩,⟨⟨(R Z1145 u88 88),Z5603,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3759,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5060,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1209 24),(R Z5659 u91 91),(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u63 (R u45 Z2398 45) 63),Z3868⟩,⟨⟨Z275,Z5183,Z275,Z275⟩,⟨Z1500,(R (R Z6861 u40 40) u104 104),Z1500,Z1500⟩,(R Z2651 u20 20),Z4198⟩,⟨⟨Z529,(R Z5321 u20 20),Z529,Z529⟩,⟨Z1818,(R (R Z7448 u16 16) u80 80),Z1818,Z1818⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),Z4429⟩,⟨⟨(R Z959 u20 20),(R Z5475 u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2209,Z7794,Z2209,Z2209⟩,Z3467,Z4676⟩⟩,⟨⟨⟨Z87,(R Z5084 u20 20),Z87,Z87⟩,⟨Z1321,(R Z5710 u106 106),Z1321,Z1321⟩,(R u49 Z2505 49),Z3982⟩,⟨⟨(R Z323 u39 39),(R Z5215 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1534 93),(R (R Z7011 u40 40) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u62 Z2743 62),(R Z4227 u106 106)⟩,⟨⟨(R u76 Z605 76),(R (R Z5359 u20 20) u91 91),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1854,(R (R Z7472 u16 16) u80 80),Z1854,Z1854⟩,(R u60 Z3060 60),(R (R Z4488 u91 91) u106 106)⟩,⟨⟨(R Z1036 u88 88),(R Z5527 u91 91),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2241,Z7830,Z2241,Z2241⟩,Z3596,Z4771⟩⟩,⟨⟨⟨Z139,Z5110,Z139,Z139⟩,⟨Z1355,(R Z5769 u106 106),Z1355,Z1355⟩,(R u49 Z2525 49),Z4034⟩,⟨⟨Z353,Z5241,Z353,Z353⟩,⟨Z1606,(R (R Z7265 u40 40) u104 104),Z1606,Z1606⟩,Z2817,(R (R Z4278 u20 20) u102 102)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5403 u20 20),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1946 u40 40),(R (R Z7706 u40 40) u104 104),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4531⟩,⟨⟨(R u24 Z1107 24),Z5577,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R (R Z2289 u106 106) u124 124),Z3715,Z4800⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5138,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1450,(R (R Z6790 u16 16) u80 80),Z1450,Z1450⟩,(R u49 Z2579 49),Z4152⟩,⟨⟨(R u65 Z452 65),Z5272,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1737,(R (R Z7416 u16 16) u80 80),Z1737,Z1737⟩,Z2893,Z4350⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5438,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z2121 109),(R (R Z7743 u40 40) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3337,(R (R Z4594 u102 102) u106 106)⟩,⟨⟨(R u24 Z1149 24),Z5612,(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u62 (R u45 Z2332 45) 62),Z3763,(R Z4838 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4852 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1161,(R Z5632 u106 106),Z1161,Z1161⟩,(R u62 (R u45 Z2337 45) 62),Z3817⟩,⟨⟨(R u65 Z232 65),(R Z5150 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1468 29),(R (R Z6840 u40 40) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2604 113),(R Z4163 u106 106)⟩,⟨⟨Z478,(R Z5281 u102 102),Z478,Z478⟩,⟨(R Z1762 u106 106),(R (R Z7435 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2934 113),Z4378⟩,⟨⟨Z920,(R (R Z5447 u91 91) u106 106),Z920,Z920⟩,⟨Z2150,Z7751,Z2150,Z2150⟩,Z3417,(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5067,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1217 24),(R Z5668 u91 91),(R u24 Z1217 24),(R u24 Z1217 24)⟩,(R u109 Z2421 109),Z3877⟩,⟨⟨Z287,(R Z5197 u20 20),Z287,Z287⟩,⟨(R u29 Z1505 29),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2673,(R Z4207 u91 91)⟩,⟨⟨(R u76 Z543 76),(R Z5335 u20 20),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1827,(R (R Z7455 u16 16) u80 80),Z1827,Z1827⟩,(R u63 (R u60 Z3006 60) 63),(R Z4444 u106 106)⟩,⟨⟨(R Z984 u91 91),(R Z5509 u91 91),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z2219,(R (R Z7803 u40 40) u104 104),Z2219,Z2219⟩,Z3506,(R Z4752 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5092,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1335,(R Z5720 u102 102),Z1335,Z1335⟩,(R u113 Z2510 113),Z3998⟩,⟨⟨(R u103 Z333 103),(R Z5223 u91 91),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,Z2764,Z4234⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z5368 u20 20),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R Z1866 u104 104),(R (R Z7486 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u60 Z3068 60),(R Z4494 u91 91)⟩,⟨⟨Z1042,Z5537,Z1042,Z1042⟩,Z2247,Z3619,(R Z4777 u106 106)⟩⟩,⟨⟨⟨Z174,(R Z5120 u106 106),Z174,Z174⟩,⟨Z1368,(R Z5803 u102 102),Z1368,Z1368⟩,(R u113 Z2549 113),(R Z4126 u20 20)⟩,⟨⟨Z380,(R (R Z5251 u91 91) u106 106),Z380,Z380⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7345 u40 40) u104 104),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u103 Z2832 103),(R Z4298 u20 20)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5420,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u103 Z2019 103),Z7712,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128),Z4538⟩,⟨⟨Z1138,(R Z5592 u91 91),Z1138,Z1138⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3733,(R Z4806 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1196 u88 88),Z5639,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R (R (R Z2381 u102 102) u106 106) u126 126),Z3830⟩,⟨⟨Z249,(R Z5160 u102 102),Z249,Z249⟩,⟨(R u93 Z1484 93),Z6849,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2614 113),Z4170⟩,⟨⟨(R u76 Z496 76),Z5298,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u103 Z1797 103),(R (R Z7439 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u62 (R u60 Z2957 60) 62),(R Z4396 u106 106)⟩,⟨⟨Z926,(R Z5457 u106 106),Z926,Z926⟩,⟨Z2157,(R (R Z7771 u40 40) u104 104),Z2157,Z2157⟩,Z3452,(R Z4607 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5076 u20 20) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),(R (R Z5676 u91 91) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R Z2458 u16 16) u64 64),Z3881⟩,⟨⟨(R Z296 u102 102),(R Z5204 u20 20),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6956,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R Z2679 u124 124),Z4212⟩,⟨⟨(R Z564 u91 91),(R (R Z5343 u20 20) u102 102),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1834,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z1834,Z1834⟩,(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z4470 u91 91)⟩,⟨⟨Z1023,Z5515,Z1023,Z1023⟩,⟨Z2229,(R (R Z7808 u40 40) u104 104),Z2229,Z2229⟩,Z3566,Z4758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5097,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1343,(R Z5734 u106 106),Z1343,Z1343⟩,(R u113 Z2514 113),(R Z4014 u102 102)⟩,⟨⟨(R u103 Z341 103),Z5229,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1567 29),(R (R Z7078 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2784 u102 102) u126 126),(R Z4254 u20 20)⟩,⟨⟨Z671,(R Z5377 u20 20),Z671,Z671⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7630,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R u60 Z3075 60) u64 64),Z4515⟩,⟨⟨(R u93 Z1076 93),(R Z5553 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u60 Z2254 60),Z3654,(R Z4786 u20 20)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5127 u91 91),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1382,Z6724,Z1382,Z1382⟩,(R u113 Z2553 113),Z4138⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5258,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7395,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u24 Z2847 24),(R Z4324 u91 91)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5426,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R u103 Z2024 103) u104 104),Z7721,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z3319,(R Z4561 u106 106)⟩,⟨⟨(R Z1142 u88 88),(R Z5599 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2318 109),Z3739,(R Z4819 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5057 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1203 24),(R (R Z5656 u91 91) u106 106),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u45 Z2386 45),Z3861⟩,⟨⟨Z263,(R Z5174 u106 106),Z263,Z263⟩,⟨(R u93 Z1490 93),(R (R Z6858 u40 40) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2626,Z4176⟩,⟨⟨(R Z510 u106 106),(R Z5314 u20 20),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u103 Z1809 103),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u62 Z2965 62),Z4406⟩,⟨⟨Z933,(R Z5466 u106 106),Z933,Z933⟩,⟨Z2197,Z7776,Z2197,Z2197⟩,Z3460,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5081 u20 20) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1304 u91 91),(R Z5693 u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u128 Z2467 128),Z3886⟩,⟨⟨Z300,Z5211,Z300,Z300⟩,⟨(R u93 Z1529 93),Z6998,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2708 113),(R Z4219 u102 102)⟩,⟨⟨(R u76 Z599 76),(R (R (R Z5356 u20 20) u91 91) u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1847,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),Z1847,Z1847⟩,(R u60 Z3054 60),(R Z4475 u91 91)⟩,⟨⟨Z1030,(R Z5522 u91 91),Z1030,Z1030⟩,⟨Z2238,(R (R Z7815 u40 40) u104 104),Z2238,Z2238⟩,Z3589,(R Z4768 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5104,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1352,(R (R Z5754 u102 102) u106 106),Z1352,Z1352⟩,(R u113 Z2518 113),Z4029⟩,⟨⟨(R u103 Z345 103),Z5237,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1582 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u63 Z2796 63),(R (R Z4265 u20 20) u91 91)⟩,⟨⟨Z714,(R (R Z5397 u20 20) u106 106),Z714,Z714⟩,⟨Z1934,(R (R Z7697 u40 40) u104 104),Z1934,Z1934⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z4527 u106 106)⟩,⟨⟨Z1091,(R Z5567 u106 106),Z1091,Z1091⟩,(R u76 Z2275 76),Z3707,(R (R Z4792 u20 20) u106 106)⟩⟩,⟨⟨⟨Z186,(R Z5132 u91 91),Z186,Z186⟩,⟨(R u60 Z1417 60),(R (R Z6784 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2557 113),Z4146⟩,⟨⟨(R u65 Z440 65),Z5263,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7409 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u128 Z2871 128),(R Z4342 u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5434 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u103 Z2028 103) u104 104),Z7735,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z3328,Z4568⟩,⟨⟨Z1146,Z5604,Z1146,Z1146⟩,Z2329,Z3760,(R Z4831 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5061 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1210 24),(R (R Z5663 u91 91) u102 102),(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R u109 Z2409 109),Z3873⟩,⟨⟨Z276,(R Z5193 u20 20),Z276,Z276⟩,⟨(R u29 Z1501 29),Z6863,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2660,Z4200⟩,⟨⟨Z531,(R Z5323 u20 20),Z531,Z531⟩,⟨Z1820,(R (R Z7449 u16 16) u80 80),Z1820,Z1820⟩,(R (R Z2996 u106 106) u124 124),Z4430⟩,⟨⟨Z968,(R Z5476 u102 102),Z968,Z968⟩,⟨Z2210,(R (R Z7797 u40 40) u104 104),Z2210,Z2210⟩,Z3488,Z4679⟩⟩,⟨⟨⟨Z88,Z5088,Z88,Z88⟩,⟨Z1322,Z5711,Z1322,Z1322⟩,(R u113 Z2506 113),(R Z3986 u20 20)⟩,⟨⟨Z328,Z5216,Z328,Z328⟩,⟨Z1553,(R (R Z7053 u16 16) u80 80),Z1553,Z1553⟩,(R u62 Z2748 62),(R Z4228 u106 106)⟩,⟨⟨(R u76 Z606 76),(R Z5363 u20 20),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1859,(R (R Z7476 u16 16) u80 80),Z1859,Z1859⟩,(R u60 Z3061 60),(R Z4490 u91 91)⟩,⟨⟨(R Z1037 u88 88),Z5532,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2242,Z7840,Z2242,Z2242⟩,Z3613,(R Z4772 u91 91)⟩⟩,⟨⟨⟨Z141,(R Z5115 u91 91),Z141,Z141⟩,⟨Z1356,(R Z5770 u106 106),Z1356,Z1356⟩,(R u49 Z2527 49),Z4035⟩,⟨⟨(R u24 Z356 24),Z5242,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1611 24),(R (R Z7298 u16 16) u80 80),(R u24 Z1611 24),(R u24 Z1611 24)⟩,(R u103 Z2819 103),(R (R Z4280 u20 20) u102 102)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z5404 u20 20),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1947 u40 40),(R (R Z7707 u40 40) u104 104),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4532⟩,⟨⟨(R u24 Z1108 24),(R Z5587 u91 91),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u45 Z2297 45),Z3716,(R Z4801 u91 91)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5141 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u76 Z1451 76),Z6829,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u49 Z2586 49),(R Z4154 u102 102)⟩,⟨⟨(R Z455 u77 77),Z5273,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1754,(R (R Z7418 u16 16) u80 80),Z1754,Z1754⟩,(R u49 Z2895 49),Z4354⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5439,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z2122 109),(R (R Z7744 u40 40) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3339,(R (R Z4595 u102 102) u106 106)⟩,⟨⟨(R u24 Z1152 24),(R (R Z5618 u102 102) u106 106),(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R u45 Z2333 45),Z3764,(R Z4839 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R Z5633 u106 106),Z1167,Z1167⟩,(R u45 Z2338 45),Z3820⟩,⟨⟨(R u65 Z233 65),Z5151,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1473 29),Z6841,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2605 113),Z4165⟩,⟨⟨(R Z483 u12 12),(R Z5292 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u113 Z2939 113),Z4379⟩,⟨⟨Z921,(R Z5448 u91 91),Z921,Z921⟩,⟨Z2151,Z7756,Z2151,Z2151⟩,Z3424,(R Z4602 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5068,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1221 24),(R (R (R Z5673 u91 91) u102 102) u106 106),(R u24 Z1221 24),(R u24 Z1221 24)⟩,(R u109 (R u103 Z2423 103) 109),Z3878⟩,⟨⟨Z290,(R (R Z5201 u20 20) u106 106),Z290,Z290⟩,⟨(R u29 Z1506 29),(R (R Z6939 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2675 u124 124),(R Z4208 u91 91)⟩,⟨⟨(R u76 Z545 76),(R (R Z5340 u20 20) u91 91),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1828,(R (R Z7458 u16 16) u80 80),Z1828,Z1828⟩,(R u60 Z3009 60),Z4446⟩,⟨⟨(R Z986 u91 91),Z5511,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2220,(R (R Z7804 u40 40) u104 104),Z2220,Z2220⟩,Z3525,Z4753⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5093 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1336,(R Z5721 u102 102),Z1336,Z1336⟩,(R u113 Z2511 113),(R Z4002 u91 91)⟩,⟨⟨Z334,Z5224,Z334,Z334⟩,⟨(R u29 Z1564 29),(R (R Z7075 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2773,Z4235⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5373 u20 20) u102 102),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R Z1867 u104 104),Z7497,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u60 Z3072 60),(R Z4495 u91 91)⟩,⟨⟨(R u29 Z1044 29),(R Z5544 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u60 Z2248 60),Z3620,Z4779⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5121,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1370,(R Z5807 u102 102),Z1370,Z1370⟩,(R u113 Z2550 113),Z4130⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5252 u91 91),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7367,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2835 u127 127),Z4314⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5422 u102 102),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u103 Z2021 103),Z7715,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128),Z4539⟩,⟨⟨Z1139,(R Z5593 u91 91),Z1139,Z1139⟩,(R u109 Z2313 109),Z3735,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4869 u102 102) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1197 u88 88),Z5643,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2382,Z3854⟩,⟨⟨Z256,(R Z5161 u102 102),Z256,Z256⟩,⟨(R u93 Z1485 93),Z6850,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2615 113),Z4171⟩,⟨⟨(R u76 Z497 76),Z5299,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u103 Z1798 103),(R (R Z7441 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u62 (R u60 Z2958 60) 62),Z4398⟩,⟨⟨Z927,Z5458,Z927,Z927⟩,⟨Z2159,(R (R Z7772 u40 40) u104 104),Z2159,Z2159⟩,Z3455,(R Z4651 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5077 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1286 93),(R (R Z5687 u91 91) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3882⟩,⟨⟨(R Z297 u102 102),Z5208,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6984 u40 40) u104 104),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R Z2680 u124 124),Z4215⟩,⟨⟨(R u76 Z593 76),(R (R Z5345 u20 20) u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1838,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z1838,Z1838⟩,(R (R (R Z3048 u91 91) u124 124) u127 127),(R Z4471 u91 91)⟩,⟨⟨Z1024,Z5516,Z1024,Z1024⟩,⟨Z2235,(R (R Z7809 u40 40) u104 104),Z2235,Z2235⟩,Z3572,(R Z4759 u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5098,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1344,Z5738,Z1344,Z1344⟩,(R u113 Z2515 113),(R Z4016 u102 102)⟩,⟨⟨(R u103 Z342 103),Z5230,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7079 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R (R Z2785 u102 102) u126 126),(R Z4256 u20 20)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5384 u20 20) u102 102),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7688,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R u60 Z3078 60) u64 64),Z4516⟩,⟨⟨(R u93 Z1077 93),(R Z5554 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u60 Z2256 60),Z3671,(R (R Z4787 u20 20) u91 91)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5128 u91 91),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1383,Z6741,Z1383,Z1383⟩,(R u113 Z2554 113),Z4139⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5259 u102 102),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u24 Z2853 24),Z4326⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5427,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R (R u103 Z2025 103) u104 104),Z7730,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z3320,(R Z4563 u106 106)⟩,⟨⟨(R Z1143 u88 88),(R Z5601 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2319 109),Z3756,Z4821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5058,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1204 24),(R Z5657 u91 91),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u63 (R u45 Z2394 45) 63),Z3864⟩,⟨⟨Z265,Z5178,Z265,Z265⟩,⟨(R u93 Z1493 93),(R (R Z6859 u40 40) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2628,(R Z4190 u20 20)⟩,⟨⟨Z512,(R Z5316 u20 20),Z512,Z512⟩,⟨Z1811,(R (R Z7446 u16 16) u80 80),Z1811,Z1811⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z4422 u91 91)⟩,⟨⟨Z934,Z5468,Z934,Z934⟩,⟨Z2198,Z7779,Z2198,Z2198⟩,Z3462,(R Z4659 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5082 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,(R Z5694 u91 91),Z1307,Z1307⟩,(R u128 Z2473 128),Z3979⟩,⟨⟨Z308,Z5212,Z308,Z308⟩,⟨(R u93 Z1531 93),(R (R Z7009 u40 40) u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2731 u125 125),(R Z4220 u102 102)⟩,⟨⟨(R u76 Z600 76),(R (R Z5357 u20 20) u91 91),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1848,(R (R Z7468 u16 16) u80 80),Z1848,Z1848⟩,(R u60 Z3055 60),(R (R Z4480 u91 91) u102 102)⟩,⟨⟨Z1031,(R (R Z5525 u91 91) u106 106),Z1031,Z1031⟩,⟨Z2239,Z7820,Z2239,Z2239⟩,Z3591,Z4769⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5108 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1353,(R Z5756 u102 102),Z1353,Z1353⟩,(R u113 Z2519 113),Z4030⟩,⟨⟨(R u103 Z346 103),(R Z5238 u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1593 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2810 u39 39),(R (R Z4266 u20 20) u91 91)⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5398 u20 20) u106 106),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1943,Z7699,Z1943,Z1943⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z4528 u106 106)⟩,⟨⟨Z1095,Z5572,Z1095,Z1095⟩,(R u76 Z2277 76),Z3708,(R Z4793 u20 20)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z5133 u91 91),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u60 Z1420 60),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2558 113),Z4147⟩,⟨⟨(R u65 Z441 65),(R Z5268 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1723,(R (R Z7413 u16 16) u80 80),Z1723,Z1723⟩,(R u128 Z2877 128),Z4345⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2029 103),(R (R Z7741 u40 40) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3331,Z4572⟩,⟨⟨(R Z1147 u88 88),(R Z5608 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2330 45),Z3761,Z4833⟩⟩⟩,⟨⟨⟨⟨Z35,Z5063,Z35,Z35⟩,⟨(R u24 Z1211 24),(R (R Z5665 u91 91) u106 106),(R u24 Z1211 24),(R u24 Z1211 24)⟩,(R u109 (R u103 Z2410 103) 109),Z3874⟩,⟨⟨Z281,(R Z5194 u20 20),Z281,Z281⟩,⟨(R u29 Z1502 29),Z6894,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2661,Z4202⟩,⟨⟨(R Z536 u12 12),(R Z5327 u20 20),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1821,(R (R Z7450 u16 16) u80 80),Z1821,Z1821⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z4434 u102 102)⟩,⟨⟨Z969,(R Z5488 u106 106),Z969,Z969⟩,⟨Z2212,(R (R Z7798 u40 40) u104 104),Z2212,Z2212⟩,Z3495,Z4694⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5089,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1323,Z5712,Z1323,Z1323⟩,(R u113 Z2507 113),Z3990⟩,⟨⟨Z329,Z5217,Z329,Z329⟩,⟨(R u29 Z1554 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u62 Z2749 62),Z4230⟩,⟨⟨(R u76 Z607 76),(R (R Z5364 u20 20) u102 102),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1860,(R (R Z7480 u16 16) u80 80),Z1860,Z1860⟩,(R u60 Z3062 60),(R Z4491 u91 91)⟩,⟨⟨(R Z1038 u88 88),(R Z5533 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2243,Z7849,Z2243,Z2243⟩,Z3614,Z4773⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5116,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1357,Z5775,Z1357,Z1357⟩,(R u49 Z2528 49),Z4122⟩,⟨⟨(R u24 Z359 24),Z5243,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7300 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2820,(R Z4292 u20 20)⟩,⟨⟨Z724,(R Z5408 u20 20),Z724,Z724⟩,⟨(R Z1950 u40 40),(R (R Z7708 u40 40) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4534⟩,⟨⟨(R u24 Z1111 24),(R Z5588 u91 91),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u45 Z2299 45),Z3718,Z4802⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5142,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u76 Z1453 76),Z6830,(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u49 Z2588 49),(R Z4155 u102 102)⟩,⟨⟨Z459,(R (R Z5278 u102 102) u106 106),Z459,Z459⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z7419 u16 16) u80 80),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u113 Z2921 113),Z4370⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5443 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z2128 109),(R (R Z7745 u40 40) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3351,(R (R Z4596 u102 102) u106 106)⟩,⟨⟨(R u24 Z1154 24),(R Z5619 u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u45 Z2334 45),Z3767,(R (R Z4842 u91 91) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20900 ok20900)
