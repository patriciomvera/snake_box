import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s39000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 7969885242734605287460) (lf 57349)) (node (lf 15637880999) (lf 138548129792016) (lf 15637880999) (lf 15637880999)) (node (lf 8412670170696942895236) (lf 9298113881832055013440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 1044953871208480856) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3342697) (lf 7969876246530466807864) (lf 9597722763)) (node (lf 1071952929991475342) (lf 9297969744653746339864) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990904631520952460) (lf 882790748511567884) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127393965) (lf 882787994900283400) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675923) (lf 12080144436) (lf 1153055660864077932) (lf 1543675923)) (node (lf 34638307581975) (lf 116561118134336) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470204565) (lf 137998776008726) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576181) (lf 140753326931976) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48932092846089) (lf 954862087988478004) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575925) (lf 9298167914032467279916) (lf 4362575925) (lf 4362575925)) (node (lf 761941) (lf 108862053597232) (lf 761941) (lf 761941)) (node (lf 141304157569216) (lf 8707754996888236507156) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1335435) (lf 3408193) (lf 972868784883105830) (lf 1335435)) (node (lf 15772000427) (lf 9297969740255699828752) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 8855446078252865290324) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1108013062084804712) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 3408249) (lf 9002902928456405270596) (lf 112711552868493)) (node (lf 1466419) (lf 9298113859841822457880) (lf 1466419) (lf 1466419)) (node (lf 6510207049) (lf 698139315632504846) (lf 6510207049) (lf 6510207049)) (node (lf 110620845065368920025317422) (lf 882796790993436680) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83418980840614172431630340) (lf 639043) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 131955086458956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215052822) (lf 1130494776941264932) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 8707754992490189996044) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279072875734794252) (lf 1080971125838446656) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1564735) (lf 1008901980485697582) (lf 1564735) (lf 1564735)) (node (lf 1835231) (lf 882806692436803640) (lf 1835231) (lf 1835231)) (node (lf 3211529) (lf 9076536757075279380502) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 1098979471933243440) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 8855446040869469945872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57730333745161) (lf 137999849668616) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145161) (lf 140754334629998) (lf 16175145161) (lf 16175145161))) (node (node (lf 79174434898054) (lf 3441023) (lf 8560262136579375169606) (lf 79174434898054)) (node (lf 29140480991253) (lf 100067235512366) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396644405983100600336) (lf 1071941932995690510) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 62129722695729) (lf 972878680487821320) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832446984211) (lf 16912449603) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526455) (lf 138554572243056) (lf 12953526455) (lf 12953526455)) (node (lf 123709622395033) (lf 1098968479434702884) (lf 123709622395033) (lf 123709622395033)) (node (lf 1693418338862825560) (lf 9076861011850404134926) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 55528894341157) (lf 138549404860494) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197728441) (lf 8855355988668131672116) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 140749837656120) (lf 1892581) (lf 1892581)) (node (lf 3162391) (lf 9076680872263355498518) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 140751984590896) (lf 4765048839)) (node (lf 61026184060967) (lf 6420241640352802766872) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 138004682096648) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 747678904554258440) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175837705) (lf 10201096216) (lf 9076843038133824847960) (lf 26939175837705)) (node (lf 101716973625493) (lf 12080300084) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 1130512368053829652) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 1071965570347876360) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945346069) (lf 1135001675037114412) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 8855256905078282829868) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1044926383417786406) (lf 1827019) (lf 1827019)) (node (lf 141304224653533) (lf 1044916484390125588) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 30239724199943) (lf 684626313432203280) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 100061330128950) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 140750642962500) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 1153056754604359702) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 8707908128071660404772) (lf 548871)) (node (lf 15570616484) (lf 774698305979777040) (lf 15570616484) (lf 15570616484)) (node (lf 56630687948871) (lf 8855355999663247949896) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449944167) (lf 1071975468972752984) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3309933) (lf 7969885253729721565240) (lf 1155085)) (node (lf 26941189365777) (lf 8264961083723387158552) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062970472097415308) (lf 972862741059141644) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368015970476) (lf 1062931982679457800) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 138551351017536) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 1130512368188047382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 140753863868424) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119309428007061) (lf 1008905283517022260) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074925) (lf 819750795464851502) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 127553751547952) (lf 15101305045) (lf 15101305045)) (node (lf 1157563658807279808) (lf 8707908119275567382548) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7305793449980110340134) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 8265006115321614434320) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745223) (lf 9298240000213807661152) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 1071986464089030764) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891648401546) (lf 3187075) (lf 8707836088069808390212) (lf 918828891648401546)) (node (lf 7717969971) (lf 98967589650476) (lf 7717969971) (lf 7717969971)) (node (lf 6510206993) (lf 747682759824424974) (lf 6510206993) (lf 6510206993)) (node (lf 1080995317913796782) (lf 101158828245000) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516071190661) (lf 14228676692) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 15033172046) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603545) (lf 882795697320525860) (lf 48934106603545) (lf 48934106603545)) (node (lf 135805928259766) (lf 1153051256375050252) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 532497) (lf 109956934729795) (lf 532497) (lf 532497)) (node (lf 4228309039) (lf 1080959575597432878) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490649) (lf 972878684984377400) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326217) (lf 891795194289455126) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3293521) (lf 972885277557686320) (lf 13221798021)) (node (lf 130304812884133) (lf 95667712540696) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906181) (lf 138001057775624) (lf 128107668906181) (lf 128107668906181)) (node (lf 13355938164705535279146) (lf 140754334679156) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 95667109314694) (lf 10939924496) (lf 1153040265150922822) (lf 95667109314694)) (node (lf 64324987297813) (lf 11677581358) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473472743178256) (lf 1130538755930636302) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 132507192107241) (lf 140749836845064) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615582834835) (lf 810742501865848876) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703129) (lf 7527055302971760164908) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159866572952) (lf 140748495478820) (lf 123159866572952) (lf 123159866572952)) (node (lf 1693418338057388088) (lf 6789077440436839301140) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10773348927598900822020) (lf 1135023665269669972) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441922748) (lf 954862082821095476) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876131) (lf 972885282054144068) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 9076689879462610255894) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 140753058463792) (lf 11208417415)) (node (lf 34637770711055) (lf 774702704026288152) (lf 34637770711055) (lf 34637770711055)) (node (lf 7315497029) (lf 138005219033096) (lf 7315497029) (lf 7315497029)) (node (lf 132507057873101) (lf 891794094777597960) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3288473613) (lf 810737553325326360) (lf 9076870059731589120088) (lf 3288473613)) (node (lf 6936804533563976614036) (lf 105565330604086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 1062934734143586324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16309182643) (lf 1044953867785797640) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759301641) (lf 819750794189783086) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 900814488709169196) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1071947981182058534) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 1107966880112836628) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10847144912192639614982) (lf 94567664025616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 1080963973643943990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 1044943975603830854) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 882795691481890852) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 8781713118765142343716) (lf 1204357)) (node (lf 1400875) (lf 6715398548333900709904) (lf 1400875) (lf 1400875)) (node (lf 126457260597442) (lf 8855446073854818779212) (lf 126457260597442) (lf 126457260597442)) (node (lf 7449927751) (lf 1130538760896692312) (lf 7449927751) (lf 7449927751))) (node (node (lf 3020005381) (lf 3285391) (lf 9076861034940148318264) (lf 3020005381)) (node (lf 62125695688721) (lf 9298023787849274884120) (lf 62125695688721) (lf 62125695688721)) (node (lf 5302181903) (lf 1130533258238197772) (lf 5302181903) (lf 5302181903)) (node (lf 7584211051) (lf 140747554865160) (lf 7584211051) (lf 7584211051))) (node (node (lf 1220629) (lf 13422362659) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 13422477384) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 1130533258909286422) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 7305649320498383061004) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118759605084310) (lf 900819991971561526) (lf 118759605084310) (lf 118759605084310)) (node (lf 8389107757) (lf 864786791201767470) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 130852286480432) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 9076861015148939018260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 8707908129171172032550) (lf 2483101701)) (node (lf 59926672416805) (lf 8265060158517142978576) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028805) (lf 137998238859272) (lf 7047028805) (lf 7047028805)) (node (lf 7584161893) (lf 1108015261108060268) (lf 7584161893) (lf 7584161893))) (node (node (lf 43433863553039) (lf 3416479) (lf 8707908145663846449220) (lf 43433863553039)) (node (lf 12282388627) (lf 112161729380396) (lf 12282388627) (lf 12282388627)) (node (lf 5167980561) (lf 1130504671069667342) (lf 5167980561) (lf 5167980561)) (node (lf 131407344877742) (lf 127550328537096) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 810731505810817156) (lf 15033172003) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655833) (lf 123159530176596) (lf 3825655833) (lf 3825655833)) (node (lf 6510288981) (lf 972867689868099620) (lf 6510288981) (lf 6510288981)) (node (lf 7986913337) (lf 738668407435853838) (lf 7986913337) (lf 7986913337))) (node (node (lf 303139) (lf 954875284275494988) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 8264961099116549947444) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 1062950677531951160) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490059) (lf 1071939182068629526) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 1044943972181000240) (lf 1543577607)) (node (lf 1062952877763674276) (lf 109961363914776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296258756) (lf 138001997414408) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943819) (lf 1062926485121237000) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973581) (lf 878300893047848976) (lf 1153049061244076102) (lf 1140973581)) (node (lf 93091568025198314593222676) (lf 131953073193006) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 738675560972320788) (lf 16309199059) (lf 16309199059)) (node (lf 1153054011731837160) (lf 1062957271447273480) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100065759912082) (lf 918828892922937388) (lf 100065759912082) (lf 100065759912082)) (node (lf 516157) (lf 7527082324569524437036) (lf 516157) (lf 516157)) (node (lf 778323) (lf 828753601303609382) (lf 778323) (lf 778323)) (node (lf 2056427) (lf 9002686729286012026900) (lf 2056427) (lf 2056427))) (node (node (lf 15369347237) (lf 1135030262339436640) (lf 15369347237) (lf 15369347237)) (node (lf 581699) (lf 8855446060660679245876) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1062957274601717828) (lf 1892515) (lf 1892515)) (node (lf 3244321) (lf 8707908120375079010326) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9739988966106397196292) (lf 3195235) (lf 140753326932016) (lf 9739988966106397196292)) (node (lf 96218744414351) (lf 783709903281045528) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 698139315498287116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091621) (lf 1071938082556772360) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 401425) (lf 1134996726496591896) (lf 9076861061328427384936) (lf 401425)) (node (lf 9002857884217955877012) (lf 116560447045686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 1130538756333289492) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852679221) (lf 140751984590856) (lf 7852679221) (lf 7852679221))) (node (node (lf 3825410069) (lf 918829992434565166) (lf 3825410069) (lf 3825410069)) (node (lf 1466539) (lf 7822338316140471222316) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 1107976778201088038) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 210014640521278) (lf 9002839851673342902292) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12282290311) (lf 105562780467216) (lf 12282290311) (lf 12282290311)) (node (lf 125908377215173) (lf 8265060184905422045248) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1071965573368102982) (lf 6778560549) (lf 6778560549)) (node (lf 3522861) (lf 1062939679261065252) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 9076870031144286797860) (lf 1204359)) (node (lf 3154468875) (lf 8855220860888101011472) (lf 3154468875) (lf 3154468875)) (node (lf 1646665) (lf 131948912230478) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1071984265065775208) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787531) (lf 3482023) (lf 7969885260326791331908) (lf 112709673787531)) (node (lf 11215908654132681342992) (lf 83568655712280) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5302231113) (lf 1130537656284774412) (lf 5302231113) (lf 5302231113)) (node (lf 62129856700463) (lf 972867685371379720) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704458261) (lf 13691543628) (lf 5704458261) (lf 5704458261)) (node (lf 135801968320663) (lf 13690847308) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 1130537656955863062) (lf 65426780905495) (lf 65426780905495)) (node (lf 974951) (lf 1062926485121531916) (lf 974951) (lf 974951))) (node (node (lf 172045) (lf 107214598225974) (lf 172045) (lf 172045)) (node (lf 16980123837) (lf 900815588220796974) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 135250333057072) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 9076897043945958047764) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 1153056755678101542) (lf 2483200005)) (node (lf 90673421238059478307651620) (lf 1080943082922950672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 137998775795720) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 1130537662861443182) (lf 16175145191) (lf 16175145191))) (node (node (lf 81605370723237347941498886) (lf 3539325) (lf 9076861041537218084932) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 7584096329) (lf 972862741193359374) (lf 7584096329) (lf 7584096329)) (node (lf 7584211049) (lf 135247849455624) (lf 7584211049) (lf 7584211049))) (node (node (lf 954862087049461892) (lf 16107462768) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511056563710617616408) (lf 16107044950) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 103971162662587912732344344) (lf 1062939682415673380) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852597337) (lf 140747018207246) (lf 7852597337) (lf 7852597337))) (node (node (lf 1368227) (lf 1135019269370642508) (lf 1368227) (lf 1368227)) (node (lf 4362575921) (lf 9298023803242437673012) (lf 4362575921) (lf 4362575921)) (node (lf 843877) (lf 1098979474550980664) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 7969822184643240591382) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 140750776483888) (lf 2617368583)) (node (lf 1433647) (lf 10201251864) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 138004279394312) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 1107963581577674760) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3288473615) (lf 107212048089104) (lf 9076870049835984470086) (lf 3288473615)) (node (lf 134702322573477) (lf 109963242962996) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 828747553519894548) (lf 1744981) (lf 1744981)) (node (lf 140753663525096) (lf 140750642249736) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1253401) (lf 954857689941966892) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 9297969755648862617644) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 891803996086911014) (lf 1810635) (lf 1810635)) (node (lf 1711436585662906428) (lf 1153011674492731412) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 99517413499013) (lf 6346364587667236257808) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 864791189785149494) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1098986071620747332) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 9076861016248450646038) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205143287027277830) (lf 3178857) (lf 1108019656671526960) (lf 9740205143287027277830)) (node (lf 131403384938639) (lf 7084360455804573614104) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 747682759690207244) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 738672804676943880) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731948684) (lf 11678277678) (lf 9076897090125446414440) (lf 9731948684)) (node (lf 31339772698647) (lf 138550679928886) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237781) (lf 1130493676490096662) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852564533) (lf 140753058463752) (lf 7852564533) (lf 7852564533))) (node (node (lf 48932092846101) (lf 1080971124630487086) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056363) (lf 1080958476085739564) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 101165472088112) (lf 8389402717) (lf 8389402717)) (node (lf 141304224686273) (lf 9002893894868871446548) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 127005875364007) (lf 116557896908816) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 1080969471202017344) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 1107994370387132486) (lf 15638241445) (lf 15638241445)) (node (lf 3211569) (lf 140748494602276) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 8707755005684329529380) (lf 90117)) (node (lf 15637880997) (lf 6715389541134645952528) (lf 15637880997) (lf 15637880997)) (node (lf 8412670172895966150788) (lf 1080969471202082880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 1130531064315183192) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3391851) (lf 8781532985775163473976) (lf 13624254603)) (node (lf 1071961176664260750) (lf 7084369463003828371480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062962225558880396) (lf 1130511268005314572) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007368016167116) (lf 891795194289242120) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 13087703092) (lf 1153056760375722092) (lf 10134659219)) (node (lf 65424633159703) (lf 12885606464) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406084) (lf 882790749182656534) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706483601589) (lf 1099009158747635720) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101715094462613) (lf 954870335466537012) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 8264952088618760306734) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 138001997414448) (lf 8389369933) (lf 8389369933)) (node (lf 141304157438144) (lf 9002902902068126203924) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1597579) (lf 3506497) (lf 1071947978161651750) (lf 1597579)) (node (lf 11745452171) (lf 7379517363785671557136) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 9298167936022699835476) (lf 5973286983) (lf 5973286983)) (node (lf 16577847527) (lf 1130538761970434152) (lf 16577847527) (lf 16577847527))) (node (node (lf 774698310208405636) (lf 3424633) (lf 9076689904751377694788) (lf 774698310208405636)) (node (lf 3691421747) (lf 1134990677303279640) (lf 3691421747) (lf 3691421747)) (node (lf 7583948873) (lf 698140415144149006) (lf 7583948873) (lf 7583948873)) (node (lf 132507192090799) (lf 891803990382395400) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190675) (lf 1597518) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 138552156323916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 90170355744804) (lf 1777753) (lf 1777753)) (node (lf 16577872102) (lf 9002902897670079692812) (lf 16577872102) (lf 16577872102))) (node (node (lf 204817) (lf 918844280247222307) (lf 204817) (lf 204817)) (node (lf 4362592311) (lf 1080959575597367342) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130511270958104632) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1153011674626949142) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 1107986671322202160) (lf 13221601413)) (node (lf 95119232770189) (lf 9298167898639304491024) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125765) (lf 10402267144) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080992019110461640) (lf 1108019659154571380) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783705509597364358) (lf 3473791) (lf 8707836089169320017990) (lf 783705509597364358)) (node (lf 64324987412517) (lf 105564793733166) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716463577138528272) (lf 1130534357884059662) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7584194609) (lf 1062950674377408520) (lf 7584194609) (lf 7584194609))) (node (node (lf 47832446984199) (lf 16913031292) (lf 47832446984199) (lf 47832446984199)) (node (lf 106115288719513) (lf 6641611587432091074604) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159866671304) (lf 1130537657895387172) (lf 123159866671304) (lf 123159866671304)) (node (lf 1693418338862825528) (lf 9076870019049658892302) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10773132750418740527108) (lf 138551552344142) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115624304824) (lf 9298077846437966217268) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 140754334187576) (lf 1925349) (lf 1925349)) (node (lf 3277079) (lf 1153029266813255702) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 1062977062656868400) (lf 10134610055)) (node (lf 61026184060943) (lf 7084324427007554584600) (lf 61026184060943) (lf 61026184060943)) (node (lf 1053954476615417994) (lf 134150821412872) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016824881924623630630956) (lf 81367081844744) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140957193) (lf 13087473688) (lf 8781713147352444665944) (lf 1140957193)) (node (lf 134702591025317) (lf 123157382692916) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 972862741596012564) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 1098987168514752520) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910025) (lf 1135014320024813612) (lf 1677910025) (lf 1677910025)) (node (lf 1548459) (lf 8265006130714777223212) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 1130531060959739942) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 1062930883168043028) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 56628540203047) (lf 7822104113566684741648) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 1008906378532208694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 140754334285892) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 747687701318516772) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 8781695104366632828964) (lf 77978150488493595035746308)) (node (lf 127555698213028) (lf 8264916043329066860560) (lf 127555698213028) (lf 127555698213028)) (node (lf 98530627489893313900199942) (lf 1080973869248528456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986815079) (lf 1130534362850115672) (lf 7986815079) (lf 7986815079))) (node (node (lf 3020005387) (lf 3342701) (lf 9076689898154307928120) (lf 3020005387)) (node (lf 62125695688749) (lf 7822284261949826400280) (lf 62125695688749) (lf 62125695688749)) (node (lf 5302214727) (lf 1044920335097200652) (lf 5302214727) (lf 5302214727)) (node (lf 9298226494919463764140) (lf 1071939182068416520) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 12886237248) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 112163608428616) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 1044920335768289302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 639588116121894924) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101165338640532) (lf 1080962877555081268) (lf 101165338640532) (lf 101165338640532)) (node (lf 499765) (lf 8264961095818015064110) (lf 499765) (lf 499765)) (node (lf 15101305037) (lf 138004279394352) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 9076843000750429503508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8781532975879558823974) (lf 1089541)) (node (lf 59926672416811) (lf 7527172381168909221904) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933166964745) (lf 85221546491912) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 3219847) (lf 8781623064364780814404) (lf 918828891447050372)) (node (lf 12282405043) (lf 100067101294636) (lf 12282405043) (lf 12282405043)) (node (lf 7583948817) (lf 85221681004558) (lf 7583948817) (lf 7583948817)) (node (lf 1080995317913796782) (lf 107756703318024) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108257235077) (lf 1335382) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813337) (lf 16107044942) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288983) (lf 1130511269615927332) (lf 6510288983) (lf 6510288983)) (node (lf 16577773750) (lf 1153056753933271052) (lf 16577773750) (lf 16577773750))) (node (node (lf 794641) (lf 109964249710664) (lf 794641) (lf 794641)) (node (lf 516151) (lf 8855446057362144362542) (lf 516151) (lf 516151)) (node (lf 141302345474265) (lf 1130522266074546232) (lf 141302345474265) (lf 141302345474265)) (node (lf 3358987) (lf 972859988790083606) (lf 3358987) (lf 3358987)))) (node (node (node (lf 882795696851353733) (lf 3342673) (lf 1071964470836232240) (lf 882795696851353733)) (node (lf 130303739076749) (lf 98966247473176) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258756) (lf 107762541953032) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 140753998405750) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 9664225296) (lf 8707908146763358076998) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 116559910174766) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 140747891392526) (lf 1728595) (lf 1728595)) (node (lf 141303419363565) (lf 891820483057057800) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615582834823) (lf 810742495423397932) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 8264925065921484406828) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627771322520) (lf 140754334023716) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1693417238545760312) (lf 7969669061156398088212) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 88255274414894044026257412) (lf 1135023667417153620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922744) (lf 8265096207105371308084) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925351) (lf 1130522266879852612) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 1153030366324899862) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 1071986461069115440) (lf 13355901063)) (node (lf 61026049777679) (lf 8264916047727113371672) (lf 61026049777679) (lf 61026049777679)) (node (lf 5167947789) (lf 17181138952) (lf 5167947789) (lf 5167947789)) (node (lf 132507057873069) (lf 972858889278226440) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3288473609) (lf 819744752580083736) (lf 1153052360986968152) (lf 3288473609)) (node (lf 9002857885867424759972) (lf 109963377180726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 1130533258775068692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 1062968266563715080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48929945346057) (lf 878301994572759086) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564843) (lf 7822320301741961707564) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 1130534359494672422) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 140747420860436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282355879) (lf 95667175669776) (lf 12282355879) (lf 12282355879)) (node (lf 117111747322053) (lf 8855446061760190873654) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1130531063107223622) (lf 7315693605) (lf 7315693605)) (node (lf 3375405) (lf 891802890870849572) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 9076861023945032040484) (lf 1335429)) (node (lf 3154485291) (lf 7379481334988652527632) (lf 3154485291) (lf 3154485291)) (node (lf 109964519030918) (lf 9298167931624653324364) (lf 109964519030918) (lf 109964519030918)) (node (lf 7449927719) (lf 140754334449752) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167751181) (lf 3342703) (lf 1153051259327840312) (lf 5167751181)) (node (lf 35737416605713) (lf 900803494129762328) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731087) (lf 1071941932861472780) (lf 7449731087) (lf 7449731087)) (node (lf 7584211047) (lf 90163174998024) (lf 7584211047) (lf 7584211047))) (node (node (lf 3556941843) (lf 13423108168) (lf 3556941843) (lf 3556941843)) (node (lf 135802102669463) (lf 123158724870216) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1071941933532561430) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 7969732107153134878732) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118759605084308) (lf 900827140072210486) (lf 118759605084308) (lf 118759605084308)) (node (lf 1024061) (lf 8265006131814288850990) (lf 1024061) (lf 1024061)) (node (lf 16980353229) (lf 138004682096688) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 1153051256911921172) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 9076861025044543668262) (lf 4630585349)) (node (lf 59926672416781) (lf 8855355968876922372112) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899512329) (lf 85222083428360) (lf 4899512329) (lf 4899512329)) (node (lf 7584161865) (lf 1130538762238869612) (lf 7584161865) (lf 7584161865))) (node (node (lf 43433863536651) (lf 3441021) (lf 9076843027138708570180) (lf 43433863536651)) (node (lf 16308953267) (lf 11543363628) (lf 16308953267) (lf 16308953267)) (node (lf 7584096333) (lf 882790748645785614) (lf 7584096333) (lf 7584096333)) (node (lf 1974385) (lf 129749620228104) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 15033720928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543157) (lf 131955623329876) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 1130522264732368932) (lf 5973385289) (lf 5973385289)) (node (lf 7986815065) (lf 1071934784022118414) (lf 7986815065) (lf 7986815065))) (node (node (lf 319523) (lf 1080976071694614604) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 7822284277342989189172) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668572) (lf 1130533261190987832) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522827) (lf 1107967979624464406) (lf 3522827) (lf 3522827)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 1062958370958917680) (lf 2617319431)) (node (lf 1062944631225090188) (lf 112160387203096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 127557845983430) (lf 118757658394632) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040943787) (lf 747675606019325960) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973577) (lf 878301992559493136) (lf 9003074066341757288518) (lf 1140973577)) (node (lf 101716973740197) (lf 138550143057966) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 747682760227078164) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990184) (lf 1071964470836232200) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 819738705199775878) (lf 918841537910636588) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 499763) (lf 7822230229749414133804) (lf 499763) (lf 499763)) (node (lf 1558297154291384394) (lf 1130504672680280102) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 2072701) (lf 1153003977911222292) (lf 2072701) (lf 2072701))) (node (node (lf 12148056197) (lf 1135039058432458864) (lf 12148056197) (lf 12148056197)) (node (lf 614467) (lf 9298167918430513791028) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1130533261996294212) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 8781695096670051434518) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760533807327459983364) (lf 3228003) (lf 1099009158747635760) (lf 79791760533807327459983364)) (node (lf 131403384971431) (lf 783709903817916440) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 698140415009931276) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 1098959680723648520) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731948684) (lf 1135014318682636312) (lf 1153051262549065832) (lf 9731948684)) (node (lf 9002857885867424645268) (lf 12214517814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 140747891441684) (lf 119311307530389) (lf 119311307530389)) (node (lf 64329148440629) (lf 1062977062656868360) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 5972893717) (lf 918841538044854318) (lf 5972893717) (lf 5972893717)) (node (lf 1466523) (lf 8265060173910305767468) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 1130538757541249062) (lf 1810525) (lf 1810525)) (node (lf 210014103650366) (lf 9076626827968315326484) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 15503646887) (lf 109960827043856) (lf 15503646887) (lf 15503646887)) (node (lf 117111478853765) (lf 954868679756595264) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 1130534361642156102) (lf 15906709733) (lf 15906709733)) (node (lf 3359023) (lf 1071946878650023972) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1153052357497307172) (lf 1335431)) (node (lf 7181033515) (lf 7527082309176361648144) (lf 7181033515) (lf 7181033515)) (node (lf 4899528773) (lf 1080987063388209230) (lf 4899528773) (lf 4899528773)) (node (lf 16040927463) (lf 1130534363923857512) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3424627) (lf 8560181070686570725444) (lf 112711552835723)) (node (lf 11216124826914795126800) (lf 1008889885857792024) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510207053) (lf 1107970729880502284) (lf 6510207053) (lf 6510207053)) (node (lf 7449960495) (lf 1071946878649925640) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801155093) (lf 13690830915) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 116561923440716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 1107970730551590934) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974935) (lf 1107962482066325516) (lf 974935) (lf 974935))) (node (node (lf 761877) (lf 1008906383028650038) (lf 761877) (lf 761877)) (node (lf 12685058221) (lf 8855337970971087274030) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 138005219033136) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 1153055654958497812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 972878680487821360) (lf 4630683653)) (node (lf 90673421184014633310388236) (lf 1134986279256702992) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047159881) (lf 90170355646472) (lf 7047159881) (lf 7047159881)) (node (lf 15638257865) (lf 1108016360619688046) (lf 15638257865) (lf 15638257865))) (node (node (lf 96216999387275) (lf 3359103) (lf 1153051260133146692) (lf 96216999387275)) (node (lf 31339638579237) (lf 131952938975276) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510157841) (lf 1044920335231418382) (lf 6510157841) (lf 6510157841)) (node (lf 62129856913457) (lf 17180262408) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087250813060) (lf 16107044931) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115288719541) (lf 16912449622) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493385) (lf 1130533259848810532) (lf 123709622493385) (lf 123709622493385)) (node (lf 7852597305) (lf 7969885230639977381902) (lf 7852597305) (lf 7852597305))) (node (node (lf 1400995) (lf 10939449422) (lf 1400995) (lf 1400995)) (node (lf 4362543153) (lf 7527172400960118521908) (lf 4362543153) (lf 4362543153)) (node (lf 876645) (lf 1130537659237564472) (lf 876645) (lf 876645)) (node (lf 3244303) (lf 8781478923887937257494) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 1062968266563715120) (lf 4764852231)) (node (lf 26941189349415) (lf 123155503644696) (lf 26941189349415) (lf 26941189349415)) (node (lf 7181279307) (lf 129752774836232) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930605) (lf 140747017928712) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 139279) (lf 1080943082922598416) (lf 1153056757825585222) (lf 139279)) (node (lf 134702322573461) (lf 112162266251316) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 882790749048438804) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 972886377069330440) (lf 1990771) (lf 1990771))) (node (node (lf 1677910037) (lf 1008900885470511148) (lf 1677910037) (lf 1677910037)) (node (lf 417835) (lf 7084369473998944649260) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1130512369261789222) (lf 2056413) (lf 2056413)) (node (lf 1711436585126035516) (lf 828743699055116308) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 125905692565637) (lf 6641512492847125954576) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 8265006136212335362102) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1130537660042870852) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 1153051257046138902) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143287027277828) (lf 3211625) (lf 140753863868464) (lf 9740205143287027277828)) (node (lf 131404458745999) (lf 810731501045317656) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793800333) (lf 85221546786828) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 747680004065902600) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1187982) (lf 11677491246) (lf 9076870070726705397868) (lf 1187982)) (node (lf 65424767508519) (lf 109964048269376) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 747682760361295894) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852433461) (lf 1071986461069115400) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410057) (lf 819754099167117364) (lf 3825410057) (lf 3825410057)) (node (lf 2056347) (lf 8265096202707324796972) (lf 2056347) (lf 2056347)) (node (lf 794717) (lf 138001057775664) (lf 794717) (lf 794717)) (node (lf 141304224555201) (lf 9076680871163843870740) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8486322024707295297670) (lf 9664380944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 954868679890862144) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 9076626836764408348708) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 8781541981979301953572) (lf 90119)) (node (lf 12349391012) (lf 7379472327789397770256) (lf 12349391012) (lf 12349391012)) (node (lf 1630279) (lf 8855446067257749012544) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1062968269717995608) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3195245) (lf 9002893914660080746552) (lf 13624270987)) (node (lf 1071961176664227982) (lf 819738700300075032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472097464460) (lf 891797947766325260) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167084) (lf 972859988789870600) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 12215148598) (lf 9076897093423981297774) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 123158187999296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 1130511268676403222) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461525) (lf 1108016358136594440) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119307280507029) (lf 98966985949236) (lf 119307280507029) (lf 119307280507029)) (node (lf 532541) (lf 7379517380278345973806) (lf 532541) (lf 532541)) (node (lf 761933) (lf 118757658394672) (lf 761933) (lf 761933)) (node (lf 1157563658807279808) (lf 9076689878363098628116) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1335443) (lf 3522881) (lf 1107976775717486630) (lf 1335443)) (node (lf 15772016811) (lf 7527091316375616405520) (lf 15772016811) (lf 15772016811)) (node (lf 7047028807) (lf 9298239993616737894484) (lf 7047028807) (lf 7047028807)) (node (lf 16040911047) (lf 140753058881640) (lf 16040911047) (lf 16040911047))) (node (node (lf 918813498284261508) (lf 3449251) (lf 1153030369411907652) (lf 918813498284261508)) (node (lf 3557187603) (lf 9298167903037351002136) (lf 3557187603) (lf 3557187603)) (node (lf 5302198289) (lf 738675560569667598) (lf 5302198289) (lf 5302198289)) (node (lf 132507192058031) (lf 972868784883023880) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235091) (lf 14228414548) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 14227767374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 137999715532836) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805928259766) (lf 8707836057283482812428) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 532505) (lf 918844288233209928) (lf 532505) (lf 532505)) (node (lf 4362592303) (lf 8265096203806836424750) (lf 4362592303) (lf 4362592303)) (node (lf 794717) (lf 891813891691561016) (lf 794717) (lf 794717)) (node (lf 3260681) (lf 7305658333195195957270) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3211601) (lf 140749836845104) (lf 11074183301)) (node (lf 130303739125901) (lf 9298239956233342550032) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 16844718088) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 1130538762775740532) (lf 1925227) (lf 1925227))) (node (node (lf 95667176464522) (lf 3506559) (lf 8781623065464292442182) (lf 95667176464522)) (node (lf 31339638464533) (lf 109962840309806) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473472877428752) (lf 1098963530759962638) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 7584161841) (lf 1071957873766367240) (lf 7584161841) (lf 7584161841))) (node (node (lf 10256632912558071889926) (lf 783720904101576748) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639129) (lf 6715398563727063498796) (lf 12416639129) (lf 12416639129)) (node (lf 123159866671256) (lf 1107975678689460260) (lf 123159866671256) (lf 123159866671256)) (node (lf 1693418338862694456) (lf 1153056754067488782) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10773348927599370608674) (lf 116561319477332) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1153027620231151800) (lf 1008905279020580916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 891820488761327684) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 7969885235038023893014) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 1071984262045827120) (lf 11208351879)) (node (lf 25841409253391) (lf 7379472332187444281368) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 138005084798984) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 828743699054886920) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288473613) (lf 774708756306296856) (lf 9076861052532334362712) (lf 3288473613)) (node (lf 134702591025301) (lf 131953475846196) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1044920335634071572) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 1107994367903711240) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410071) (lf 810743601377476654) (lf 3825410071) (lf 3825410071)) (node (lf 1548443) (lf 8855301941074556616748) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 1062940781927301158) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 1071938082557001748) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10846928735012479320070) (lf 8855121781696298680336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 8265096208204882935862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 972886381565771846) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 9076545771971115532324) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 9076843009546522525732) (lf 1106053)) (node (lf 15570763942) (lf 8855211853688846254096) (lf 15570763942) (lf 15570763942)) (node (lf 98531217785703672605851654) (lf 1080976068271784012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 1130537661385048152) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020038157) (lf 3162479) (lf 1153030368606601272) (lf 3020038157)) (node (lf 35737416622097) (lf 864774697110732824) (lf 35737416622097) (lf 35737416622097)) (node (lf 6375989319) (lf 1130531059214909452) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007367613317292) (lf 1098960780235292680) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161436819) (lf 12885450816) (lf 14161436819) (lf 14161436819)) (node (lf 105015777091735) (lf 13422411848) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834291348) (lf 1130531059885998102) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980596) (lf 9076473701182937939980) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118757524684948) (lf 1135006073083625524) (lf 118757524684948) (lf 118757524684948)) (node (lf 8389107765) (lf 8855256906177794457646) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 129752774836272) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 8781713109969049321492) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3227973) (lf 7969885243834116915238) (lf 872488965)) (node (lf 33538393350181) (lf 8855337954478412857360) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259986953) (lf 137998104625160) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1099008061853302892) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401540) (lf 3375485) (lf 9076770969544670511172) (lf 918828891648401540)) (node (lf 12148170899) (lf 105564659515436) (lf 12148170899) (lf 12148170899)) (node (lf 6510190665) (lf 137998239137806) (lf 6510190665) (lf 6510190665)) (node (lf 131957436268718) (lf 108856349163528) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 117110136316053) (lf 704579) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655861) (lf 16912449614) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 891802896575283236) (lf 5973401673) (lf 5973401673)) (node (lf 135805928259766) (lf 9076473702282449567758) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 794689) (lf 112161125417036) (lf 794689) (lf 794689)) (node (lf 516143) (lf 9298167915131978907694) (lf 516143) (lf 516143)) (node (lf 1153045214564942040) (lf 1044936279022436408) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440907) (lf 1044917583901753366) (lf 3440907) (lf 3440907)))) (node (node (node (lf 1105927) (lf 3375445) (lf 140750642249776) (lf 1105927)) (node (lf 130304812884109) (lf 100065759117336) (lf 130304812884109) (lf 130304812884109)) (node (lf 118760746303684) (lf 138001863180296) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726091) (lf 140754334695542) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 13087408144) (lf 9003056051943247773766) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 11677646894) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 698140415546802196) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 972885277557686280) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 819738705199775878) (lf 819749701120606252) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953526425) (lf 8855220876281263800364) (lf 12953526425) (lf 12953526425)) (node (lf 778333) (lf 91269867372582) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 8707538824106122330132) (lf 2072827) (lf 2072827))) (node (node (lf 12148121765) (lf 138549404860502) (lf 12148121765) (lf 12148121765)) (node (lf 140750441906360) (lf 9298113875234985246772) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990887) (lf 1044942876092203076) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 8781623039076013375510) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 1099008059235991600) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 8855211858086892765208) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7315496973) (lf 17181925384) (lf 7315496973) (lf 7315496973)) (node (lf 139104127639757) (lf 1044916484389896200) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 139273) (lf 954852741401444376) (lf 1153056759033544792) (lf 139273)) (node (lf 9002857885867424759956) (lf 112162400469046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 1071941933398343700) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 1071975465952673800) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846103) (lf 900815593925050414) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564827) (lf 8855337969871575646252) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1098969578946330662) (lf 2056395) (lf 2056395)) (node (lf 210014640652382) (lf 7969822183543728963604) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11745419399) (lf 98965710602256) (lf 11745419399) (lf 11745419399)) (node (lf 125907840344261) (lf 918839882334961728) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 1062958374113345606) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 972867685371478052) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1153051257985663012) (lf 1597573)) (node (lf 3020251147) (lf 7527055287578597376016) (lf 3020251147) (lf 3020251147)) (node (lf 1035937878814244998) (lf 1135023662652096590) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 1062977065811017832) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000834017446539126980612) (lf 3375473) (lf 9076870042139403075640) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 918817892639277080) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028197523471) (lf 1130534357749841932) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584211023) (lf 882795691481792520) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704425491) (lf 13422362691) (lf 5704425491) (lf 5704425491)) (node (lf 100617327796375) (lf 131954818023496) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 1130534358420930582) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 891789696731316236) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 954863187500105782) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 8855301942174068244526) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 134150821412912) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 9076870022348193775636) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 1153051258119880742) (lf 2483134469)) (node (lf 59926403915789) (lf 9298077826646756917264) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 137998641561608) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 140754334613612) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 1153049061109858372) (lf 9961448974183116652550)) (node (lf 16308920467) (lf 116559775957036) (lf 16308920467) (lf 16308920467)) (node (lf 6510190609) (lf 1130511268139532302) (lf 6510190609) (lf 6510190609)) (node (lf 7584211053) (lf 130849266073608) (lf 7584211053) (lf 7584211053))) (node (node (lf 954862087250813074) (lf 15033172035) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825639449) (lf 138552693194836) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 1044925283906158628) (lf 5973385241) (lf 5973385241)) (node (lf 7986815033) (lf 1098956382188994574) (lf 7986815033) (lf 7986815033))) (node (node (lf 417827) (lf 1080976073842098252) (lf 417827) (lf 417827)) (node (lf 105565935550638) (lf 864790090273521716) (lf 105565935550638) (lf 105565935550638)) (node (lf 140752589668568) (lf 1071957876786708536) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195149) (lf 140747555078166) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 1071965570347876400) (lf 4764803079)) (node (lf 1062952877763674252) (lf 10201186328) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 127557845983428) (lf 138003205521416) (lf 127557845983428) (lf 127557845983428)) (node (lf 9224444023324234301610) (lf 78068546912264) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854089) (lf 918841536031588368) (lf 9076861042636729712710) (lf 26939175854089)) (node (lf 101716973740181) (lf 100067638165556) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 1130494775867523092) (lf 16309182611) (lf 16309182611)) (node (lf 140753663541484) (lf 1098986069003108360) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 100065759912070) (lf 94568939372588) (lf 100065759912070) (lf 100065759912070)) (node (lf 499755) (lf 8264952087519248678956) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 882796796832153638) (lf 1827037) (lf 1827037)) (node (lf 1711436585663037532) (lf 738671705970737172) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 15369412773) (lf 1135039060579942512) (lf 15369412773) (lf 15369412773)) (node (lf 680003) (lf 9298239976024551850036) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1071964473856475204) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 9076843001849941131286) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205138888510980100) (lf 3309923) (lf 1108016358136594480) (lf 9740205138888510980100)) (node (lf 131403384971407) (lf 8264925054926368129048) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 738675560435449868) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 1107966880112607240) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731948684) (lf 11544059948) (lf 9076870068527682142312) (lf 9731948684)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 140754333892628) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566549) (lf 1099005860212703240) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759285257) (lf 107214061289518) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 9298077842039919706156) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 140748629696550) (lf 6510321749) (lf 6510321749)) (node (lf 1720439936224313406) (lf 7305793440084505690132) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 15503515783) (lf 112159850332176) (lf 15503515783) (lf 15503515783)) (node (lf 125907571875973) (lf 105558888267840) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 1098987171132375110) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 1098968476816900132) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1153055656032239652) (lf 1597575)) (node (lf 11745468587) (lf 810727102998806544) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 1135030259721961550) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 1099005862830047336) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743109) (lf 3252619) (lf 8707755023276515573828) (lf 95117487743109)) (node (lf 11216124835161333678096) (lf 1080947480969461784) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7583948877) (lf 1130538755796418572) (lf 7583948877) (lf 7583948877)) (node (lf 7449927727) (lf 140748494503944) (lf 7449927727) (lf 7449927727))) (node (node (lf 3556941829) (lf 13691805772) (lf 3556941829) (lf 3556941829)) (node (lf 9076653869361651925158) (lf 13690912844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1130538756467507222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974903) (lf 140746883989516) (lf 974903) (lf 974903))) (node (node (lf 499725) (lf 1080963977066709046) (lf 499725) (lf 499725)) (node (lf 16980091061) (lf 8855355985369596788782) (lf 16980091061) (lf 16980091061)) (node (lf 778327) (lf 17181138992) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 1153056754470141972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 1062950674377408560) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 9298113855443775946768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286921) (lf 137999715434504) (lf 5973286921) (lf 5973286921)) (node (lf 16175145189) (lf 1130538762373087342) (lf 16175145189) (lf 16175145189))) (node (node (lf 96216999387271) (lf 3383707) (lf 9003083072441500418116) (lf 96216999387271)) (node (lf 31339638579221) (lf 138550008840236) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583899665) (lf 1130531059349127182) (lf 7583899665) (lf 7583899665)) (node (lf 7584210993) (lf 882806686598234120) (lf 7584210993) (lf 7584210993))) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 131956428636256) (lf 12416639157) (lf 12416639157)) (node (lf 123709622493337) (lf 1071946881670430756) (lf 123709622493337) (lf 123709622493337)) (node (lf 7852466233) (lf 8781623034677966864398) (lf 7852466233) (lf 7852466233))) (node (node (lf 1466531) (lf 5772001347) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 8265042163909842763828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827427) (lf 1107986673805738040) (lf 827427) (lf 827427)) (node (lf 3195157) (lf 1153022669743390742) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617434119) (lf 3178841) (lf 1071975465952673840) (lf 2617434119)) (node (lf 34637904994343) (lf 131951596797976) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302214667) (lf 138004547862536) (lf 5302214667) (lf 5302214667)) (node (lf 62129722466349) (lf 675621309442588680) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3288473615) (lf 1135014318145765392) (lf 8707908156658962727000) (lf 3288473615)) (node (lf 103916265447589) (lf 12080234548) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610181) (lf 1130511268542185492) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 1044943972181000200) (lf 7986913395) (lf 7986913395))) (node (node (lf 13745439023113) (lf 1080958479508570156) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371881738282) (lf 7527091331768779194412) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1810587) (lf 972868789379727398) (lf 1810587) (lf 1810587)) (node (lf 14020088509751603462204) (lf 882786895388868628) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 8412526040113556504708) (lf 7084234350616960499728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 900819986804178998) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1107993270875504708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 9076870023447705403414) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006739467) (lf 3228009) (lf 140753998102576) (lf 1006739467)) (node (lf 855780147877691534) (lf 7822230218754297856024) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 828747552983023628) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 82466593488904) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187980) (lf 13087653934) (lf 1153052362329145452) (lf 1187980)) (node (lf 30239992635415) (lf 112163071557696) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 1130494776001740822) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329169461) (lf 1099008059235991560) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5972893705) (lf 918833290969448500) (lf 5972893705) (lf 5972893705)) (node (lf 9224227824150015983770) (lf 1008900880974135340) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 107762541953072) (lf 6241820749) (lf 6241820749)) (node (lf 141303419248833) (lf 1153029266679037972) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12416508069) (lf 123154966773776) (lf 12416508069) (lf 12416508069)) (node (lf 7822338331541218279556) (lf 8265096213702441074752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 140750777180230) (lf 15906676933) (lf 15906676933)) (node (lf 3309873) (lf 7305793448880598712356) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 8707836070477622345764) (lf 155655)) (node (lf 127555698213028) (lf 7527046280379342618640) (lf 127555698213028) (lf 127555698213028)) (node (lf 47834058006599) (lf 7822338331533634011208) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1130533263338471512) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 1153029269094957112) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 819738700836945944) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 1130512367516958732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855504637150434525356) (lf 1044917583901540360) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 12214362166) (lf 1153056760509939822) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 131954281152576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 891797948437413910) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461493) (lf 140753461166088) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007063) (lf 107214464008244) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389140541) (lf 819750794927980590) (lf 8389140541) (lf 8389140541)) (node (lf 1024093) (lf 138003205521456) (lf 1024093) (lf 1024093)) (node (lf 141303352131776) (lf 1153030366190682132) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1597587) (lf 3547567) (lf 8781478932684030279718) (lf 1597587)) (node (lf 1417261) (lf 864770298527350800) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 1080987063388209238) (lf 4899528713) (lf 4899528713)) (node (lf 16040911015) (lf 140754334580840) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 8560262135479863541828) (lf 7527046280383705464964)) (node (lf 7717953587) (lf 95669054717996) (lf 7717953587) (lf 7717953587)) (node (lf 7584096335) (lf 1130493675953225742) (lf 7584096335) (lf 7584096335)) (node (lf 131957436268774) (lf 1071947978161569800) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 704590) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 828752501791981604) (lf 5973401685) (lf 5973401685)) (node (lf 16577872054) (lf 9076861010750892507148) (lf 16577872054) (lf 16577872054))) (node (node (lf 794649) (lf 109962102161480) (lf 794649) (lf 794649)) (node (lf 532543) (lf 1008901980485763118) (lf 532543) (lf 532543)) (node (lf 794713) (lf 1130512370469748792) (lf 794713) (lf 794713)) (node (lf 3293449) (lf 1153012774138593302) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 891820483057057840) (lf 13221666949)) (node (lf 103915460010125) (lf 94568200896536) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906183) (lf 101165472088072) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 140753864188020) (lf 7449976939) (lf 7449976939))) (node (node (lf 95667176464518) (lf 3539327) (lf 9076770970644182138950) (lf 95667176464518)) (node (lf 64325255864357) (lf 112161863598126) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473472877395984) (lf 1107970730014720014) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 13577312605488510992432) (lf 1098979471933243400) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517546404981246148614) (lf 878297596391964716) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526453) (lf 7379481350381815316524) (lf 12953526453) (lf 12953526453)) (node (lf 119311240331416) (lf 1130538757407031332) (lf 119311240331416) (lf 119311240331416)) (node (lf 13872483031964266987576) (lf 675621311187435540) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 10773348923200854310916) (lf 1008922875703066708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151800) (lf 1135006070466002996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 1130512371275055172) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 8560181045397803286550) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 1108013059601662000) (lf 13355835527)) (node (lf 61026049810471) (lf 7527046284777389129752) (lf 61026049810471) (lf 61026049810471)) (node (lf 5167996997) (lf 135250333057032) (lf 5167996997) (lf 5167996997)) (node (lf 139104396091627) (lf 882786895388639240) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 139277) (lf 783715955561054232) (lf 1153051261475323992) (lf 139277)) (node (lf 134702322458773) (lf 138550545711156) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1130531059751780372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 140750776483848) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972893719) (lf 819750800632234030) (lf 5972893719) (lf 5972893719)) (node (lf 2056381) (lf 7527172396562072010796) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1130533259983028262) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 1098959680723877908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10847144907794593103878) (lf 9297843639466133225488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 1008906378532274230) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1130522267014070342) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 828752495148138532) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1153049058962374692) (lf 1138821)) (node (lf 15570763940) (lf 9297933711458680799248) (lf 15570763940) (lf 15570763940)) (node (lf 98531217821732469624815622) (lf 1008918473160179788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1108004265991782488) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167521805) (lf 3244399) (lf 8781623057767711047736) (lf 5167521805)) (node (lf 62126769446959) (lf 8855301930079440338968) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731143) (lf 1062934733606715404) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 1107967979624251400) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 116561655005256) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587159) (lf 1062934734277804054) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135041812513849524) (lf 738667307924226060) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 972878684850667668) (lf 1135014320561684532) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499757) (lf 7527136368864564609070) (lf 499757) (lf 499757)) (node (lf 14832804045) (lf 138004547862576) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 9003074038853966594068) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 1153030367398641702) (lf 1409359877)) (node (lf 26941055082509) (lf 918813494055895056) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286981) (lf 85221680726024) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 1130537662727225452) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3391869) (lf 1153040265016705092) (lf 1171471)) (node (lf 16308936883) (lf 109962706092076) (lf 16308936883) (lf 16308936883)) (node (lf 7583932489) (lf 828747553117241358) (lf 7583932489) (lf 7583932489)) (node (lf 131957436235950) (lf 118753161773064) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117110136283269) (lf 1597526) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543159) (lf 14227783764) (lf 4362543159) (lf 4362543159)) (node (lf 5973401625) (lf 1130512369127571492) (lf 5973401625) (lf 5973401625)) (node (lf 7986913385) (lf 1153003977508569102) (lf 7986913385) (lf 7986913385))) (node (node (lf 1297089473536000016) (lf 112163272900684) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 12953575607) (lf 7084369478396991160372) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095064) (lf 1130531062167699512) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457291) (lf 1062931982679670806) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 972886377069330480) (lf 1006706695)) (node (lf 846771849111306380) (lf 105563317338136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 127556839325892) (lf 108862053597192) (lf 127556839325892) (lf 127556839325892)) (node (lf 15906726059) (lf 76969035268104) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854093) (lf 774708755769425936) (lf 9076843028238220197958) (lf 26939175854093)) (node (lf 93091568025198314593337364) (lf 123156980039726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151123) (lf 1130485979774369812) (lf 5839151123) (lf 5839151123)) (node (lf 141303419347177) (lf 1044942872669356040) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83573018345606) (lf 900814494413422636) (lf 83573018345606) (lf 83573018345606)) (node (lf 864792845495992472) (lf 7379508371979579588652) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761939) (lf 137999849750566) (lf 761939) (lf 761939)) (node (lf 2056435) (lf 8781325800401094754324) (lf 2056435) (lf 2056435))) (node (node (lf 11611185285) (lf 138551552344150) (lf 11611185285) (lf 11611185285)) (node (lf 565315) (lf 1008905279020646452) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1130531062973005892) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 9076770944255903072278) (lf 3522845) (lf 3522845)))) (node (node (node (lf 891803995751956615) (lf 3162467) (lf 1108015258624950320) (lf 891803995751956615)) (node (lf 91277957943850287122169870) (lf 7084333434206809341976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 698136016963354636) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 1062930883167813640) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288473609) (lf 954870333587488792) (lf 8781713156148537688168) (lf 3288473609)) (node (lf 9002839869819446395028) (lf 12214452278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 1130534358286712852) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852679253) (lf 1108004263508508680) (lf 7852679253) (lf 7852679253))) (node (node (lf 1677893641) (lf 900827139535339566) (lf 1677893641) (lf 1677893641)) (node (lf 2056383) (lf 918828887218683948) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 1130537658029604902) (lf 1663131) (lf 1663131)) (node (lf 210014640652350) (lf 8707691946493453205524) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 15503581351) (lf 100065222246416) (lf 15503581351) (lf 15503581351)) (node (lf 112713432342661) (lf 7822338327135587500096) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1130533262130511942) (lf 7852564517) (lf 7852564517)) (node (lf 3457325) (lf 1044925280483147812) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 9003083054849314373668) (lf 1138823)) (node (lf 7181017131) (lf 783705505234534416) (lf 7181017131) (lf 7181017131)) (node (lf 126457193447558) (lf 123151745466446) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986798631) (lf 1130533264412213352) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743115) (lf 3457393) (lf 1153056756886061112) (lf 95117487743115)) (node (lf 62125695672337) (lf 8855355973274968883224) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644899552838074382) (lf 1098963530625744908) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210991) (lf 891802890870751240) (lf 7584210991) (lf 7584210991))) (node (node (lf 3556974613) (lf 13423370312) (lf 3556974613) (lf 3556974613)) (node (lf 105015642742935) (lf 138551887888456) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 1098963531296833558) (lf 47834326425623) (lf 47834326425623)) (node (lf 974963) (lf 972854491231944716) (lf 974963) (lf 974963))) (node (node (lf 1269899) (lf 100066497577014) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 7527172397661583638574) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 138005084799024) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 1153052356423565332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 9076870032243798425638) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 954842291477528592) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166948361) (lf 85222217662472) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404873) (lf 1099009161364930670) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593089371192508422) (lf 3506557) (lf 8781713136357328388164) (lf 9961593089371192508422)) (node (lf 8929043885775664726162) (lf 11543429164) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583932433) (lf 891797947900542990) (lf 7583932433) (lf 7583932433)) (node (lf 62129856946225) (lf 134148203610120) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230218758660702340) (lf 15033983072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 15033172054) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 1130531060825522212) (lf 5973286937) (lf 5973286937)) (node (lf 7986683961) (lf 1107963581577953294) (lf 7986683961) (lf 7986683961))) (node (node (lf 1351843) (lf 1135019267223158860) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 8265006135112823734324) (lf 1581121) (lf 1581121)) (node (lf 140752589652184) (lf 1130534360702631992) (lf 140752589652184) (lf 140752589652184)) (node (lf 3244301) (lf 7305739397988488773654) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1107994367903711280) (lf 1543626759)) (node (lf 1062952877763625100) (lf 116558433779736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 127553751547912) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1098956382188716040) (lf 1941613) (lf 1941613))) (node (node (lf 1140973577) (lf 107212048023568) (lf 1153051260267364422) (lf 1140973577)) (node (lf 134702591025331) (lf 105565196386356) (lf 134702591025331) (lf 134702591025331)) (node (lf 1089987672217763986) (lf 85222083657748) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 140753663541480) (lf 1107993268392067080) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 100065692762246) (lf 107213927071788) (lf 100065692762246) (lf 100065692762246)) (node (lf 516147) (lf 8855247897879028072492) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 1130511269750145062) (lf 1810643) (lf 1810643)) (node (lf 1711436585663037500) (lf 9002749779680795328532) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 15369281669) (lf 83572547584016) (lf 15369281669) (lf 15369281669)) (node (lf 1614019) (lf 864791189248278582) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1130534361507938372) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 1153049058022850582) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205143286557491204) (lf 3342691) (lf 140753461166128) (lf 9740205143286557491204)) (node (lf 105015105872015) (lf 6715425574329711493144) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 1130493675819008012) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 140747420631048) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731948684) (lf 13087637548) (lf 1153052362060709992) (lf 9731948684)) (node (lf 31339772796967) (lf 131953610063926) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007239381) (lf 738675561106538518) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566517) (lf 1108013059601661960) (lf 8389566517) (lf 8389566517))) (node (node (lf 48929945329673) (lf 954858789453594670) (lf 48929945329673) (lf 48929945329673)) (node (lf 1400987) (lf 1008900880974069804) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 140754334040102) (lf 6510321741) (lf 6510321741)) (node (lf 141304224686305) (lf 8560172037099036901396) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 100617059360903) (lf 9664315408) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 1008911876090347584) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 1130537660177088582) (lf 15638241477) (lf 15638241477)) (node (lf 3178801) (lf 1107975676205858852) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1153056755543883812) (lf 1204363)) (node (lf 11611234443) (lf 7822230214356251344912) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 1080980466318360660) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 1130537662458789992) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787525) (lf 3375481) (lf 8781541999571487998020) (lf 112709673787525)) (node (lf 11216124835161333661712) (lf 8265096191712208519192) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5302231057) (lf 140747891376140) (lf 5302231057) (lf 5302231057)) (node (lf 7449731119) (lf 91262686642184) (lf 7449731119) (lf 7449731119))) (node (node (lf 5704687637) (lf 1335374) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925142) (lf 123158993305676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511405016791359471638) (lf 747687708499165220) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 9076626823570268815372) (lf 7986667575) (lf 7986667575))) (node (node (lf 761869) (lf 1135007172595253302) (lf 761869) (lf 761869)) (node (lf 16980091053) (lf 95663283617838) (lf 16980091053) (lf 16980091053)) (node (lf 778319) (lf 17181925424) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 738672805482364950) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 1071957873766367280) (lf 10000375941)) (node (lf 90673421238057828838834188) (lf 1080943082923016208) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028745) (lf 91269867290632) (lf 7047028745) (lf 7047028745)) (node (lf 15638241481) (lf 140753461534830) (lf 15638241481) (lf 15638241481))) (node (node (lf 783705509597364358) (lf 3408255) (lf 1153052359644790852) (lf 783705509597364358)) (node (lf 64325255864371) (lf 98967723868206) (lf 64325255864371) (lf 64325255864371)) (node (lf 7584096273) (lf 1062934733740933134) (lf 7584096273) (lf 7584096273)) (node (lf 7584194665) (lf 891813885987192840) (lf 7584194665) (lf 7584194665))) (node (node (lf 47832447000599) (lf 16912769148) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 138553498501216) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311307448473) (lf 1130534359360454692) (lf 119311307448473) (lf 119311307448473)) (node (lf 7047159865) (lf 8707908115977032499214) (lf 7047159865) (lf 7047159865))) (node (node (lf 1351717) (lf 131954482479182) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 8265060178308352278580) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 1130538758749208632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 7305793441184017317910) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3277145) (lf 1108004263508508720) (lf 4764917767)) (node (lf 26941189316623) (lf 138548666662936) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 130852286480392) (lf 15772262603) (lf 15772262603)) (node (lf 59930162339885) (lf 738671705165299720) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1140957193) (lf 10939990040) (lf 8781695132953935151192) (lf 1140957193)) (node (lf 103916265447573) (lf 116560312827956) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 891797948303196180) (lf 48933972254741) (lf 48933972254741)) (node (lf 13651122103080490516530) (lf 1062958370958917640) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 31337759301653) (lf 1080971124496269356) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 1130522264866586662) (lf 1827027) (lf 1827027)) (node (lf 141304224719085) (lf 891794094777827348) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368103) (lf 7379382255796850196496) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8265060179407863906358) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130538759554515012) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 1153052356557783062) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9814001136676590682123) (lf 3309929) (lf 7305793459875714990136) (lf 9814001136676590682123)) (node (lf 1071961176664260774) (lf 8264952076524132401176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062970472097464516) (lf 1130504670935449612) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590573) (lf 828744798566531080) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 12080930868) (lf 9076897092324469669996) (lf 1204243)) (node (lf 65424633258023) (lf 12885540928) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771093) (lf 85222217875478) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576213) (lf 1108015258624950280) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5973155865) (lf 918841538447507508) (lf 5973155865) (lf 5973155865)) (node (lf 1548349) (lf 8855446056262632734764) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 138001863180336) (lf 8389369941) (lf 8389369941)) (node (lf 141304157569248) (lf 8560181044298291658772) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 15637733541) (lf 131951059927056) (lf 15637733541) (lf 15637733541)) (node (lf 8412634141899923931268) (lf 8855392024062220468288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 140754334302278) (lf 15906676901) (lf 15906676901)) (node (lf 3326257) (lf 8781532974780047196196) (lf 3326257) (lf 3326257)))))))
set_option maxRecDepth 524288 in
private def p39000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a8e27e8132906b215441a52a1801a006427f82e5026d4a7e43587e6a53b158423f529b8c4645842e986a8a533174c3585297a3e621e294ac26103cd4a4e34292918ba61c2a26ec3cf0bda13741f3528f80da4692946c6e10c021772945c4df07cd1abe1eb86aea5130c0c93d4a9382d6144c54952878c2a1464207528580ee0c8e43587a686430c841b48322a3bf06c48ef527b836649ea941c7e30f7722743dd5281802200340a6527f801a053a93ec1b303ce488403b527b8c1e01740f4489187b210423e1c1470fca0bce44887c285df019c20a415585e60d84177415182aa00640a85279820604c2389c5890e1f14ec2d7468d8e26171438746898d1a170c34452778b1a1ddc2d95275916a1fbe44c87ee98031bdc37d8c00a4e71e042da47f1904e1fc2938c60503b949be32586a8a4db0204051526b8dc21c32934c6e10c021c32933c58d0f0149961d9831aa4c7176c01452618b82170c35452578bfa11f43464881903a22023f6d2570fd9071e0d88035046a071a92fc103026d497604080bea4b70204053525982060204014472b8dc21c42393c7270b9a1caa8fec3ad0726451c151835d23fa22b292bc8b1117d49560dc81fb8c5607ea927c1a314b916de0d5924e8b6b16dc2aa85b49037231c1ae88271035494e183925191822036452880ca49f068c52d524d8b821aa2925c3b10d5149260d481a3149d491e04080a4a48b065c05246eb89a21baa921c08101813c2e06d80e701e23c2a16ac2d5026149060dd821f005148fe917920f00f1484e02a9212a47b44441a68130a477186c353523985f607a291bc3b1078548d612c86aaa467006c2ee52318c3248be1e8840ca45b0f44030840ea4570aac1be522986ca0ddc12752278372189c2ee52258366058c1818071244707a4910c6ad0f3d487e08584d6a403018451ec4272401288651e8a210dea287a51ec6f70df628f290ec0750fab1f5490dc8ab0f411fee44e87faa43318d40f392178d5a21e2424c86b1091483645487f6a40348049068074a42b47cc421521387a21034908c075241f20cc906c8a90f3d22ee45d88bd1099482e00c801f0181482621f842518a1481e2739205916621464528850a40717743a786e50ae148061e881b30fbe20cc0f4871f081d47fe2248642a3fb22f440951fb874a0ef28fcc8b311471d143cbc797114547de1e783e4a3eb1f4c8f9c8a9106547c62ae856f090147be0d881c6a3db05bc0b1817b1e9147ae13e86aaa3d307b435551e7a3ca30dc0ad8c32a3cb05bc0b18ccca3c7186c32151e1879e179421883e4a3bf0b142f38039039147763848766815b040c09940a98152003c05651db8b1e0fac24051d98e0a1bfc2ee51d78e361db23b4c3910cc21d6a1e6c5930ed104ee3a687670ed21b842fd85dc826b04d4008813a87970f341af83ca8f23011c1fe478f80161e443c751d580d646528e9c5f707f547462f381c6a39f0c648dc51cd8c52472e37083130e514726159837ca38f0aac18e51c5803e053a8e1c3d7036e012401451c1888a46d28dfc21d049d1ef645587bc911b22a44464cc3998633042b851bd8c0a01241ff482f90d620ba8ddc8ab0fa946e63708728a36f0ae41a751b58c3e46c28d9c10506f91f76081804505ce04da3cac7950fb9021e0cb808690bf224442f441387b2104a8d8c3d9082946be312862d04fd46961ec91a4a35b45ec65551ab839e00a28d4c01f02ad469e32586a6a34b18b420a51a3837207ea8d0c1090299467e081814ca33b04940958028a337174c3865199843a0a0a8cbc58f0a094656314841787b2105a8c9c3d9232318b420b47b7913a1eda8c7c39907911efe44887be910f227444348078dc21c2a3cec79d100d46362c6839d23171d343b44855915620aa004c009000217a433283e5110e22744164841917a21523ccc7991081462645887eca30f190422a485b90da216a8c2c79710b1460e417886b0fb546061cb9150a2ff201445287c8a2fb20ac455887aa2f7065c06051798dee0e343ac51778c961a128bac327078545ce40288a5116545c645d88bd100145be10e827ea2db1874321516b8bea1c342e68642a2d3170439251678b9a174c35351658b82170c35351198b3e44628b1c79b116d45863118724912f1e6444b5133871e44ca8afc77122bb4454456515b8b3e1a543b65159872e0f0a8a3c38b228d455e1cb834d0785443e1a4910ea2ab0ccc1de5153837606f41be5151843a09528a7c7df115220a28a6c36304fd452e3a6839f0d021daa8a4c0630181451e2c386f70eb144b61d1912c8f8f22c43e35145a2620ef28a1c1cd0736093a401c8b1100545061ed83dd0ae144fe15182cea27b149c26684eaa277133428e513987f200a289bc06b082944d632d823ca267161c32d875aa26322bc410512f835227ca896c2a3060d44ae1a28190a253161c3ac5127825a064a892c5f50c851abe30084008d5b22a43ef40c78d5a172c35740c5818a005c0635123918e0ef4412c79d1049448634b871d0edd21be34a859f0e3a1db23c6c78d10de16fa88fc14b032144763b9911b84de230c3fac8990fe9446634a87728fe722f43f95117820600a2457c8b1115d445645e88baa2270d8418e5111868e443e1ca83c2a21b0e6c12847cd917622f440f479b8f361f32885c45f08fd442632a83770ae1) (ReplayFast.packedGroup 6 0x4dae2b085aea6d3211c41653678a021aba9b2c461010d4d8e6968d2f0ae14d8623591f6a6bf47dc2dc922ea6bb45f49925217a42e4c929add3250bca00ec43d885526854d66306922ea673016499c53578c1e079a424c84910fd4c962f28634a62f1834362922f25fb4854263500b8d8a1af480552f5a4624a7e94f92b2a5c317cc32152dd88d647828eed1dd24614ab62fe83fea0131b143619008a5534d5430c825f23b94a368b291e2a50f459c26d52838efa0f2a93ec8bf115e44ca912d1650c85480630d91a6a3ff02e494181e6a3bb20f427181e6a3af162428551d180c24ab251ec617147944d60289224a25b1854900510980a649f2206c60f08192a4e2f09324917b184495448b188562a4a455c06125e922a63a89108914b0e4489a489d809e4ce244dc6b7262d226602992ae91070f5c946487780c24b8243ac3d1250d21ce03092fc85ab041416a486d83624742435c74d23b921a62ce91d690cf17dc8ff41c5836207120e5c1b10395070e0d881c2839306c40e443e3879e0f8a1f4c3cf07d1209e194912c83cb06cc0f2440f87a2103a0f3c1b303cd102e1e8840a903b10d496e47b1904e1ec23e7c8270f9d205e43688168f5f21b43d74793903a1e4a3ffc81d0ffd1ea640e87a8907721ac41d478b91321e2a41fc899107d1b7e45286de900b229440246499162192240ac8b110291eb645887ac903322f440c47ab917a1eaa404c8bd1011211e44e88468fa322743e847b591561ed2005c8a900151b7e44d86de8c93220c32445bf90ee16fa431c8750b7d218643985be8aa721a42a9481990c2154a40bc8670aa52056431855286bb20641ae47b3902e0d723d6c81506b901fe3d6807e8f571eac03f47b18f6601fa3d7c7b100fd1e2e3d7807e80171e2c00547938f26002a949c75f0bf64a4a9aac61900c24d4e248922ea6a3189444852ff80b64bfa950c18925414ace03092b2a5b710ac96d42ef87b20bba938c1b724e11bae3a786ea838f17ac0e3521f87ba487a918c06124610f363a683cc8f230f5c3c85159876245628e9c3d723a5043e0ca810e88c70f6c23141dd836e07721fec3d707f9100e1eb84028cab1d4432a47678e9a1d9a3b2c74d0ec91d8e3a68762856f06f415b44d787ba135a3b5c74d0ed544a61c9912887ff0f5c1ff43fb87ae0fea9a7c629226d46f61eb91bca297164c8a5534d84f2031a9a5c6b30d4d095e2dd86a084a7094c1b182569057154c1ae882b10cd4a2e21a928aa5bb00ec94552c3803e028a90cc625236121663258682906717f496e482b90da20623f4c2b9026d138e40e87e889b7188c391440d8366098435d921887cf485c31a43e580760f4443d8879115622a4415883307ca0f9c207840d09c6136c2cd84590aa6216428e5297a52e18d2208c6290821213e458884ea4d31804961875f09b249a415c8120a5170f3c2f2928aa52b0f4494a53498c560c448dc534780d6464a9a2c1070ae14d0e1e783e683d306cc0f452f18366183c97852a983664bfc13592a8a683033403a41fb80d206e418c81faa67f17ec961533d808e00a299dc02f02ee01da94ac513081d21960d9929490b321644528864a673183c957533780ce105a99ac5e50c121aec31a53338dc24b4e30092d2a6631b84997c62b0e4502b602380aca65b0fac2a2532b81d601d28c8c3d900da4642994c64b0ebe1a0a440c7a9110218d2993c8810f514c963608634a647486c03b5321a44201c23d3c7a7053621ac3fe531f8c3e10648d8531d80d64ae2279c4f30ae144de1ec9136a6330f6498c531b8b1e141a98cc4190821221645588848f7322a43dc488f913a223a98bc2330bd211bc975531582de01c23e1c05502ba04043e153138fbe0a6a988c0c904b20a6a987c18725dd4c3600f80c88f870c0c28c87c3256548360d9920c91271a843f4881d11254ac62fb92b0a61708cc2378094a6130eec14e52b189fa4ac2409c8bd10260d72968c61f25a14c1e0d980d504be01e491081e4a60b194c35552af83664aba97ac51325e94c0e2f993018c961b2434352ff8c22125491752f587a2186497a92fd85f24aca97dc2f50e4d152e17a91b88a1b13fc2a545098a12155c28652f9872e093a97bc61d237110061eb8400a5eb4a7c20752f381721eec41b520d83ce0a743efd20d0fbd4ad630e92b48f8322a43e052f185f207a296ec3d700864b72977c31302a14bb617284ff0e2101ee0d9807aa5d7191c33252e985ca04d2973c03f222d4b962e785d100514b8e12c80c2a5c30f44181928725664a7e94f883aa5bf0f642f98043088a4b7623e83fe88f711ec23a8570a5a317dc968441587b2187420a52db80aa4a9296cc6e306f94b5e364926ea5ab05f403c4871915621c42df52d38a020b9438852398366014c03dc617247101e603c800100f54b462228642a59f0f3c01983e6a59b060c8cf52cb8d92186c35552c98d92469a963c08901f94ac61eb92b0a58b1b243555291a5221a0a961c6e10ebe1c2a960c22506f9486e90d882aa57f00cc26e52bd8c3e105a95dc1b30c2e0c0c0f452b98c3e4ade1ec8415888e105295ac6e10e454ac602392b0a56706cc30c81e8a56311242005223836605a417c922300f14abe12f81e6a55b06cc30c81e905ea1ca2955c25901914aa641d929f03cd4a9e01f80aca54b0f4430a8511081d)) (q (ReplayFast.packedGroup 6 0x3bfca178f410102019c01481031fb20144a1a8075064621fca1b86b9264a18d485c85e327fa43faa1bceff00820f9486a83d9036e50bc7a08067010200a40818fd900a25094a1a80750f3e1ab4349943121e150ce0fe9090a863019c061841704b218b4a18542f808250948378eff009e43ec34990f10c121aec13180d500ea1e8c19187fb10fe0a6c9928635044e42e42f1927105ce43faa12c69321e243ec35c9425286650bca1ac0ed1dfd50ce1f290d521f6124c7a080672486509687d869321e20f9486a8eff006642e401890130d7200bc7c8802b0c12032c9fe90ff0bc650cc31a849310fe3d04191808100ce01e48e18163284950ce34990f100563bfc0189013006642e40178f9127fa43fc2f180cb07ca435487d86090d7218d443e88470986131c23291bd0886169c87253fd8c0a14041738403014207721f2ceff00aa43ec34990f10c124ff40158043007e42e47c885e5286618d49ad887f09be0c8c1f2815d00ed50ce34990f1284e43eaa18d357206550be3698a38a85b1ce4872542b8c6a509e35d906ea82701d4075906ea78314049e053fd9dfe015487d869321e2182435c848f252e4ff4076922f0bbe17942f1802f106e42e487f8f91108e1404261846508054ff677f90fb0d2643c4304848f01da484a94bc6090d72123c94b46939dfe41bc0758692a7f317c49e946938d2643549fa90fb0d26435483793f9277a40ca9fcd0fb0d2643543088eff03fe404c0189412a5cf011c9b346938d263bfc9fc800100a2014c7ec9033263a4ff4872843d00f21e84a138855237642e49fd8eff263a439421e81b900ce0f649b0942b1e4e3e4404092e6a7f343ec8378eff27f23e4401793ff00e21e7c356886520661e848dd8693284e42e49fd942b8be24f94a14c2012121509e03391c0a7f31a4c0338eff278a4fe40199423a38242e29e2ceff087a10cc9e290e4a7f341bc87d869300ce3bfc03a87a10f3e1e8c42a86ad0ff6211c432903328464fe4793542582063f62a11d1b5088a42e49b093fb83fe404a9fcc69300ce02049fc80c890cb184c43253f9807e41bc87d86930d7a096414d82270102019c0558465099246d42d3844721c91a4e83790fb1dfe3d04349909127f21ab49fd820120654fe6349909128363bfc83780d5009e1e7c03a80711dfe4fd486a93ff1f224fe485c92b1087a43929fcd3f521aa3bfc21b90e5263a4fe2a0dceff0062080c80946939dfe41bc06a90fb0d2600cc01790b91f224ac4872818128361e7c21e8078a8373bfc35691f327f6506c81990d500da4702349ceff20de035487d804f28421e7c8f9941b0d264352a0dd3f525fd4fee3098898a7330b1ca0d4693a0de43ec1318eff01aa013ca10879f0f461fec98493990d5a1a4c95793fb20654e6677f804f20de0354a1090fb28461e8c4238419088e439435e9398a847124c87d54219dfe01d4038818102d205d48728fd91f224c7495890d5084242e2a0fc465283b17c48fb54078c2600b40669406a83717bc0e4541982fa01da9b0c5f126c1505e3089415805a038ca09c48f2425504622f8654a81f4c740c9540d8c3e0bba3dfc7bf0241502e0be90e4a813184c02980d7280f09aca02c075280748840f35401886e43929ffceff02ba05dc7ec931d21c94ff677f8201263a42440c090e4a7f701b48da53f982c63f629fbc44507fd4fc63088055005a123c07193f1245d4fd62138efea7e7013c97f93f1a41e01ca9f7c6c5084a18d29f6c3af22214a5e94b922ea2fb47dc8be8634a7d70eec14f53e9806a08bc8f753e7a6ea440a9f2c03b058a07229f1c05d05f207a29f0c0a109054f7e1d89110a7834f0487253dda37621ec31a531789224c5a9edc50527b3157c2d753d7807a17c49e982c527ab20c43ca81c8a7a7137c9a153d1858a42429e7d091058a3e429e6c5130846103a9bac61b26e94f2e3628634a7930e5c1e1836b04a94f1e40d876ea733036c9cc53c5a56242e23ecd19320651efe3df87d8a7871cfc87247e9807a4d0c0e484d90fd1485e3079216a7831ce487f53bf8832110c85c86b92649202e3d0879f23761ab40e491ef03ce07a41c482c104260ea43d6848990160c1a241c4830ab212229dec61900c2098424791dc833f00ec0cf52e38c32018435692e303cd4eee33d86d2a6ef1834212922f106e47cc423887926ed4ee613c862723454d769ae92dca76f1354373810e89f3183443d887910aa47cc8f0849f245d13ce27c84f2a76b04040af8144a52b017c94a53b38c56473a9d8c34307854ebe1d783c4a6bf00dc235935ea75b1fbc3d9535f89862114421885523e64d7a979c05b25fe098c97953ab8d8a1ae47f953a985560ba29d3c85523ed4e9611285dca7134e24917538fa3e64e3a9d1d215245d4e8613186a0a73f1404201539d84c6285a9cdc5cb0d054e662d384c6833f137c1f1419d833a067c41553978bfa100a9cac2e50a054e4e1d883c6a723189420b52a980b24aa29c7c8792649485e99c86c5242d4e362c5847ea717192c4415389a42a130a9c3c127021d4b7601b92dca70b1b8426d53838bda4d0a9c0c4fd08014dde261863508ca4dda9bfcfed0a2a3fda9bec35f06494dee2fb83fea6f315842d953778bbe0ffa9bac6cd0c854dce50e8333144d4dc6158810ea6df16e48fb4835906a103a9b6c58b0902) (q (ReplayFast.packedGroup 6 0x1c43cf91f326aa435422289df281e42448198fd906420be4511543f9dfe3e4401781c120664f0c8488f41009e05d406b80710f3e47cc3d091bb087e477c9aa901321aa1814024873b0e7e43fc87284fb08861002a15c0d700e21e7c3569429a55e41ba9ffc2c503854f0e7c893c321e24ffc8375421a6ca3d02a00c60528554ffe0e090331dfe00bc7a0804f01aa4ce43f3832327f710fc03a53c39dfe00bc0e090331e82013c9e193ff21aa186483780d5255e1f9c191842700e94f0e77f802f1e82013c9e180d300e14f0e0e090331dfe080c809802f1e82013c3d0879f10aa1ab483780d5255e27642dc861921fe43542fa93fb21ca10f49e153fb87ca111c9f353c39dfe00bc1f293d321724e2622293e6a6cb034c77f5305a7a642e20e0d38921e20704a1449d98bde0b2403883158faa07220e0c1c1271243c49e18eff1e8241bc06a83e50c4e013c9b29013006250843d0885523764e6487f89d91fb205a4a00831521720ae416285f11f2209cc09a49d99dfe05ec9c490f11dfe41bc9b2901300623d0402780d528421e848dd939921fe17d442a81c127860f94313831505720b147c881030c8610649828f2704a608bc07b89d8a60b4c1401f90b90fd317c43f45365a71207fc87841c1a71243c49e18f4120de0f94313815903823f649b290b9040242449fd94019dfe17dc06a804f00620c541629421058e3e443cf90ff2562140402391f321ca100420c844521aa144c248840aa6cb4e248788eff1e8241bc06a804f26ca43fca148eff006650843d091bb27324fea9b2ceff00663d04027906f01aa05641f2862727864e24878936500e61e848dd81ff202617c49f48f27271243c4a228eff00663d04027906f01aa05641f2862727864e24878936500e61e848dd885523ee11949c490f103fe404c8f7822701f602a29b2c5f50832190a139ceff0066136427f9401268507060ac938921e24f0c77f8f4120de03541f28627009e01a4100909104e6468c0ff8259202600c403887a10f4621548dd87fb273243fc18a82b9058a3e440c2810321ca0eec14c81c1045e3c9c98290b9086e4d0c26c943aa6a71b8c15b5305807e0c5e2808138862b3bfc01880d5009e01c43d091bb273243fc2fa879f23e607242dc85f12172190c77f804f062909ce77f906f271243c40ac93c31e8203541f2862704e64fec77f804f006201c43d0879f237647cc0e485b90bbe17c485c8643062b111420c935321a909ce18a831727860f943138e331c624d941be827326094d960a48eff20de4e248788201212205647a080d5009e50fc9b290b9006601c43d08855288e3e4416293faa88f3bfc019818521ca10dc9a194458be24fea9b2c36305724e248788201212201a40dc83d70bee07fc80982c7058a43fc7c880470a024d92a1fc363057205249c490f1040242440348eff1e8241bc06a81b9009e1364a1f90b907ae17dc0ff9013058a3e440239365a87600a49b28402a87f136415c81491dfe08048488159006601c43d091bb03fe404c16285f11f224fa4793943b807e04e2a19c01902614e269c4944487fb010c1fe538188864e029c4ceff20de3d0406a943321ca50ec85c86c5271150ee3068eff085a41bc7a080d50066502aa19ceff085a18347a0804f20de0354a1a9432a7873bfc7a0906f01aa013c359943b288e50fc86a9427202607f484893c327133bfc027942720261834216944d08ca12449c4544d9dfe512427e8f91092200bc90954339dfe01d403c8031030250cc809544b8bce4fa2a24c6050092100aa23c6b31dfe42e421c803300ea0c8c43f93250c1a5116a1f90d4a88701b420b5441875e443aa1fc3e500da50f63138416a8770f9487891038d9a440aa1ac79f23e64d4aa17c7fb0535509e306842d006250562f38880a817124490953fd806601da9dfc0c707c943ee191887f07ca3bfc216860d0c6a1cfc35990e50d5613fc349c5d30b861c421f2d0fb0d2643c41f28f2727fa4efc809906f27bb179c30486bb27ba4fa29a0c02d009e4d029dfd0fb0d2643c4a13942f21ca502c191887f27fa0f9479390fb0d2643c43048eff264a18d485c85df0bc6012487f941509f643549df8400a85f502c3cf86ad21f63bfca17903300a62194837542f8d2650bc878540ba7fa0f9479390fb0d2643c43048eff286a013402980df00aa40cc03c90d50d724d7485c940b2873110c8d25435a7fa3bfc1f28f27005a50c606f8074a8570124200542582c601daa09c02d0c12038c35c8881910201d29feceff0d2610fc87843e58d2643c477f843f07c91efe3df81c88fb311948fb43e58d2643c43ec90130bce43ec30483e527fa0c8c43f942a87cb0f9486a8eff00a2014c7ec934720654ff6a1293a1a8263bfa3ecd4251dfe1f647a0804f2742034c03a53a18fb23d0487d869321e218243cf8323111a21fc83786bb0c6a16ec24993a08fb34ff47c8942507ca435434990f11dfe02040339435286e1f6403b879f0d5a50c23ecceff00a61f62a1bc16f1dfd50d61f290d500ce4ff47c890fb0d2643c43048eff019641bc35c816f00f20c8c43f9325217250dc0299434a86f43ec34990f10d72182477f8f9102de01e4191887f264a42e43cf86ad10ca50d6819862d2362110c872942f8e7e50ca9fec041036e50941f290d507b243ec34990f10c12) (ReplayFast.packedGroup 6 0x4c320cec3e5016e186c77f804d00aa105c86a40b787ca3bfc05b804d00a60154819943d21a903361be8105056d02de05b936721a902de9c4901321e23bfc20280b7005600cc017802d21723e447938605019a06742a984010312114a2a9d389202643c40668837033b13f49e040cda712404c87880a707ca38cc71890910e7643fc1738501026a083403280810c0a0f5c0db8029020a048c09281dd2892091c12180a106fa09ec06140b79dfe43c4216860d2712404c05383e527421e7c3d186ad23e61fec20780b7019a04f40ce9357206609e40fe906f21221cec87f86031492062c02282e701d60eec0ee822705310ee603293b8833b0964053819d2066019406480c506bb020407e419da1e2183477f842d27421e7c8f9840f019a145c35680b7245e166c3d187d107a2029c05781b325660ea417e81410016117410c906f01d606740cdc45d0f621ebc2a9835d0b4a0ee40d740cd814e43c43068eff085a4e2480993a10f3e47cc2078fd90d5a033481992b305ea018c3d087bd064621fc05b90fb21224b347c8906f03323c9c0cd808102a6470c0c390b90f7643920cdceff0d5a4d5c12d8fd90c1a10b48f9840f25660bd4053806321224b347c883a9036648bc1e880af01fe002c22e87b10f5e214c40783070d8a4fbc15193250bc604840cd8527099a139a986c063261a055a87dc327041903360538eff21e210b49d083e504f203347c880a700c6066418bcf2701020322066d389202643c40fe90910e7643fc1f280a704f2189c02282e7020643ec2f28317217102de9c490131dfe4f2ca078fd9016e07f406640b7a066083495982f5259a02daa07ceff02d204fc84892b303fa40ca9e5c0a700ca018c8198fd9027e4aca9e2c10702614e2605381bf2712019410453c38bce00c43d0879f23761ab443681c926ae0e241099318a71343c49b390d527123c9c77f8055085a41bc9d3c03101c24874a2553899dfe4d9c86a8055037e43c405383e5010241bc10482790186032c3629426a707189499b5367814e019c9c883e4a6cb506477f532381be01e298cc60f00a64d5c0f482a3260f0ea413787f50f654bc630785e727954b5601f80aaa5174e9c3d04f41814e0f9420c89df27ea43524efc067243120de17081348fd34c8c26e47bb805e4cec90d928a84e7010407e41c189ca4e0a066c17b212102dea1b8f90814f09cc0668eff1e82013c05b90b90066508403a879f0d5a070481980a72026080c9c440a79dfe02dc85c8033019a3d04027942100ea1e8442a827313be029c0c490e509ba20dc0c18fd902b20c9c8dd8111038240cc8f781c9071241bc114930705fa0c044098801059d029e0668eff1e82013c05b90b90066508403a879f0d5a0704819942904e6033477f8f41009e02dc85c8033284201d43d091bb10aa277c0e090330b72183c8fb90f108ca080c80991ef044e41bc9f48f27007e1fa400f80fb014d09ce84880cd1dfe3d0402781c1206605ec1398fd905f21eea139c0cd1dfe3d0402780b7217200cca1080750f3e1ab40e0903304e6435430c942884e709cc96a89df020601ac0a952d59dfe42440bd80cd1e82013c0e0903305ea1eee983906e84e742440668eff1e82013c05b90b90066508403a879f0d5a070481982731fb221cc91192f121aa181c8788191088e2242139c0cd1dfe3d0402780b7217200cca1080750f4221544ef8103030a439426e90ff106e1eec13989df25aa04e23ddc837019a3bfc7a0804f016e42e4019942100ea1e848dd89df05721eea96aceff016e42e401980cd1e82013ca1080750f4221548fb91bb13be011401f90131e4e024c8f74837819a3bfc7a0804f016e42e4019942100ea1e7c35681c1206616e4a1447bb83920b9c80940cd87ca3bfc05b90b9087243c430d84212632435205bc9df038240cc77f8f41009e033496a90e5256243c405b9013006209a49b293fa84d3179c018860f009e1e843cf91bb0d5a21b40e4889d26ae07a4151838904ca09a440987eb047902de0e0903313be011c96a90e5256243c430784fd1dfe3d0402786052702100486a841926aa124406b883724261eec00180b6a5ab277c7a08eff26ce43c406b93c525a94d9e77f8f410882034c96ad36725aa3bfa9b3c1c120663bfc7a0879f0d5a4d9c9c4d0f1113a41ba9b3c79f23e6277c0e090331e820f942fb93c526aa4e2486a40cd93be011c06690f1281e4d9c87f942d019a43c44ef8047281e4d9c87f85e3038240cc3078eff1e8213f42008605202650fc3f093c2a87f3bfc01691bb27320724848942b8572508e0c48134a81f07048198eff019a43c43078f4108324d043cf86ad2787226483740cd9e823bfc066802d13be070481992b121ca4f0c86a86190856502a9e1c3e50c364c16222889093bf07048198eff1e82013c7c8802f278642440ba89df019601c43d08a2310aa3f6498285b90c32183c86a90f100d64c748729423276b00bc21b93d2a60b3d0477f804f038240cc7c8802f278642440ba942a93bf3e4477f93c3212205d40e09033005e3d0402780d700e21e7c35694291e823bfc02781c120663e4401793c3212205d406b807114463f643d088550b72186430790d521e24c74872843d13be4c12511c79f0f820be49da49dfa87e43c477f8f91005e070481993c321223d04027817501ae)))) (q (q (ReplayFast.packedGroup 6 0x4394a4a41e18c622c4c57d8397034e29440d593b115d616641139497162e4efc1b4836b07622b141a683cb03c2511c56c41e187561c743b888c10f2e203445f891512220e2c151832d03c21eb418286f90de2086c0f1825b10e23aa43d08078a77f2bec3188b13034e455c52853b1875e4ec2318cafb072e4efc58b877b279e163458a87670dda18c4575949b875e0f22318d43d158a1a5c9c489151222089c38e876f117e2304406879703c22b6410cc34707950786401838b05460cb43d682cd059e0c143a182190072044c0f0863100161f4c8f753bf95f652742c38393072e526c8ac83c325062b149c483af162a1a5c575871d0ede22fc457875b0cae4efc05093c8a9372beca4d949f86822baaa4dc32715f6526ca4f8a50a947227c3a4549fa93e52861a38ad8a93f161c8b9549d95f627cc0d18a512937525c58a9499869a4a0aa4bc397069a45641e18ac527120da41d7869715d61c743b788bf115e43948949147292b2c3c376940f15b1524e9f68eff15d552461a083c2a91f073415682e8a91b166477f548b8e3a1d12a44c4cd0a4e1c6c27588bb0ee1521e088818aa90b0e7c9e7548380d60642a40c58b0b5d51e604e9478a8ef083ca3b8204a8ff0734174545185565142a3ec6210c8551ee34b8772a8f3025c01454778c42087432185f304a151d60e68204a8e702843409420a8e31584242546f87be1202a36c21d076607ac102820d04fe07448f1546b8bfa1002a34c71f104d45168a2875890a71e7442954678cb244c61de91310eb551962c68766a8c71e6ca2f546183be0c12a27c38d289d4f3e2c693cea8bf4b1c0d050ff837e43faa2ec4d3021d516e05e827ca8b31f3c42953cf8eee4f3aa2bc7770b69515638d8770a8a722b48bc5451a87e073410782050c424492a27c2cf100a51364598758a88f0734a1f94458ebe0942a1fc1cd05d550f61cb9032a86f1bec3a2542d8dda0bb2a14d10f025a0da41765425815e03eaa10d36b0909506e2c1865928330e4c3ad540f825a0bb29fac06500514f9e12d8304a7a3028407e53cf8cf2462a9e5c57f22f1346663281631a314f1657d93c1834a29429dfcb150cb22c2a9d0c65b226649d411c506f8e420a8c8375389875a2b129b3c39920654d963148890a4631a7c3b9517385460e3437b9179022e45cc1675117917e22bc8bc510385e20dc412850ff8112094a87dc089034143c62bf86f50eb1439637a9128a1ab1d14863c797118142e626687752123205c462506f90361dd2819c3b10791404e29690c689e313c42b84fd9880e14827d2c4cd0a353e4639087709e83445477f4f278b3e3bfe1d58e7b8e3a1dc2719c55f0a0530361c4857d012622ae08f81a08b6316242d84873869a0f2a42dc797116520ae42d88c4901f118c2b847b3849e088434147b18a0e140c3d7c04725591eae02293c48f1717ec38685d30d051d1e8bf82d08de713fc34646df81262aea2a9c1eb04f911765bc809318190f960358412862f0ebc1a183c686030c0418b806100be39ea18bc3011d460174741430180a2014c02a8fa4845b014c215861900ee483c207419d8be24fa205bc04f01aa01c2053c17527ca1f5403c407f87ca029c05b807f13be43540ce8619206608042a9419d8f563d0437986df07ca029c03f89df21aa067405b80af1dfe0c5c7ec906f0b4a154c1009033284a06c41e887a10f3e46ec35691f323de4acc917840f045a08a418082fd02821ecc3c7845d0f15154e05386f3037e02dc1f2820522064d3218bd06f07ca029c03f89df21aa1d1c3cf86ad0aa6018c3d58f410de61b7c0ce8eff0b4a0c5a3a3cf4120de1b7c3a347ab8f5601fc1f280b70c36177c32147ab816e440c1f246f3a0260f9403f80b70bf24f9a36fc3e5014e01fc4ef90d5016e3bfc0158031006600bc016941b202642e47c88f27212206dc0ff83d7256202049fa903321ca22ac7ec80ff80c6445a03fc0b700fe11248728419033a03fc9b280b700fe112487284191dfe506c848818120de1916077807881ff02dc03f844521aa1e7c35680ff0aa7067405383e504b209e481984678c32079a07fc0b70c824efa03fd06f1dfe42e401983cf016e190420c819d07ca186c05380af26ce435407f806500c640cc7ec81b30c321eac3d0879f10aa46ec35691f310e64acc0f39231081e42440a082fd04b2096c28b82030f1e1aac809845d0c8a17c443893612686072437986df00fd03fe85c936721aa3bfc01980b70c8210640ce80a707ca154c80985f101fe3f643d587a10f3e21548dd86ad23e647dc9a191ef039215f41c4822908ce4d348198619256648c420783010546166c266882a8f5710643a3c19d26563bfa07fceff033a106485c80330aa6404c2f885a501fe3c9a2d2d3e901c2487207fc553202642e49b3844d011217c49b390d51dfe00cc20c819d016e03bc03a87a10f3e46ec35691ef039208a407f85a502a60bd43a392b3007e40cc7c8820127a11d1e77f80330be210640ce80750f4246ec8f7822710aa47dc23280a7010202aa2d2c185030e4f3a07fc0b71dfe00cc2f8841910aa47dc23391bb0392148c0d883cf033a18bc05380af01fe040c3c78f910f560b140e0889f0e8d154e85c936721aa3bfc01980b70832067405381ff04064e8481990910f3e186435693e303ce07a47ec825905ea) (q (ReplayFast.packedGroup 6 0x147457d8579064e16643ce8ad9072a524c45f88af03c51e768bc832d115a2bac88a83af27620d8ca4b87710eda4e24347912e83c3086c58a81e1155e229c58b83910a3a2bec3ce8a51227e2c4c2bc834d0b32457c45688b3116e4454402879b1dfe2bac1d783c3221e0d8c56c86f7035627cc8aa82cd06ae52728aac1bf040a07ac9c480fd22aa022493ec2c10341457e10d8b150a3a2bec4538b170f3a294489f8b13069a15e48bc8ad9072a078a89fd49914a11e7610d8b150a3a2bec3ce8e7b834e2b169418b128f3b147457d949f0a3a2bec56281e1155e229c58b83910e3a528408b86f705461e72562c52f1621086e0f08aaf114e2c5c28e8afb04362b14a504b0d918222cc77f854d0eb52b16193865b07221bdc3ab88b3100a0d341a08a5115d6045c89f421b914e2c5c0f08aaf0a3a2bec10d83c307620ebc575927d0e3a2b1210dc1e1155e229c58b9133115a1fcc88a835f06c2086c5758e7b063a1c548ad8b0c958b2b149c486970edd39ee0ef81eb158a4e24109828b1cf5455688a88130ee6084c3478ac5225f07ac13f421b83c22abc4538b17226622b488a83ab0435229e0f08aaf071e229a587c6230d512c2e3bc83ca914f147457d839903c22abc453877b0ef22c4c58a81a714a244bc56c834916160f0c9f683a107622bac5628b0f04261a5c45f88c30f5a1fd413681df05ee0814106903f03aa4dd2897c51d15f6229c3bd8b13034e29441cc81e1155e0d341e193b107420ec45758ac5161e0a8c109881a96170a2c1e183b11589245e1a483ca914f229c28e8afb0732164c3b386ed122e2b1489793890a3a2bec1e5851d15f60c9c1a683470682294456c8aeb0e3a0a8c3b788bf1182200c3cb82cf02e61d1248bd36715f5229e28e8b0b114e22fc48b8b1315f61dec1cc949b15d60eac38e83c907622b143b7912f8d3e2c3273dc69704d9245e45388bf0a3a2bec0d3891714a12c3e2cc8e7a922f0e649d8948d15d5229e28e8afb114e1dec3bc8b1309662c52488c213051608f2453c51d15f60f2c1a68a51114e16340d38b12914f0784557851d15f6229c589851d15f60f2c1a681a714a1229e3e383990ef6024c2c281a107960d34528811702322b644358b0e8ebb19842c1875c90e3445488c47698b061da228ec51d294d1f261a282048ae70d6c11482cc8a3b078455783830f92162c58580930ae6163458b8769116e1e6c0d0811111661e5c45688410b122c3c9e088710a462c4438d851d0b362c32438c1e1155e0e0c3e4858b1616024c2b9858d162e1da445b879b034204442c48b0f181a2b649e087cd8696064a3e4c7c9278207843e68aae8a3b1334488851d064e04f40c547cd961a0e9c1c1859f0f9a2c543bb8b1710e214f45878b110dea15fc38d915f0eb121c643888bf115e229c89449118a4e1bd43a247cd8b3e0e9c1c182952232230446288c7230a20941de87cd16220c9c199871b15b2449c0c88b0f027a208e26685270a391f362cf85230a7a2c3c588871b099a146c2458581102d1f269e08b0d0b6616d42ca85230a7a2c4458783a70e3616042668771117e230440a91850916146a0f0c1e1076e4f140f0912f03c2529c3e4832703c20e143e693cf162e161c4539129115a22dc88a879b068a0d2c5758ad90546208ca278871023e162458748a78dee1bd456c8b0f0b122442411c53d161e03f408f90fa8f9b2c549e887cd16151e7616787450f3a229a3e6c49d16191f260f093bf29522c5ca5781ad16261f341cf88230f9203f2489c85109d5208e199945115b11f2658a858d01422c2c2c28089074e0e14411828f158a51b4575891328ee2b643e48111023e064c29e8b0e8f930e7c0d087c9100a0b3c16586ed037e1dac10782050cfe51f2489c81f104220243e381a10222062c09e8b110e3e0c1a411c3a7070a52ca3e6c1e129522c5ca5781ad16260e7c9df891712261f34a5a8089014251e4585858506a60d5c1508b1528fe2b641518aeb029251b40c58ac502220a3c0d0879b10464552a3fc12328fd52d607e94aea9670ef440f911504351f361a982a1073e1f3457582a315b251dc410884f296601a4a3a54b383160644088812d0a462c3c5888581099a13ac376943e8f9b003400c835305422c540a5818b29560644562853d0d2e04e458894770f9a21a2a57d12f03c152ae0fb9264a95352a40f08387277e52aca578b0f21ca22e4412947787362c54a2894b1051e2b140e69476a8a30cbca288aeaa9630e9c1de54af8a7a449aa55d4a903c21d4c9df83b7295652b629e9272a9572c5456c86f70666161c3a98b0f0d1a047c820944f051e0a8c562946d15d552a6a5381e0a77f4f3c9df8b16a79f07841cf93cf294f06b458953bf83c206b458993bf15b224442c494a68cd719d433585dc92232444a53cb0f21ca22b488a8b11294b0e9ca2ac59d28a952763b894978e362c42488c53d025a24442d788bf0abe22bc28394958dda44a29dfc1e1035a2c4c2c383870ea60ccc8a386f7115a22cc45b9115100a1e6c9df858912214efe15c8b0f0d1a047c7b882d1034206fc04482530cf61ebc585846b2109244629e88718b5e2c442ca871b0c630e9c3b8421ba2322c320f0cafb072e18c458981a714a24ec457583ab0b3215ec38e8771117e22bc0f08b15069a078e1e583c30ef20da458b91792252) (ReplayFast.packedGroup 6 0x1feca68889b032e1b6c0648cb28db723dc023819701920664650466586ca0ddc12a88f7128e2d24a6a855d0aca15bc2b588a9005631d461585eb23de1f4c356866518f2014c43246658c8e1adc63a85eb005647bc3eb88870cca46ec43d87d329ae322c310820129b631f463a81b1002600541b28373008e17dc63882e90bba0b1436d894b16861a743c654d78c1218d420c842d234a3212a68c263019e0a6a5a4cd3d0bd6324c01581c70fb60c8c4178b49008e317c676856f0aca15742b5819702de02dc9a5c0c919852d26649802b1baa11bc8fb843318bd25ce08c8a66928f23dc02289471926066467649478aba15bc0cb81952386121c47b836506ee095435b8045032e06548e1802b03a6251c11989731896336c0708b491aaa1f7e130861300a60a6c3ef81e69693065c0ca91c303fa07fc6d08dcd02ea182421f8a93264e4c8a4b9c23308de17a444d8b4916a22224130882f23ee0fa408f8cd3186607fc21c8ce4928f1adc3238197032a470c6408c2b0bd2251c63c81ff19161824a684947832e0984309805303ce1f8c44786a10192124c63748f786ca0ddc12a856f032a0db42ae81972696251c0db81bf2386537c014848707b223dc4b9823329b2324c6408c8518f2535c13f86b704c2322c4bc8641185610844b7497387b215742b7848706ee0db46478e291ba237b4a70827f1aca09840498972a9c3184401b81ff18b63854070842100aa01d435d9327264923de1b2837704aa251c0cb8195036e23da4a3d34b06ca0ddc12a819506da065ca7494e129aa25444a3827f037200a41eb94db07ae323c2358dd0928f53544a38197019206540cb94ed037223de47b8028a9ab53bca6a8c8ea9c353a49a5836506ee09542b7819506da15740cb848707ae00a40dc827f29d653b44a394ef29c2323aa77c22f046634e2a76d4ed04c6097c6b454ed8ade15942ae856b1952098466154eb832e0322a74d34b06ca0ddc12a856f032a0db42ae81971b1a31ec6c88d2329d208d424383d7005206e413f8d4d128e09ac0648caaa6970d941bb82550ade15749a58d8d18f6537c24294e99a4608d42368950a9bf31ec6c6836506ee09542b781950aba065c0db91c30052121c6be83d908de17a401b8d8112a60234a7491f71062310c3d494dea9d3108462154e198f231bc63a825f0462251a9a5d4e10ade06542ae8197269608c41198c75036e470c014848719020f6464294db0d86106c4da89a529cf190422754e3832e03248bd825901965012a64d22100e94d2ea70836506ee09542b7855d2696121ca6d8951832a065c4a8895300514d2e1b2837704aa4d2c2b781950aba065c1eb802912aa53240cb819507ae00a42e4856f0aba53a2a70c36506ee09549a5856f032a15740cb8c8f29c200a40db85c91a7208bca718dd112aa539ca74c48507fd539e1b2837704aa15bc2ae94c9a99212144a854c98bae17442ed8195032e532424e895ca9cb111410454e386ca0ddc12a81b71a72323c117856f0aba0f7c243846b12a153861b2837704aa4d2c6478d6507b237b4030861907ae374401b819718b6038421080750f3e1ab495794dd83ce4aac65f534b8ade06542ae81970372189c01483d707b2175424394dd191e37446f6803729c234e40ff8c5b1c2a038421c80550c1a179403a832310fe4d2c31a54e187ae3744117846b12a5537e02a8074a9bb15742b783d7090e53642ae856f07ae121c118895329b711b42348c80a9b30f641eb94d9046611b44a954d9832a32046428c750bd207f40ff8c7d1856322c019843900aa1b04306863510f621fc42a8323268601dc26c815902ea04cc63854d79926323c2f0836506ee095463d819506da065c63c827f04c2251c1188c75036e470c0148c8107b23214030841f0819251e0ca8197128e251401454d5846231d2a69c0cb22f553460cb8195238632040158045185631c421c863510fe0c8ca67817503fa31f2a67c19700f202dc06580c118dd21ae2c8839d10d553360f583450419532e096834b031d53263208209036e00a40eb85dc8cd319a433985dca98f1d443288570a98b16642bd8814a98707cc10454a985ce52a2a60c223050552fe1eb83db08fd19c633886670bb952f638087070bb9090610980b104814af62e685c10e210d5622a92bd0899090614483ad0d3e447211dc24106aa08eaa5dc1ab13e152e620d84331d7d52de21984311df152d676c843f216952ce0f58280a95f17042e5868b0da508f61c182870479516e1b1835f03da516aa54c60303b9529e0f68204850b0d140f8820485030a141b58280847b084c11e54a1811203d2a4fc67708fd52760f58320a92f17e40ee54378ee2431c1999436a9271c6c411547f90ae22bc87250918e36133422c857d21221dc289fc58d227d51de34781df28db0ec413f545f82ae0642a28c57922f145d61d89174a79f0e648c553c587321dec1e453c1869a48da489c91311654efe088945ea7134a1c18e515f8efe0f2a8aac3b1221d1d761c78c0d0dfa1f3c45c875ca27f1dec8c54e7b85ca1c3257dc71d0546206c3b842cb84520b2a575c30f00d2467a562c395078d229e37b879d8e3614768fc912884371c6c0f1c745218e1dc20f0c51d15f6086c58a81e1064e078c73d8a5083c70784193821b162a147457d8ac503c2086c58a88a7162e))) (q (ReplayFast.packedGroup 6 0x35f463d8d91188610cca0b92b91b011ede00485f318f60ddc1b28049008e093c3db84490f8611be237864294cf17cc36486428f87335c62186210c3e18746a68d811b321f0c47bccff032a0db41b9814f02ae061c18e47b7808e335c6218d8502ee1edc62185f308320fbc2228d8127e24c046c847b798863614243c43d03c111be3678d9c801323dc0048d8d18f611bc6be84870092348c11a8c430056071c3eb87db0f6e0c8c5338d8908da038c21f8095000a01d2533c049008e112463d8d8d1a4608d466b836506ee09542b7855d06e612148e9846d09f6365417882c916a1121e6218d85090e10642158441168529963ea8070890f310c0238cd71b0a05dc0248d232516071a237c00918f6363447b846f046a348c02283f488df15742b783df090e002463d8d8d08de23dc1b2837704aa29940228c4314ce074c5a84a6799ae0f7c5338b67087210845a1cb431b1129962ae856f07be121c0048c7b1b1a11bc47b802b06ca0ddc12a8d231886012c97b8a65025e0b945b8876b16ea365297bcc431a4611bc2f481c70fb6083c41791f7083210845a1d1b51b01299623785e914ca05640c481831b0a33fc21b805101be2d0a532c46f0bd204d426c83e910621e540e343f58332335a004c00918b600241b2837704aa23dc1fa8dd1191e00ac5328d39008a4bdc70a843928724faca6a8e28a7d753ac13c93eb1ac9535635d860926b950e6004836506ee095447b83f51ba200ac6478a651a72011497b8e15087232fc9a087a1262b215496e52f79ba24bdc20c8421236a37b297bcdd114ca34e467492f70f421e7c42a86ad287253546f69315032e186444c94dca9ab535420a807f03fe080c6b2807b1b6153566748dd11c0a11ac0cf543980a64c560ff8d64a5ef038497b94df00ea38146878055263a37b2532c0e1033a1f6c19193151c2a29946f68055084201d298ac19d0fb60c8c0708439268201d49ee8cbf00a638a4a7582791ac929960ce87db105e4c7c9b043f5991e00ac024804729aa34e462d8ce901c20fd453292f71c0a537c68793151c2a53a49918071085a014c6f694391ac953a60ca8159029d4c5601594df1a1e4c746f68055262953863fd829ea9bf01440ae8070a5ef05dc21e932294cb323c07087a10f3e1e8c8dd86ad23e61fec8f7944b27fe16e42ef85ef1c2a36c471692f71c0a29946f692d104021acc6b2829b00a64abc12c94eb197d4bde2b7855d09f612141fd4a65885605dc96d8a651c620d1497b43f598b603840248d39008e33a401583f507e6537c3d0879f237647cc8f781c3289617bc15c8e151c5a11142248ded1c0a4b6c38886e11c61537e20c807900ea05dc02a8e05088637b24b9c36506e62dc408f897316a20d2c17454d380fa033c04a400986ca0ddc12a8009185608cc2b7855d090a11b40748de49297066461940098012534c4a593911909252ea69800911ee538463784270056035402a80750f4221548dd894b18ea17aca6f494b805606540cb91c312955386015842729b5537ea6a91ef18e9536e02a8197019209e463c94d98c32538aa6bcdcd27d63552a69c46d0ade157424280e104660d941bb82551bc94fae029860f29c54c2e20c843f13be37a2945c7db06464c8a6f2c0fd140d2dd637a8b749693109c21e8de496874a2c0384a678aba15ac08f811716e2299c29f8504928f486c03a4881832e199613c80c880130ddc1b686650506096447b81970012251c62f88811855226e8dd87f891031adc119829b0ff222148dd889b038e312c0248c3a80130ddc1b6866504fe0a0c12c88f700560024a6a88810bd647bc3eb87fb16861b0c14d4b4386ee0db4a69828280130ddc1b6866504fe0a0c47b836504aa15bc0ca855d032e470c2438009128f032c0604009808a065c0ca91c304b200ac00489470d6e2d245a1823305361fe43fe88850646226c0388cdb02b205740ba8d031b422d761879280968732042108b4296931adc0cb8195238601d43d087a310aa1fec5a4494799263754119846f03a607ac0fe8b5116ba0cb46da4009832e06548e18005128e002403c87a10f4621543da87fb27d6324c9858dd4a7d71adc5a4c29b0466252e64085e929b647da004c051032e06548e181591296053c35b864718e6340c119846f0011252e676817503fa36d24a3c05508322d0c4a589471be12d0e20c89471909252e35b823305361fe4442889b1b8a251e31682ee910300ac2b785650aba15aca6a8c751a7a038435b888105361fe43fe88850646226c694804719a21b6c9918071083201544a546db832a05640ba815d1a4e33dc187814c8ccb23dc4a394d516921adc33286db187603845a187df1a3d2d0e4a386db0cca30ec07088f716921adca6a802b1102468c5a182011a4e535c3d187fb27d5535e070802b0ade15942ae856b29ae01d4991805500a206049b18cf7263a34c2a6bc0e1005615bc2b2855d0ad61064a6b807100aa46949b154d782ea06040b48cd11a6233dc023931d1a5210846964b4380561adc61d80e11102083c69a830f19ee01445a1807500e210e40ae8d29008e33425a1c6090bc21adc2b785650aba15ac3d183230ff621fca688635194a1064216894b85de4d8a440c6070c5a18846968d3500aa1784216888091534c9c03a46db8cca23dc4a38b4929aa1adc0e387d7110e) (q (ReplayFast.packedGroup 6 0xd4291800906ee06541b281970e7e1ce439984dd2386093c4058451192e36e46a093a727ba014c0278e371ada331418893b89017326c6a293a727ba014c0278e3b1ae222046634451832e06548e183d710164cfc64f8d49274e4f7402984509017065c0ca91c30a02202c6e08c9f1a9225c4945944a901714043708197032a470c2fe836506e61d7c38682e910161acc365881d11de19144b8c19502b205ac0bb8ccd06260532477c6090ade15942ae856b0f420c8c3de887f0c6a179c63a8cd1005a505c0bb926926c6040431491cb19ed20766498d3d19da512c0bb928a901717f41eb8195032e1a1434485d7227113762ae856b1b4237646f084dd1bb911be291800907be1cfc39c873308de15742b58c4718c631ac63384dd8bf64cfc370875f1cf61412237c009006a1ccc39c873f006611bc26e882910aa1ab48f9887b266a202c99288ef12e2207402a872b0a5e01da40ec81d1be92bae57586270c4635c2575ce3b0c5635a24b8c4170c4a18a471d48ef80a6079c148807490171ccc39c83df0a4615742b586070c1a183c4058503082e20766fc93311ab1202e0048417011d11be01987330e7217943d0832310aa21fc9a1933509b2149c40e880b0c0e1834307808f07b211bc3658e4b08a2391a237c0330bca4d0c26c808f07b211ba405c32310fe4cd401985e50f4221549a184d9103a1e7c8f993250e561acc405808e903b38ec71f933f1c6d202e312864b07b20c8c43f93350f3e1ab43d088550bca11bc029923503cd1cae02a840e89bb00cc2f283df103a4d0c26e84d90e564bdc63e472b91de0384991807502b21cac0298d6d25d2334a395c8ef01c201d402a932302d605640ca8197037207f44058cdf00961caa477cc71192e0b9409a8159030601dc0288c7290172bac09a82e51a2d1eee17381388e570f64014446f80664afc8fb934308ca136423791a71c6d11be2fd84511c764ca472544518bf61b8499f8e3f1aea04be3259226811f37e46fe933f1be900d601a8d8908de023c39f8d78811f00d46c4846f011e10ec0f08523032a065c228812f005111461eb83d908a104be01a87b6811f023c23780351b1231ec004812f1a9a25c4a72802b02b2310c22093230e561e846be91bb0bfa53a41f981e0825f53940158159064e31ec307812f19fe060c6218cd70882014c99187bb1afa0124399880b1a45023e23780351b120654047814d062625c2047c46f032a065c67f808f11de0f5c6ce802903723532477c523032a15742b581971afa4e5466b850509be058447788ed00514e560ca855d0ad604cc9ca81309b3b00d40ef8195032e2a568e18208811f33fc23780351b1231ec004808f1a9a04be0978441188504be30794e50a4631ec1bb83650aba15ac3998d99152a18d435987391b2a36742fd86e10ebe4cfc386812f05c6141412783f90d112a5643f8323188605ac99149718e663662047c08f23263602395c1fd2646348c3d08855237613749a181c91b2a136415c85fb0e5522c61888724811f00ac67f85231b12101430684290a264a5402f883d0f52310c0b588b100e611441f7808f152911be01a8d8912e211ba9f8c195029d11be01a8d8908de53949f8802b1b0a31ec0048c43284650c4a6a942b1af153962f285e71afa0124691542b8f4246ec42a802b29ca36644d694e91afa50ac0228cd70382365437082e30e2150ae0158d23009650ac0e454e9805601240238d2319ae072415c82c90e5636524d6d1bb10aa00ac26c93431afa012469189ad03915396191887f0f422154015860b0c6a1acc3978d951b3a539426c84fb268635f2a72c75f06ee0d94949868d29bb076412754d58f4246ec42a802b29aa35f42f2934309b2537439a8d98a9bb1cec6ca933f1b39535602480471a46477c66b5423832a014c0288d4d19fe055c18c830f1b321cd46bc53f188de00ac00980151b0a00d46c48c7b0012065c2ef85fd0bfe17ec6be8d231b2a310c0258439284613648ce934310621ea43ca93991af2037c03a805300a24fc2a11cd89188610e469194d50fb607249cc82b9284635e2a6ac82f26c150e63af8d9ca4c706540cb85d924c526b627e84fb19ae0b246ca4971887e310a237c035032e065423780290f6f06dc0dc820888df00d46c48c7b0ade15741eb83d91afa1204218846b089e269201acc7b0ade06542ae81970f6e00d401483d71afa12042358c4301c603f446a43f580aa060403b4035806a36141b28377036e093c2eb81b9001217cc63d856f06da15741fa8d7d090211ac34386c91b2209fc4b8869f13590fd695883f4806b31ec0db8d23006a0d941bb824f0bae06e43db92e5001217cc23784190c821a1c8f894e51b02310c02a943901c61e7c03a446f8be611baa1cc1b91a9a18640ca86ad23e64a5467f815705ea4aca972c195032e4b923e1c27f01911ede3e18d850f6e35f463d8c43086e11aca1c8cd702ee067c90d9322a873038c21b802b008a348c9b088310f524c8c03a8159030205ac0298d7927e333fc5758d4ca5ef05f499147c38f6e35f4015800918f60ddc1b287c3008a310c1278d2325ee36440718433282e4d846c08831263a1ea467f805100e94c0620c8447282e360297bc5f30ade1574364864b16eb120434347c38f6e00242f987c30d92192c8f8804b1687073c34347c38f6e) (ReplayFast.packedGroup 6 0x35828c9c055084e00b40ca819708d637348e18d35045e01d42d287a30b721fec9098491093a4c4465d4a95a3262a52945c4332515470621e84331b912e760bd8078972f30cc1b283730402311c17482c516ae2dd63678c6a952b2a5498f8a9507b215bc0ca855d032e2e5c5ba91c309024ada5bac009152a2e5c364864b0be615bc1bb83650aba093c54b8b74972f470461f8c2b152a00d41bb819506ca0db40cb827f18be098435e8b97238611141278c3b045e2d1a5cbcc2b0ade15742408c4b08d62e5c3208b9ca38300d40778a95001217cc1ec856f06ee06541b2855d032e470463c805326524c842408e7b00ea1e7c356886525ee324a990d329238231e4029803501de06540cb91c3264236e4649807524422192994d1c118f200d40778a95032a065c219843d190232248e1932125624c746dc8c9318e231cc0ae9314a3832a5498f91c0a6432a5454b8008a62b014c9908864a56f00242f98377032a0d940cb92f6a38300d40778a95001217cc1ec856f06ee06541b2855d032e470424092b725ef192c3648687049e06dc8d552b7805a0f640ca8197246a06dc0148045256e014c03a87a10f3e215435688651baa33b4235819f2572382295bd235032e06541ec81b700520114016861f1aaa334c23592e90f4221540cf92b71ab94ba603c94df02ee33ec98e8d5ca46b00b491a8d551a3e4a2e0ce918326c148d6016805300ea1e843cf91bb0d5a219469e819d1ba947068e08a94952f1b249684a9588a200d40ca81971916315c6b08a97152a373254bc05301c200b4235843300ea1e843cf88550d5a47dc2dc889903ce2a5c65d5219832a011417081890261466e63c8d691ab2033c654513984fe53aa73dc02d006632026e0c3bb1b81392e8cd86849c8f18449094db9806200b463a4d17808a52a264fc6ad113232ea603c05524224b6a454cc4f083e312a228c8a908a2106460384252432313a603c43f08a122a62288195032e22a48e18b43887e10c462548a988a200d40cb843f1856317c61d86bb045e512c07487d70ff6534414d8c2f04b203f405f446f8f4201c2228c03508de002407784510d8a22a464f8c750bce00c468b832310fe39ec31a44518c5e06540cb8c0723861144405c44f03c111462b7855d032e065460391c3090200242ff81b710160f6401484510c962d0a54bc25929d511462b7855d032e065460391c3090200d440584510c5e1b1454b8dc908aa11ac6044a97806a11bc0778c070d8a065c0ca81b707b200a4022856f0aba470c24081bf1016002489c8cdb1baa48d430486350bc637646dc87a110aa391c54b85ff03a6073c34385d30b961c4429f91b0952f2a5c0e7809314d9391e0ac815d1c8d36e6016932329be05646ced3f11a05301e01a846f01de301c3628d9c980f00d423780ef180e4ba42288d310d8a4a2c01a86c508a234c423780ef180e4ba44058db90f42215496e8d29088628b44ef80f6980f00b40cb860d00aa484c9d3941725ed202e01a846f08a200240cb86b301de202c0168c071c964ba4306805512e2484c24792f7892234f465294e3019209e468f52e98c5e15bc2b2855d0ad64d8c9d393dd00a6013c0288df11ab232dc68393b9061e083a934cdc512e234a2725c02d01de18bc2b781950aba065c8e18481089e392c6e2860d2426505c2488dd519661994a6b4e4b836e06540cb92dd08d64d7441889a50c1a1ea401481d3264601145dd811719bd301e2378009006a1144405862f0ade06542ae856b032e0f6472592691a6206dc8e180291b92120422a804525ba11ac2828ce31062301c08c87a9264549a69d393dd00a6013c7048d5d110232e2725c009006a1144237880b01de1acc6ce8e4b24d24a2e69e860926ba34a422181e08017022c00552698c5e002401a846f08a2202c72586d70d6603bc6ce83d90ade06542ae8197036e470c0148481008a44e46ea8cdb0c1248d431a85e31bb21d7c2ff81d3039e1c342e9868aa46b00b443d887f10aa0c8c99194df02b2391e9f88e46a27344e498a887aa2734c9473dc607082d392e35980ef1b3a06540cb86cb1b721e8442a8d4923864b746f04e47832a065c67b91c325ba340a6dcc02d26464d0403a815900a601449f88cfb1102328a6cec22f28964e9c3eb87db009e01443fd832305364c8c12c815927e253ac651480b81de1acc64488a907b2327c63a85e70062345c3d0832310aa46ec43f81c925e231e40dc880b0c6a320430484432432324a405c6b3057231d401885e706ca15749a19335264a136437d8c930c0e182c64b864b0d96202c09d868c9a2f533c03a815900a2345a64fc8a907b206540cb81b70bfe470c0148c81005601146388c9f299e537c0ac8d17a7e231ca64fc7a10646215443f81c1266a4c9464b8c930c16183c3258c9b18f21b8491348a9832a065c6428c9f0c1a01548e18c81006622a49924c9f98ea32144b8c055284d033e03e80cf103b1254979446f88de312c61580350d8a20749ae48ef8d96188c8d3481d8c0e183420b8c4e88df30ac01a800906ee06541b281972386093c61d822f27ba317c325846f0d9631aa237c5fd07ae06540cb86870d8a2db44ae83ef0051114601a800906ee06541b2819708de11446158c4b0bfa470c1278c3b27ba317c325873918c631ac3af86cb0d09137631291a688a3))))) (q (q (q (ReplayFast.packedGroup 6 0xddc13e87c2908b08cc360829a8ffb02bc07280f7092227da3e1c0af01ca03cc4f5422d82d6144c11640e581ca31ec06f8c4281cb03ac0728c2a8f4f52ec51446458b8e172401445bd834a069c58244e1884a10c46e2445d9b8a123c6ea44518ade15942ae856b190a08bc9b142579976097c6b041c38c964b2a08ac4911949025620d8dcc806f0ddc1b69138806b124412f8974800b00dc12b8005006a114454a89a30012045424c8095038611ac642897308b9070e6e28055091e12446ea8cb30c961b2430d86ab04f253646aa4095800a00dc12b8115093a126401a80ef08ca114454a89a3001215bc1bb819506ca15941b6855d0ad6065c1eb91c3049e4c0c22e84e126c637c4117809509261fe43fe8cb723760c8c06481c30c8a09fc0dc8029022e011c66f44e18ade15942ae856b032e015424784911a7a330c11780c900ea09643d3445d92fe321212bc195032e36e48e18e7a822b00dc54a8115190a109c01a80ef001211444d192130c0e18449648c92822b00dc0028465006a114454a89a3001211ac08a8dc5084e254401a8451152a268c002846b022a095c01b8dc5084e002422e86c9119d11761b28377049e06dc0ca8197137e46aa12bc009006a1acc35e92011ba9045601b802d006a03bc002846508a22a544d1800906ee06541b281972386093c981811508ba1af42578d3d1be2015490985b90b4904562329303032e06548e180ef0be615bc2b2855d0ad6095c9b18df1045e025408a87f90c822d248dd83fb27d213ec5b542578d9e065c0ca91c3084e04541178d48822b19045b44037800a119401a8451152a268c0048377032a0d940cb8c2b189e11ac62591c3049e30ec981822f18be1af42478b7516f10016004803508a22a544d18195032e001461581151876470c625803701d3186c9644037989e106c01b80e9032e317c35e848f0c22033c95b8c2f108a210c0648855111a096412b91f6822b0d941bb81bf049e00146158035045e00242288a95134617cc2b78195022a30cc27086c90c364c0c8f885bd008e190c8ed813302721ed61a5820489c3313c0ca819718be123c5b7895512ae4cf48f8411586ca0ddc0df824f185600d411780e9152a313c22889a300120db40cb8111022a317c35e848f14122e5c3e180f6822b0d941bb81bf049e30ac01a822f0012114454a89a30be615bc0ca81970c961b2430d93030d0a47c41eb864323b611241f78c53005225642708c6b0ebe318a045c5f302290016004803508a22a544d185f30ade06542b2855d0ad6065c077808b0832109c2198b49190a371495891c319be4d8c1178005012a37c408ac6c923c502560cb86bd29a20a6c9558cb6800b00b43fc87fd0f6a46ec19180950386001408b8070811700d40778451152a268c0458115190925fe2478c92822b015401a8195032e045463a91c31cf6320403a87a10f46215442391f7256e16e4649921312e71244a6d8c6e822b015400485f3006a0ddc1b281bf0062093c03a87a10f3e1e8c42a91f3108e507464092b719261b2498185bd18f24d5430c94e318dd022e01a8451152a268c004856f06ee0d942ae802d022a06fc945824f011612046e28951a606233ea0b8dd48117022c01a811506ca0ddc0df824f01de2a544678a0712a22d9c07b804707e62dc44b9897f19bd233e1eb836506ee06fc127803501de06540cb8a05005203f44674b6b8bde37d2502c36506ee06fc1278035005a03bc54a804707de0fe45028b6b01ee25fc66f8119023e01e43ea81c292ff00b40cb8055282e169403a85b90f4246ec0e180c929c6047c6698ced03d64ee208ac03508a22a544d180090ade0ddc1b285650aba15ac4bf824f26c6015401680ef0be6505c03a8d3d0f3e1b2498191f323e216f408a497f811600b401a80ef0012114454a89a30ade06542ae8197238612046a881ff040635646d2805300ea1e843cf87a30f6a1ab43fd94d310ca25fa6a8c02d006a03bc02a921100aa15bc2ae8197032a470c240808b005a00d40778451152a268c0048d5100ea505c3d087a30f6a1feca69897f83fe06dc0ca819725ee192c364861b26061aac0e781cd04b200a44bf8333053135460168d50a5ef15bc1bb856506da15742b5819704fe4d2a95bc6bd091e130a8c9c48f1b69354602a81ff040635449aa861929c632ba08ac05525ed022e8c9879f23e61e8401a822f044e00b40048451152a268c2f992b7022a505c0458d3d0d924c0c8f885bd25ef347c9aa861929c632922dec3d70c3606540cb81b900520fbc321408ba82e0f4442a8227005a15bc0ca855d032e470c24093031baa47dc2de85ed1c6e345c0458cec822b21541178227032a065c69691c31b8a0f3c8fb85bd0bda37d468b8cdf0117022c08a52b7806a114454a92b71345464e01a822f08a22a544d19193256f01540298d5903fe34b28c9c035177700b499549a38ade06542ae81971916315c6f4802d01de109c1e8805523262eec1178d35036e470c240844f1b9a268c4d2808b0052011467281150f4201d208ac8550f1e04541f14bbb9916315c6f480ef23260154213802d0ade06542ae8197256e34d40db91c30902113c6e68b67134a00a402281d919ca2eec08b811f00e6486c1f152b7a3260154213802d032e505c03a85a51c321e842dc87b529a632eca7180c904f2) (ReplayFast.packedGroup 6 0x106464089df1a1e28147144a2380a600d469c80310012323c1bb836504a2048406581e100ea11141918e1510fe4bc24b9c7c300ce00d469c8009191e0ddc1b282510242316c01880cb008600fc6e88ce9086617c40b781e100f21e84191885510fe4ed470284471c2a4fac99a8e288f8700d469c8009191e0ddc1b282510242316c06580d1032a065c6f6842703c21f0c6b281b900ca00a4021803f1ba2113c67485f1014e08046d847c38012323c1bb803506ca09440908c5b084e078469c8031019615bc2ae819700c21864a718075001a1e7c19180ab0d5a47cc43f847f1aa24bc470a41218ade15740cb80a90146010c23f40d18aba065c00a94bf015500d60048c8f032a065c0db804101a2359409087c3238600a46e883d91bda018430c803518b600cca7140358012323c0cb8041032a1f0c6c681b700520f646f680d11aca0ddc1b68cbf04fa00d23e1c7c31a1e2e146c647c392e6034409e87c3144632fa3e1cd8d18b603446b289731bda048407788771c6237943e181e09bcb058c03c47c381a235944b98ded02424ef471486230f861864026879f06461ab48f9887f03d2354417a8e1523721b1431a85e31c591f0e4b9804d024203440048c8f008215bc2ae847f248a032c6c68b8518b61f0c0f08203089d2e164b98ded024203446b28063255232fa511c0af00dd25ce026812101a23594033806b18b632fc68780d712e637440198d8d04be485c03a8e150f3e1ab40f282f9040636c24b9c06b00ce316c0268cbf01ae343c09080d11aca0024647804112e6385430792231b62363412f889d0d8a1f8c3f387fb06460a6c03a8227005e49c41708ce892e7343c65f8d6506ee0db41b984450406363413e8db10636097c17c8b84824303446b28121009a316c213843f086610f46408ded1c2a37447028d0f00ce4ac465f8ce901ae00bc10194df144636c2090c009191e01040db8195032e470c090802881a3034462d412187b2374420d8dec81a303440ca8197084e10cc6f68dd100da470a068c0d1009a01940368069197e316c6f68d0f0922035c09047bd82d201e2090c1fd03fe36c470a81690c1a48fa068c009191e065c0208195238606dc01483d903c207fc22740098112034465f8de5227225cc62d80e301a232fc04481211c2a002402981df00ce018c10187c28243316c071802d00a601d43cf91f30d5a1e843de885503be25cc0688cbf0ade15740448485032a0d940cb862f0c1e4b740f48dd1238646f4a24806700c613646f684531a1e1f0c207921909f614fc09f814119d238b43b58a5f0dee04824b9cc5b005a038c0688d3912e6385421f85e723fe3594029941300ea4e9c9e151ff81a232fc0448065001125ce0688cbf011225cc89ccd6500ca00124b9cd3912e6374489c8de598b602246f2513998b6014c01680e301a232fc03a879f0d5a47cc0f08d51888a11246f68e050c324acc9e681e705ea343c12c930c92e7316c016928b1b19034662d80d1015e15bc2ae8089090a0ddc1b28d51000a095407b806d12e637b26a8c0891aa237962b7855d090a109c21f84331bda38546e885f727ee00340044d5180fa03440278d6526821e7c05a825f1b193206213843f087a37b470a931d1c0931d61358613092647fa05ac7b9016930ae21f860f28292e5e57f8b71834a295250ac25f142925ce248897296df019ca754b6b884e4c2a5b3c00d01912d869b491f696b7178431a4b4580ca032254ac587283128fe2478d80941303f40624a0582c64c52501cd89085a36024d1c95712ff124c2488df092eb124c64949739412024c51749578ade15942ae856b1986123c65b4955884a4c5a3d3c7a7035a27f24a8c1952545226ea25884591360a6a3fec427282d1f0e6b28d0f1bda36c430c84272445071e0728005009a310c61587c3185e01943fe884518b608cc4a88955000a1f0c6178065187e018c61b87fd038e080c62382f91856310c4228c5b04660d941bb825506e60db418d80e5140602f45a28b61051e0f0c5ad41c7800a310c3e18c2f00ca1ff4422804d01ca316c615823312a2019c6278c3f0c3230ec0e387d30d5a079c12c80c712ab1b346354951987e310c62f894b8d6e233a422cc43108a252c35e8c5e92971ff442286b3240121163fe80050f8630bc0338c4f00ca30fc0318c371856310c1b68373129608bc61d8203188e0c6c17c89510d922114629851317d1254661f8c4306ee0db462f827f04c22dd45c6494b8ffa00143e18c2f00c630dc0328c3f00ce313c62180e5009a233c62f861b0d92192c4228c530a2628fc05e92c4908b1ff404584191089233e130931310c921163fe80050f8630bc0318c3700ca30fc0338c4f1856310c072856f0aba21dc9de8c6718be1874364864b10ce312c240846b146602f435547fd800a1f0c6178067189e019461f861900c630dc6158c4301ca006c62b87fd04c2317c362842510ee4d746338c4b0c462114325888318c6178c9f788790d5a4bec9594845988630ac072856f06ee0d942ae825518b61214119846d1bc91ff661780651886315c1068c2f00ca30fc0268067189e18640f387e30ff6211462d87e12376512c61d85ff001a1ff411381dd05c2252a3fecc2f00ca30fc0268067189e18640f387e30ff61b1414d47c3800a1ff46278c4300da30fc12f836d015e)) (q (ReplayFast.packedGroup 6 0xac019802907ae35f208ac00b0012065c08a80530c1e11746c08d91117a32ac3dc8a3f2426254601980311afa348c447c47d049602aa3dcc053001a00aca71445d822a014c005808908ba1ee4006802b008201d469e826925ed1ee622e8df10012065c36289711a7a092c05585bb83c211f4227445d8c1e014c004819704c21aec432840d119e1f8c3f385bb0bca089c44783230d4201d401580ab08fa117208ac00b001235346ac8d6900aa1aec4b88d1f0bfe092c020820d03ba0b8c6b680b98bc64a5a005c0b9001602d2067ca3f242502d6002837706da019413f8a088017033c004864b000a02e40318065016a2dac00581151bd235846858877161e388208ac0b501722dac0028063009a003407281150fce0c8c41d807500f239ec016802f02b232146398c7112a2183494a8c88822b02d405c80cf16d6002c004864b000a018c032926f161e04546ac8d07251237e208ac0050172018c032804d01ca04543dc802d00ea1e7c8f986c511b733fc43a8d98801700140318065009a096405e800b1bd235644bf93568017001402680e507a2002c6458d61005a1864a02400b800a0134072897f26ae353463c8cfb274e1b140168d1f11b628b403a820d08a61e7c3d192190ff6334c14d8101001525fe002804d01ca1f9c191807500f200b46f240cf8012192c00280b900c6019405a804d01ca1b2c4bf8a3d1bfa033c12c80bd084e001402680b50172019403186b31bfa17145158c8b18f2045430693570dc21ab464b88790bc618d2515c6b3000a02e403280b5009a03942b7855d005a01d43cf87a30d5a1fec1048c9b0902113c5158093053636249ab8d4c9937078400280b900c6019405a800d001215942ae8453041a486464d94490cf607741a585b319d1326e29d853f19d128f600280b900ca006c00e80090bba17fc104497f8d66188c3dc8de9190a35646838df9005a10fca6492888f73045401687b9084e358468588771c411ee6303842d12e201d43cf832323e621fc31a93250bc61ee467d8a3d1a351ee63038875252a35146b88e0f1bba390c91184fb1b7a0b8c95e4115991631cc63c8c9b085a21da067ca09017302d4002804d01ca033c6f48d81196e321403e843f26821e7c35687b92672356408a80b904c625fc6f84115996e3604642843f26821e7c35693391ab204544bfc0050012189c0f6926f0d9637f208ac97f196d033e08a80b5000a013407280cf085a183465c8069199600b403a92130f3e0c8c8f9887f0922255c0268069194621d46638cab0c1a00242ff801d0c96489c66293ee999718342168c6f286a44d265cc42d197200b463d8c6f255231e265cc36d06ee09f4002806f085a013407280090ade15942ae856b00ea1e7c3568e25195632a443292b319860bd40a88cb9198e188c2288cca997301d43cf86ad180e01ec65c8187195d3896216860d01ca502a0cec5e523ed033e002804d01ca36246458cbb005a109c03a879f0d5a033c68580691ac2186444c40cf8012362465d8c8b000a109c0678e1901ca02d409e806f0c4e067412c8e2508a3192c36586a8833b109c026802d00ea1e7c3dc807d092202e208ac0b5000a0134072837706da36e489c80750f4246ec0ce811503da09f20cecde91b0211444368d2c822b001410481f501ca01346dc80b5227201d43cf91f3033a183490981151c6225c450193a70d76324a08ac0090c961aac359897102290676002820903ea01a4072804d1b72002405a913900ea1e7c8f987a12376006c6c48d35191632ec685819d0b4a033c43a8dcd0bde3864710919ba716387289cc427087e37a2718cca525fe34f2501ca031b0232ac6c48d910c12125624a9212816b001403680b504113206309886503ce09ac65542579ac235a499a8d54816b0014036820d06da019c1bb827d00d6013407280f71c62320405a843f197502d621f8c8b1a16095c016807d087a02d4700879f2432537c6724c8180ce01b40269139191632ec12b8c80a27301b4033913929da27aa89cc01b0012192c2ff801d0c4a1774033806b00da013436291391952328c637860f005a01d43cf83230d5a21fc9448635198e33162f186e1198944e6035806d0aca157489a87a10f3e2154356933918f233ec96e8d5503c2058c22189d70b5e0d343d3513580f24d046f24e3186da0014033837700da09f4035801b001235346558d8918f633fc307802d087e50249a08d910f421e7c191864b0c4a2154356887f25ba4a246be8d99110636542f186350d661aa2716d19b1a9938a62d7877e9c2b140439c8d4099d3479c6744e05808e25426f6c6b9181537960b18c729ba3469461f4db1921e36360d689369acb335c26f8d7c9aa306ac3d34d3984d612545644095812a37a2687d24913ad33a62db89d68c8b06540cb8644997f0d942ae86890d0e17ec3b34c8f832a065c2ea85d700511eee28087ba8f7f17bc16487be99034d0403e80b50f3d079630b9134816f097c0b482f9016e48840f24c5b86ee0d940cb80a5015201041284b85884248ba068c03f014500d606592128013034401a8009191e0ddc1b2825101f60482511c195032e06e4036802892e717c401e87c3a43a47ba068cd8d006a34e40048c8f0ade0ddc0ca83650aba065c12880d10242032c62d80310f86019c4b980ab005211fc0dc8d651446) (q (ReplayFast.packedGroup 6 0x6dc02080288fb3002c2dd80b91ac23624029811b1b9a00cc4a880750f4246ec42a85f104ae4d0c0e4803f023e33922ddc0b90016362408d8dcd0b760f64511806d007e01046728d350be2254405387d91b5a01446858b5d02b2061c03c8e010f4221549da4951819603548bd8cba8fb302e40058d89023637342dd83d91446010469a85f1007e3394019800900ea25cc3d0822710aa46ec8fb93430382072423284d91c3a0ae405485fb0e221a342e9875f0d0e01b436b86db910203ea2ddc11b1015095e08d8dcd0be200cc0cb80ef00ea25cc3d0822710aa1f64055411b801206540cb83d70bfa010c23e8833080602ac92282270496032c69a8031023635840dc8a23005237a4026806500d201d465d8d0b0f421e7c8dd91f323de4bfc43a85ef1c323884575919a823700c4065805300ea1e843cf91bb0d5a47bc2dc85ef1132079c70e8cbb04b213ec5b78452817f335c06a8ca0817302e400580bf0b760034021803f0082095c4a889ad0d8a280c4408a2b0bca046c99a93251a7a33b430580a71c7636d4188925504b21b6c41688310ff61ea43ca829d00f207241db8159236d1b6e99a81c1269238da08dc00d10f621fc42a91bb06464d0c03a807900a2056408d93f11999046e08d86da945734a466d85e71baa182431a887b10fe46ec19191df00f2537c6d0815916ba340a501c6c5001a010c4a88041007e0f640048a2b1a52336c65985e7009e01d43d08323237621fc0e486350592182c3048dd91bba280c6ea4a2b8d8a00344a88041007e0f640048a3d23c2119407d80a9044e2dac3d08323237621fc4369335264a334430581c114552dae03a8079009e05bc6504a3d906221543d4887b00ea01e4992804f00a205643058ca3198e0c64940411b82360722515cd3d1a8a3504501c64b0dc217ec91349ad8b76539400580411a46010c6be80bf001a254401f8cd7001207840b7845500f21e8442a91bb135a07040e48d95057250e43464951819603bc44ec0d7248632aa12bc5bb001a095c06580ef04d3035c8d642578b76003405f825700ea01e4029805102b24fc467d4257801616ec020803f0086004c05f80b901120c8c43f889d04ae014c1344257864621fc3d0885507b200246a68d5504ae334c362864b0c4a07049928d6d0c1617ec6b886e10bb909a62f387a1237607244368389064621fc3cf86ad25e230ac9ab86b9042609a498c489d9a52348c68f85e50d8a183c31a45bb817e02e41ec800b001206540cb8a230b76119423e8951145628f403a87a10f3e21543568a0323c234a46aa81b7113a00a4033897e947b06540cb804d00a600a40db8d1e945702e41ec8a23037e08224a8c009032e032c07780a312a2460c50145bb81720f64511800b0012065c27cc0ab0496082205fc0b907b2002c0048197005600cc018802f144602fc2fe847d1066100c0558443049634c470a8cd0817f34a466d85ff04960774170820c8173002c00480b90c9613e405f802b006600c401785bb032e02ac1258d2919a217f4419840309fa114a05fc0bf01de28ac3d0807500f20154029804f00a232dc6ac8d0707720c3c0bd8da4945746ec40580ef001215bc2b2855d0ad6065c2fe847d1066100c055845309f6089c125886d26c6350402a860d0bc601d499393ee817f0024325800d008601045158a3d08ca027c05f8855033a371469480ef161f1b144b84a2b8082010c006856f0aca15742b58227013a02fc8dd886d26c634a40758a2a817f02fc3d0932a817f065c02a8053009e356465b8279017d28f6020803f008602a40658a3d0f4201d403c805500a601440ac8dc519be34b46ac8d070bca029c5ae8da4947b00248dd8a3d19b649a469486b30bce072434382c90bf6376251ed1bb10aa00242f2934309b228ac66f8d2d038207246fa82b9023617ec03c87110d0e0c8c37086b310fe37e430593249457015403a832310fe207227cc009032e360402a860d09f2117403a87a1064621548dd887f12a2280c0558043007e53946be8cd70c6a4d0c0e086b309b236549498cbe9407119423e91e11af925460048227049621b4691445d832e117227cc0550012065c06584f9005600cc052847d1af913e60658009032e13e405280a308ca11f4113824b1afa478469188310f2a21b227cc0cb0c1a010c02094e51afa348c27c80a9044e21b43e987db23e620bc917849f23ed13e60218d7d29ca183423291f7105213e48f99325095648ba05cc00b001202e406580ef1b02364402a89511b22065c05280a308fa28fc227867b1bd92546a7292968d7700348bd411590da47d491740b98016065408a81b912a202e45018df10c121aec51593350bca21ec43f885506464d0c03a807909b2013402881591a0e05341878da502ea4a9c66f4a2b801206540cb8dc507ae010c014888f009a5052501c009032e0154306921300ea1e8419191bb10fe123c515881d1baa280c23e886d145b089c055481d8c1a2072515c60d0086375440ec5e527dd02e60dc8009032a065c000802b000600cc018802f14061aec447881d12fe019401483d724d2336c12594a901723762447c56f0aca15742b5819726c6223c6e24a03832e37544478d3c92ff065c659888f1949254608a800b0012065c6c08d910c1a033c501845d80562542067cd81037201940678195032e) (ReplayFast.packedGroup 6 0x109c00580d70922484c30892c91b21033e005845d04d212542248d7d00660024053807d1b02109c02a837706da498c647861500ea1e7c35691f323a235340678cab25fe364436486ab0aa61ca2067c07d1b02109c30a88811b221844067461581962272134c00b08ba11246be803300fa36042138d990c2a16ec3dc8d91147e484c06582688f7301f46c08009084e117400584491afa00cc2dd87b91b32185424a864b0d9222f490984910d5609e465548bd8196035c655827924b91ee66cc8d4d10ee23da2ddcd990b76035c655806500c6353443b8cfe8b77366430a805500ea484c3cf849123e632ac03188da892b002c22e84491afa00cc004807d1b02109c02a85f30ade0ddc1b2855d000a039463d8481003a006c03a930108d61e843cf8d9110aa1ab4325861b260647dc2ee824f0bda080c0ff8d951af23534370807b1b311176004807d1b02109c0058d85089a117463d941701d2364222ec3d70012029c03e8d81084e015400585f3032e117423e80ab248a089c12580cb1a4601d460387a10f3e36648dd91f30c3a47bc2dc85ef279a484c6ca8cff147e1b846c891cb0c96489c102425780fa360405cc42703c101f612b84190172019c65583d9014e288c6a68053001600240458d91092a039463d807d18e9125696f84331af9095e05c806719560f640538a231a9a014c005800904ae3614223808b1b22501c63d845d2811095e05c806719560db41ec80a714460ddc13e8d4d00a6002c30f8009092a31eca038256892b02e40358cff02d60db41ec80a714460ddc033827d1a9a014c005861f0012117403b879f0d5a320412bd2d71b2102e61ec80a714463534029800b001206540cb80050052117496f81b71afa348c2f884330172361412b8cff02d601dc3d08855237650748f7841588ca28b212bc1b7040a36142b2855d0ad64fc40c185051aca16bc2d389c6817335341b68373082a4c742238d99064a33fc1818990814f00340028043014e35f4219800d000a00fc0538cd70082348c0218d7d0056002c05c8d8104ae08046bc93d716d63614028931d19fd095e05380b91b02003400280431afa010469185f1007e335c015800b0012353402980bf1b225024655917b019601d43d081e110aa111c9da8d84817f187c96440b9801a001401f80a719ae010469180431afa00ac004800b00aa2dac6bc820101d235346c88037117a32aa053c00d000a010401f80430056002c05c85bb13b6095c5158201014e01543dc80bf02ea125403b8b6b0f3e47cc71844959baa32cc06a93f2817f0034002803f005633b405f8ca10c2212523dccdb5195e18443dc4b6b935a05d494287da814f371466f8d2d196e36942f880d5014d2d763d0879f237647cc91785b90c2247bc69e4a2b801a001402180b904ae28ac575c44d03c128ae00580b90b76276c12b800d000a010401f819722f6032404e809f145619040f04a3d891e391a515c621001217cc34386890ba6190c0f5820106ca0dcc17492371456065451e8159029a479251ec7870a822e5c52783bb23263692515c19506ca15743b38dc10e2214fc0ab91e7149d276e00585bb0c42226696480088b7716ec05c8009001603a40068005008635546ac8421005635a401b861119521ee606a84948b7702e4004800b04ae03a42dd478b8c3247722ddc1df0056003401b85bb196e4ef466045bb80a6035403a879f0d5a47cc43293551be1095e00680050086046e21984271b8902e60068005001602e495c80530c3e010401f80430056004c0068015001217cc8e0811b04ae3344077807512e61e843cf822710aa1ab4a0e886508ca4c0c67642578086470402980410056002499587a10f3e2154356886501de095c9da91f71a6238242328973044e4c0a12bc041001216e42f881e71a7a096496b419f8be60d941b986e10e221c9419e82e882374704029800919b634a46e4825701de4cec98a89d90f3e37546ec86ad0c9617743708ddd0c2e2264a718cb2817303bc005800d000a010405c811b0b76010c01587b90402276c0bb80790f4221548dd819f1b424fe4693419f801a0014021803f00820d941b982e90ad61574282802b001228ac69481c1033e35042328d490d9e1d7c3c54a2b801226b49ff9399044e37646f08a038d9e4a4a4edcdc91a6236a42f880a6935b17c49f247d9823e04644ed47b98016003400280b90236078401f85bb19c61ee41008cd88f7300340028041007e33440218cdb0be200ac0058009030201e43d087a310aa46ec3fd941d23de11941139303001a001401f8ced0d7a0ddc1b687b90506328413184930c822e8a3dcc1970192096498445bb801a4ae208dc0b9001600340028041007e010c0158d5519a6347c2f880ef25d21e8442a93d31aba111c0f040b9801a4c7c005c009001602e420c88331686046a12bc15902ba367208dc0b90016002420c88330866373205cc00b0172362408d8dcd006616ec6b087d91bd2095c075861900a601d43dc8c9f0f3d095e05c85bb1ac2014c0058d8902363734019800901de095c03a8d350f4217fc12581dd10aa083417082e319ca070470e47d9817216ec6b080530016362408d8dcd006600240cb87d9001a019c0778257197601d469a87a10f3e092c42a86ad01564abc232936e8fb30f6405c800b032a065c3ec8d3512a3)))) (q (q (ReplayFast.packedGroup 6 0x4e643ed882f2686070426c943b1865029e10080030892312c00481ff187610642f98c47014e31ac3af80b710621e5405a89ad044e30cc27f8a02816f00f42f8941d2686119426c9290814f311c633873118c5023e00485f3011e51f404780090be6478c0018c430006002405381c6816b00f42f891ee814f20cc01a408f80121b3c0018c6a806b313c62f8c4b187e106c9de400b8cf60292001c00906ee06541b2836d06e6065c00580a7006a000c20c808f1692033c0dc8621028202d40cd86cf02360f5c41992b100520394032828301ee02dc0ff820104c60ba41e28caf12ae4dca0cdc0090006002c067862108324b820a0c41914cd033e004800b000610640458003011e2d240a08035016a09840048003011e02d41bb836d04fe106401a800b023620cc958800501ca013405b80f700c6066c3f38323019e00b40178c70833721940a0c4271ab1033e2138cdf29be341a05bc0c51346285a05ac4271be1023e0018419001601f630f889080f70c0c5c34003800600d4053800b032a0d940cb807d016a03bc03d81b903fe34b4018845d1be21af40478dc5016e01340278029196e032410092371b4a07841dd86411341023e0dc8009032a065c1eb847d005202ac0268065044e01d465b87a304c650ba03dc035000602d4077807d014e002400581971ab2014c06781bf0496223c10180ab0066369423280750f421e7c42a86ad07c647dc03d84d90bda023a067c0b500063564029803501de00240058d2d006201d43cf86ad019d02de01880750f4221540cb8973082a507205ac07d006a029c0058009032a15942ae819707b2288c96f8141005202d48bd80cb04ba02dc0f084470336372205bc3d91446065c0ca8029036e02dc01980750f421e8c42a87fb29c62dbc2dc825923ee1194055822705360be624e891e816f02dc6aa425d8aca1574029805119f64c746ae819b8b5e169c49940b587b2029c51180b500a6013c65440b586da0f640538a2306ee09f401a8197032a050401481b7191e01f4005800925be187c96280b4816f065c68f80b7082a25ca0a0c07d0016002496f83d9014e288c01a837706da065c026806b00ce03bc13e814129da02d412582030156119412e803300ea1e843cf88550d5a0f8c8fb819b09b216e450181e71ae909766818d551baa36843099222833700cc8fb85b90bda079c6b641418c3e4b5a05ac0ef016a065c69e8dd5006225cc03a82270f4202ac42a941e816b065c35e80b5044e02ac23280b710ca1f8c3f388470646130c03a8493006632ca05bcd1f1aaa00c44a3941c816b233c68f89731aa901f601a80a70012002c2f9837706da0014072801d00fa02d4511806727ee02dc13e80f724524c0ca769235142e25d463740b5806a000c00280e5009a00240058c85005a01d43cf86ad016a01946ac80cf90ca03a46f840b581ca0ddc1b68cb701ee02d46f889a305064e7205bc0a7006a0014072807d009a0074004800b0be60ddc1b68a2300d6019c9fb827d01ee39ec10180cf18f231cc63780b718f9033e0678d5508d627d2067c19b019e340c0a08ca283373684657814188d62852067c36d06e60c9c17c80b7063632cc2358a2480fb47c42328005003a039401a80a70012002c1bb836d019e01f4511806704fa03dc5098a9729d901f6002804d01ca000c01a800b00123214045802d00ea1e7c3d186ad108e01f2067d1f108ca001402680e5000600d40058009088a321401680750f3e1e8c356884701d201f60268df10d7a21942618d5900ca268a001c0a70016065403e802d005e000c73d8db918e24ac41018c8918fa050409c82e7019d0506005800300fa00b40178c711cf64ac46448db9040631f428080cf8e7a325a001c0090016029c03e802f006200cc00180350be6033c6948cd101de20cc224847d1a62100c26c85011a8205044bf92a909224bcc68f8d3d0c424b220a0c055032a05f42d380790f3e1e948f9885f254a14e46a2873d0a26349c67b80630626055a067c0090016029c03e802f006601542028035032a065c0db824b03fe080c05580a308fa032c66d8d551b42186495492231966340c031802903c205ec226818511c501f622e807d00aa101401a80a70016033c0ff814101de01d43cf91f31c62268c02a80750f422154004819724262d7430882270156119423e941d1ba9050602a819700ca498c92180c9019601d43cf91f30336484c30881408337015406580750f3e47cc931848f028306540a08e3b10ea344c0f581568283188439140cf811201541e8837706da09fc06785a5015e00dc0628063019601d490987a10f3e1e8c35691f30fa2103c247848d1ad2344c0d984672566058c28b825d04b60bf40a0819b0f1d1696067840501de268c909445d8016186c44c4269a34e002212bc01d246501f6004800b01d201f205ac61b0c961b241bb836d23d6186c364864b23d2001203ec05501ca01d43cf91f30d5a00d400580b500fa095c2dc8611192616940ff8e3084af15bc2b2855d0ad6484c24784911985033e30886191ad101f62028e2d29da119a01ac257014e01f46c08427001611742248d7d006600d430e85bb25c900d6005845d089235f4019807d1b02109c1bb836d019e09a465580651a9a186444c8d9104fe28fc01a80c4892b47dc8c191ee84d300cc004807d1b02) (q (ReplayFast.packedGroup 6 0x31c2133c3a9222a20241338812969304445a44c89808649b2642c697075a446c27044ed8b0213b2640c4690b4931f61d6826f8d2e09ba276c1190a6a13b263dc58f08fd31d663a823698f318dc3694c75837e314a639c14b295531c61d4912098df173c2ea86a68da31de433c86d097cf1c6c5f34871875621c2633c2ab0635002e005824e98c722b488a84de98bf1c2c1754c578c72177217bc2a10f59099617b826498a704441744c478c3a1c92621c4d70ae130fe1d6945498371a7c60d426587520bec13293c69877135ca634c378b3a1382619c529227530be110825098570e1c3ac426784ce1dba603c1cd04a52e1e33d8252970b0e74a234b7582520ba21e6c67707992dbe33d825096d7167c9184b5d808614125adc06303192d260df8154968706f45014aeb8aaa51c217fc2ff04d92a761b4942c84cf0d6c1338304952f19041314a678b1e25424a3c641128d28fe1f58482945b0e945674a2b8c960942512c10702a9288e1978af493470dc41b18377134528561b8836305d5284e32d8b7294070ab401449db8b1e0fac454850293b3518413f49c7889e4cb422949ad8aba15bc09084849347454c9d2837c93430e8c57a497f874a25fa4c8c1cd041125fe1d18b8a92eb17148b449738086100a4abc01f02a5255637285dc92a30fac23f42d385a60df24a3c1eb0419247e268850291ef190436948db8fde08f245ec39b039a440a454c56708fd2276111845091330874128488f8d461a942ee488187264e8243ac03913b120d620d935e8fc700c4896419f883e067a3edc0dd12a91ee63078b5a87eb10ac1fa47a58856301a2b9c3890ae51e8e2c694728f17109494b472b8c1a4fba270c3ad28f511762cb845c814f17bc053409589c2025236dc0551709185605e80fa8483167c12045bb805e537a2d3c39b287d137e1d584de8b4b00f4a0e446780c2119a0e0c437257d00ee01d81c085b7011c9c0405f80be21d212ec5ff04b9066e16d819a8237180408d456b873244fa2a9c04924e1145e8de8833049d14061ce812d0e120bb227cc1eb24c9137e2ce8f90898707bc352916e85ff44543b782ff102512561b5848d86be094223cc28f23f511ce3bc918e88bb149489d44518766154a20ac37106c210460e6825087cf09fc141808127e90f161c390f08537019492a42698d020f32131c1cd041d0976020824b03b9071e23984790ae1067e01985e50c1a067c03b87a10f3e21548f993430a4e1caa0cfc60d0066179429a852f106a4d0a0cdc10526a5050602993568237011c9cf40bf832a065c4a840a785920722047c3e703cd013603181568057018c064400380120ddc1b68003009a30bc04780a7189e187c015827d017e124c96b8c5e817f000c1b6804d06ee00ac13e8c43185e30fc12f8ac8805700ac0018c53011e071c00480a7189e4b7c625842f07b202fa053c003009a30bc0158c531886071c0ca81970922108c9548c3f0372029c62583d7008600a40348c370a262c9a053cc53084610141ef8aea811f000c0268c2f0056314c62181c70012315c362843b011e313c229849100b61834419922f271e312a047c02b0006314c62b843b18861b140268c2f01ba071c004819707b2023c5118c3f04be485c99c8c4b0fc611f43fd80ab044e0a6a047cc5318ae10ec62181c7001a010c6258455242e3742026c003011e019c627802b18a6018c61b8065187e18640268c430012108c9de93cd10ee317c41e8c6709c6188c233825908a231aa047c02b0006314c0e380090aca15742d785a7014e312c21781e1089a023c22a40bf944607fc100803f1876311c9eb8c32811f0f646298c4b085e07842d38195032e19040478c4b18a6310c0e3855d0ad600fc05f8c330a0a317c26f86bd184102de1a68204814f06540cb83d70086023e4998028811717c405b407b8be200f405340379aa224ca01ac0a10d0500ae01a83d9000600240e38c4300f61064223844318ae312c36285e5006e288c015803f008230cc61d80a718c617ec045808f10f64cd431a8c5f0c16192c91386e118cd023e42a91bb23c202d423282270151022e004800300f6106401a84431896111c62b85e507b200dc511802b038e00fc61980411876029c63185fb00da06e462186c5032a51e404f808b18be182499a935b10f613648dd81c905721a34388875f0ba61b5c65f408b800600d403d803700da1b6a01bc4431896111c62b8c43083230fc90b8c2f00ce4e44033803680f700d4001808f18ae50340018009006a023c62b931d186e310c1ec837706da0dcc617808b18be0a0c2498263236a10440368c67064a01ec61f408f83c2000c0e3800910662d0a01ac0030012023c01a81c7106622a40f04115884a078201ac0350006315a067c0610f1502de01e8494811f00d40018009032e071c227808f008611f427c40a783820b249ea408f98ae313c30681b9083200240ca8197089e0f5c2fe804308fa00a420180ab009a019427e8227049630bc6198c3b092200e408a4035800600245ba8003011e112462180a7006a186c13440a78006023c2248c4b189e310c0e38419001217cc0cb81b90c4207fc1008c47014e02dc370938518be1af424789bf0bba033c385819f0cda19bc96a40cf8a7e13fc54e93b31866057c61b40b7988e30ec01e85f1032a0d941b982eb18c6) (ReplayFast.packedGroup 6 0x4a2e6f58dcf08423162942c5e50bc6376a5b0c4690bd22d842645231873248c2789c23123dd29161188f1294674a14522866114654a1632e865b146949c630d86270411023e307808ea4db19ec36a5269806617a49a15263807217bc0e5525d8d7a233a92ad255087a109c86452559de2108c773524d806201d2922c05300e948b630c922ca30700f48c1523fa2ba18c291ac5670ab2140a919c0a104a5460e8c183e88b5b162c94e85ac9f4b101c7d252318ef61d9a6acc2a31ab148a6155833f281d30ae8fc8c2aa4470e5c9d85221852a0ef290ec3990ef20f32489c33312211c1633694108cfb19f4382876a9037084c40d84e08dfb4f2c37e8912a4331c6c2905217868a251a0cfc055033d1f6e02d87da87eb00c41fa4d27868a349a908c5991ae92dae1d68b6a814f00e40534cb986ee000c32b836504a90f9e65c83e6a41b1674a44506f875641ba57dc3ab15f5480e1d394369afb06546be51ff834e238a8f4d1e9015547d676684311dd147c617592e705d147a600f8132a3cb0d7c18f51e389be2ba20ecc1ad1215012e0ec804aa3bf005c00680aaa3bb06b44874e5981da036c72c51d1802e003405151cb8c5a17728e1c04307fd25ce23e8972a337465c766919b1dd147061ce876aa3730da41af82eaa36f041c09951a5836e46928d6c1f90e454106269904089ef0abc27b517b84c245ea8cbd197214e108486051a5837609428cdc41f1db5465e216843921311e4632b800287f746f41fd87910c0205528c9c6392345463e2fa85f905d545ee309920ca2d317dc2005163a8920baa89fc5a30b6e069c4eb513b8a5614c45975139873a52f43b54e4f81da039c0788e4ea26b164c23f4c43855a0dd41578c42a23704b46de4f41836e3d0266dccdb0155440e04f8028a0830ab49c34f91867e449a716c5c90bae1a2a381c1ad1c5913de38186ea89e313dc2784f418372081278bc0ab01f939ee0d68afc9c9706b40d38a4e9c7717f41fd49738bfa25ca025c12900950b7604989f485a70b74169428d851a38ea723c06300ca319a721c1ab035a27c2501d15314060df271dcaad15860a244f84c5f8b9a17043854293836e06f414947b5839a1ed2149c5db0b92317a146c293154e0a344f44293850e0a4c4f54e379e2e08d47f64e3187460c12716c52b16053896234808a9c3b165c28d4957802e255a488c3a7224651523f6c9110fda138265bccb7118533a637b8ce89c3314647cf4cc199822bd270ac5f322ed308e301870c97972f2c6118bd297971bdc5e54e0f86820d1c15b4e098bfe07726d2c55303ba17fc23f404d9b4a0132660ccc114b53806007800d018125568a089550ae137e61a581d3040922ae1c58581115537c6393907c9b933724a294d278292349a6f6c1a91609330e89184de980b37b460281a9198530166f681a9180937b61e5834d0b6d37a693a823a9a630d0c1e54ac5868e2b123e5c7cb1a6206825e5c6f51795304632d8c109bcb0e041674827827a209a6eecbc506522f8a6eccb8306522e2a6eac25d041d37461c3875a9b9b11a46044dc9871a35926e2c6292405170e2e085c29b830d345854c1384260e243d64c118dee1d5a161c5cd253108e68c487ad058608e25bfd1770c964932509ca1318262e0432e8c2894272dfc32c8a1296ff30445bf4269873e09a26dec53f032536e61cf837c9b6b07441294dad8c021c4262bc63d18ad36a6127864b0bfe1a0a6d2c01f0032030a6d0c32b060d11d62c7857108ea142a611c6fb18453676371870c9a6b367469a8bb69b3b0ccc1968bda9b2b0acc18e4d9185460b326c2c1eb1b030ecc8b7477587561dd4390813f24a535f63a782b506f935e600f8011014935d62ce859f182d35c63bf943c9adb0ebca4847758b3a1dd26b4cbe31acb0a8c1334d61a2c64f2a676c1b70372081a2e1c5c30d61306e08f8cec9757306c5d58d5d8d2a2e8260dc6971835356609f87929aab0ac418f4d51872e0f22133c71d04cd1d8e33b87629a9b190436c46f18de21be42df4d49823e1bec1674d458c3e17726a0c64107d614fc22a4d038dda340a69ec4cd09d134d61978bb09a630b1415e93ad046d1f2e1c487ca84171b8495e872483e707cc10542c1858208da694c27f068a0dc427c4d27856213e2691c4d309a20ada68fc34107951f2e3e287cb10261fbc1ad4d1ba08217ec81e48a391660cd4451435b86b60aec11b479387561c8492984de8227044c08e87928bf717ec7254d1385620df2685c14928b9341e45691469a0706fc1664cffa28e4574a2a4ca19942451a67dc2a3117e2304401880d0f2e0b3c18381610e8933de2fa870c99db45fc1674ce98b0e513a672c02100260292671cc930f0d336e020803f05d12f9e38e8be699b30ec42394cd7874e4462669c38304713346320820e999b0a0c13f80652485332e011801501452dd60e98b74998f0e7438485910ed5169620c85a4998b0e5491b4c118cc23042661c4ab17ed330609f8b368e53174c2e58728997f0fac8cb4cbb8bf61a1265cc1bb037209fa65bc8970d8d32ce93a823e995f17fc34247758e421dd2655c751258132a61389264994b163c1f585029947172c3424ca1915a167c7a04c9f8dc245a43854c9b9056146a64bc8ad21e1324e2c986770ed51fce2ff917685ff0eb43f982fe991f018c0a64c8b917e))) (q (ReplayFast.packedGroup 6 0xcf494a825d1929218e3a8874d00fe32743dcc24b195d14d63a886a7254e38f226ec05319de365c3978cbd254e366a22dc96b04b6014c17d929919de116c65e8d9688b70bec4b581410fce0c8c356887904b610b4677805317762f744b5845b12d60bec68e85e30e55116e39585e319320974717425b82821ab443c87e706461f8442a896b0c1e0bec3a7874d04b6137468692990c0a0f5c3a8856d06f6158c2ad81b708b6178c6fb8e0d1b8a1ccc72244dd99de13746bf8d870382365a26ed28500a6183c3dc803308724d0c9799325266a2f7429a86b31c16379c26e8e068f73376c39c8dca8c93179421c92ce84b7050435688790fce0c8c4b5860f05f633bc12d92990c92116a377c72f00fd192602985e10bc6365c6fb8e2f087e2eec22188331931116e21f86350d8a4aaa12dc2fb19de050435688790fce0c8c3f0885512d64a1421f860f0c6a096c3628d7e84b7183c31a80530066067425b8074828325ac21f82fb0e9e1d3468682fb12d61ee46b1825b10fe0c8c5c4805305f625ac3dc8d6310fe0c8c5dd887910ca4ce430781e905ea050412c8dd7196a320c040845b2512341403186491b8e4b8c06592cd00ea00bc66e46498ea24aba22dcdd70ea24a8c6ef425ba50a014c432860f03d20bd40a0825917ba18d435986490e5e1bbc01983cf02820a4412d805310ca183c0f481b3248a1e841918855033a116c96746ef8e9e377c8b08dd68c93031c71c445b8dde218c22d86491915358e307805303d20bd46778d970e5e1c9c6cd4cef8e9e1d3468647b992d60bec3a8856d0e9e0dec2b1855b0e9a06dc1eb86050f72358c6e28d9b0e5e33ba6b1d29900a61d3c3a68d83197a33be6868d96997b178c3978d9b0c461e2c6c947b980a625ac30782fb10ca1ee436280ef197a0b8c1708e3919de178c0178cc98c6a4c9c9224cbd80a6219430781e905ea32f43938e3c997b014c432874f0e9a1cbc65e47b992d64ce494c814104b2183c02981e905f61d3c3a686231ac644245dd87b919922f743978d1d233e09746118c98a33f1d3c3a68c231c5d347630287510e9a0b8c0e68e2f193211f43454cc992d60bec307805303d24ce494c86231ac6050412c91090f7221e48f992b88f73014c5dd82f51992327436280ef00ea01e4017815919e20b8412e807f0f7221e48f9922d027e3474031919ea213183c3a7874d0f3e0c8c8f9887f245a031c35986350e3e178c6868e449ac74a6431186250e9e1d346fd872f1bee34361718c22997b308c71c4bdd8d821ee25c4c03312f125ae4b582fb040631646b180531b1603bc5c48e1b10ca1af43f388cf0646089c03a8033005e373c67382e10aa52e2617d820312d6358c5c493830406362c65e9299254e2f747114cbd840637ac6c58c5901de06dc2e786231c4621dc6868bdd009244b4031802d005e323492c8ce697bb37ac62c80ef1b9e00cc8964b899ac6362c3a8837906de09f465e86b1255218946f5496b85f6080c62c896b0866373a4b5c2fb040631644b584271bd525ae94c82fb0406358c62c8d8b12d618942a98e1b05c203ac673802f02de4c524bcc0eb248925ae113929900a6362c3128e1b12d632341258e1712df1adc07788ce92d74a643128e1b044e014c6c580e124b91c560ac925e85f7083438a896f06de0dd417d86390c3a18ec30d831d12d64b844bc8bdd13271c6c72649798e3a39324b5c37506de0c740db85f91a8a109c9788dfa85f706dc2fc8d450e2a25bc3a8874f2532177417d8dc7006610cc6c1874f0e46356c0298dfb24721f9c191932a85f70dbc1ba896b00661084953831d12f20dd41b7831d05f62e24320871d13252e269708d7685f70bec38d8b8892f30de41b78d9b1ae61864884864118de09fc71e8261019e1a544bc51098c86264c19891091c9a09843668e3c97134a7c916496b8e9e25ac3918dde92d7355c30c92390fce20ec02a871b084e103a38ad2ff12de06dc62c85f912d64a6438a8c4c92d73104622837906de0dd430e861b063a31a413f8b8918c11c566a287510e9e177438a92a718d11c566228c410ea20dbc1ba871505f60c74985899312d6190497b530b883631426a2c7510e9e0f646a252fb8c0a1d3c3a692faa6031cec63247bb80921eea6dbc73518d136ae3a6872f1b5636ec27d8c5e92df25bc6d1929925fe36bc31c8d53a5c2370a4b7c20d18924c046d384211aa60de41b781b70bf235ec4b786390c76186c13f8db704c2033c984c695173525be6bd8d530ea20de43a7836f0bba4c2413f8db704c2033c4b786950c8225e2984cc6f0d9a370a4b5c37906de1a3c130827f0e3a25aa980c7510e9e06dc1ec92ff1b5e17e46a252ff8c5e0832701c7310e6e387c70192fb89f61c2a97bc6a718c14bce21c93fca5e30de41b7827f1b06356c6f98b8985f6098438d8b88a5d3378c2108c6c93331c6c4cc52e186ce0dbc3a692df87861e02623c74f188d4b5696a8da6a5af13fc38552d58e7637da965c53d2593390c6f689fca58b392c52d81a516094b066e187351c994afe21284311b8d4ae6390922ca56f1cd46fd47558dda195c3aa52af8c4a1ac26d5c7350e6636aa955c6b91b0618946c952a78e9e1c8a952c5c10e454a8e31186b0a5331d443a781b707ae18142ee52978e6a377a94ace2b266a374a948ca930e7638ba067c261019d) (q (ReplayFast.packedGroup 6 0x112a431c86303c1254e4a989b50cc2257a4a9c6590cb6254a225c86307b20f5c22581e08f7b1ef48274235a0a63fac11a8f149747411c1dd907e973b123c3238864971308c405a48658c222192549c7d7137f0694a7049b1a3fe24da4b7c22f1e4911068cb842b088210dc84d4429883a10a4767486390c625ba4c7c9cb0df6263a4d2c4e50592260a21ac4351db925be1ec83d712de3b3420d8eda92df0f641eb8427086642624b5c58b297d22c638d807e912716a42d5857090cb0184130889310c922162e785c70c85218e21e83d907ae10bc2118eca907744545b5482d87b20f5ca73481d8b5616a48a047dd8dea26c23e1c25701851ef682f85191f551cb621f85e5006647dc90d872c8f73192c32782828e5f17042e586868e5b013c06b93fa8e2b015401887c28cc7179c31a41c58bd622148dd8663038a1d4c15c870c8c931c24914462b8a5a14cc597460b8bd63c4a302c5890b5d178e1e583c307321dfa29ac5e70e55143601e934289bb1634918445b9b861cfc71341d783ae47da206c60f01de1b1466442fb8d6a4baa0ebd21b248907563a8923a83a726fc35e8d8e80b7016c2489358833f1d3c31588b0833b1a7c34b8c0a81c331446f98d831bde0356029896e80bf16dc89f89fc80931af4130848f174500ee024803b08324a3c01d805f009207fc628843f1bd500ee02f804903fa07fc0db803b0c06067c6d38deb01aa371c94c862b256d03560db80490076180c0cf805f01c237bc0ff8deb1b061b1406a80ef03fa369c3a8874d07be113c0ce846508d61a2c1258c86833b179401991f7105a20c442387a9099201e42d18159030205d46f3850d19c1038602481ff00be06dc01d8603033e37ac6c186c50ea215b43a7855b0cae038423f844f1b8e11a44d28c09244e1b4a070c0d50092017c0db803b0c06067c6c180ef03fe37ac0fe8da72532181c549887f06461ef403c8d0902b206040ba8de719c213ec3ee403b8092464401d865701c2035402f804903fa07fc6d38deb1b064a4407781d48077017c02481fd036e067401d860503a5075643f8323173900ee0ce80e101aa01240fe82fb0bfe075c0ea8db31ba6363c717929101de21ec43f88550646192401d87bd00f2136467587151a210bee0ce805f009207f40db81d3a5aa067e3a8874f07b2472a0cec05f009207fc3a8874f036e37ac70b83d90c5a17fc2ee40e1809207fc0fe805f0c0e067430580e108b50676a218dea81c31c641708e230e7636fa06ac05f009207f40ff87510e9e06dc62c8c4918a20f64316819d0bb9017e02f80e1189a035402481ff18b218340fe8c490e9e1d340cf873b18ca31b4611870b05ce4b8426c8c350d664d6a0cfc04903fe017c62c81fd1892067630193008283189c3a884910d6209e461840e1809207fc02f8c5903fa312494c862b1b6d035602481ff00be3164202920880bf109c02481ff03fa017c6d780d50c06050206ac04903fe07f402f8daf00aa03546e780e10283387c39882e11c450386019804903fe07f46d787510e9e1d34611870b039a0b9c26c8ce702ea01dc3d0885524d20f8c70b84650d15035602481ff03fa36bc3a7874d253218ac7018e2280bf012402f92990c56035439d873f0e6a384497d8e4481ab012402f92990c5607f46d58dbe80bf10b43068055009207f40cf805f1af6368c6dd82fb03a6073406a814126490356019887b10fe2154191819d00ea119406580e101aa31fc92d8cb080bf067c024805f081a1cd422dc2e11c89103602a80490e9e1d3430182fb05ce103497987a110aa1c2c26c8648881b05d40b48ccf27661cd467842fb8e9e1d34611405f833e376c02f8159030205d40b48dcb19ba341427f87dc80bf067c6ed8d7f085a183402a805f107a20ec3d4887f00ee4c8c549802f1906374c66e82e704b9017e024842d00be341494b874f0c560c64396405f8e9e017c9978dde833f01240fe819f0e76368a0cfc04903fa10b402a8033033e21fc19180750e7603ac6bd42e18e9e4cba0cfc60d264a1cec0a0c6b31aa5012617d896b0282353c0248d57081a356c40e887b10aa05044b58c410092355c21c82fb081a356c0cf8d5f19de35bc01d8cd5008a192426c818905c204dc0818cfd00aa21fc191816325e510366778d6f06f61cbc6b9437b8e9e116a024c14105f625ac0248d5b0ac60f5c0db86050ab61d442b6837b1b8a35cc677872f1add012694c80490282310417d8d4f12d6080c2028055081a357c22986c501de4ddc2478d6b0c461ccc6b9440d99de35bc2f1842d00aa4a64024878b0e5603bc6b5887910fe188c8f983231ae6017c03a807919fa00bc0ac8cd505c213f492f425b84ba03f20a0c25b10f21ab417d814112d633bc632872f18d21c9c17a831324f630e212dc2fb028231144b5860f0ea215b41bd85630ab606dc12d8c4d07ae18143628cef18ca178c397863518d23714904425b85f60504622896b0c1e096c632874f0e5e31a4636840d083e314422dc6290e4510363a7874d264a4cd43598c610f020d048b0425b99de0bea0a0c2fb19de25ac0a086ad10f2096c21682fb08b613745ee87e70646014c5dd860f0ea21d3494286350d6610343978c990f7238ba206c96b02821ab443c825b085a183c31a86b300a60bec22d84dd081a2f743f38323177614d443187270c46) (ReplayFast.packedGroup 6 0xba22ecc22f11350f761ee8ab88bab005404c91028b9f47b4732815b1cfd171e4b98dad0ed5143600a85ff025d02fe00a80bf00091396008927e896b1b846ca430b83260c2c0c6444b9cf62c7a1eec1ad15590dfe0d38a4686db1c6c901401587ba00540f0893d0946248a00ac92f096a24dc2e785d90e4600541d3871b28aa22fc457892308960db429e801506fe1ddc49444b5835a00521eec0151b1a0f741b64015802a243a1eec54108950f6637a857f24190f5e2ad85630b650db600a88f284bf0e4c0d041d38b32138209bc3b122dd008e812826b20e900761cb93c0802b04dc00a83972782005409b83972762074c00e80230192248c2e785d90e4a218c47e89090d3e1c747a141d3803a173c8d185d90e4a218c47e890912461c7434f907504be40da061c71b21d1009e1d6881a802b030c4168137002a21cc3bf8137004e03ec00e802307324f040644027804e30c441680c2826f00544d840c3802a24dc0f084a11245009e00a89370186009c46b84b5135d030e63d80fc804f126c25488d4802b218c2ea85c707b2112c00a877d0ef616ac2d480270d0a25ac4a98009228237bc715848f03a5009e0138397089600542d485ab0efa030c32b8003228204dc2258541119904de2e785c707b20f5c3218c4903c1030e63f896b18b602548a04027872e112c00a85a90b561dec3be85d50b8e31fc0508683012a20741b68027078502561bc8c6a804f00541df877d0ef617542e3844b0b5616a463f80a10d06218c1ec83d7139e30d48b7881d040202544054015803a008c0618015287a26d200ac0270b1a16242e385d90e16218c1ec858b0baa00541eb80230d1602ac36a895321ae3ca487e90bb2202123c23587dd1385030e013858b00460054052858d0b12171c2ec870b10c615542ea80c30d1604dc36a891c8187173c00e85d900460e5ca1e83c901860ebc785872511ae234c38e837e826f218c2ea85c70d161b544a981372201009e1ee8999004e173c2ec872326ce23621eec0270732526a1edc425087e3b2a013c92311ba173c2ec80270e460f6c4cc837e87b70d0c941437f90c60f64883848f21b5009e471886311ba112c29185d50b9e171c013801d002a0f6c2ec83d700460324a1e90330daa0f2c345837f072a195c193848102620f74386872301122344272858103421f3c45c850d12c63e62286ca950a1923461ca844b0a462344272c9cb138a13943ce48e381f6233647181a31199237648185d50b8e005401189430d06237405589531e5206647c948dd8b9e17643918397287a0f241d788dc928724f42ea85c707b60f5c4b584810d0a028446684ab124524762e785d90e4617542e3868512d6254c03f8d311331240e2258027002a0f2c0c48219026123764cc88d9803a173c8d180230192218c1ec910721b63d1469c9038914f45743b44863920624dc2258c6f07ae229c4b586cb0d922364479886318de229c481893712d61b2c1eb86c9089623662a08c6503c1218e4818937114e31bc431896b0d96173c2ea86b120660e54013801502620f74225882d0a8d0f762e385d90e1a0f72468c11911c5229e4a18c6f120624dc48e877d0896148c2ea85cf002a008c3589033287a0f2c1ca80ab064e03f400e802301823c2c46c88dd114e23424a1cc6f120624dc48e877d0baa173c1cc89b8923b240c49b844b11e6150448e4929870a24a4878894298ff0074002914106ce0de401d824e923b07844918499123931ee00a80230155240e481849b1245240e481891c93ab4b5c174433b872a0cea4dcd0330d61107e76c841f1dcd263e2f2803d22f9240e63783db07ae218c4c78c7b090647fc04485a30baa173c3588db122aa250c49489031ac222aa4c7cc6f0d96195c43189430b462a548ee89b1115a0f2c1a19115291a24224b1c4e5131d107e20f8ef892a7254c4ea89630cba26e24ccc71d133131ae01d825098cb52dca5a4c49a57e4a2a61ac03b06f20d9c1284c318baa171c1ed83d71996120424185930d0905d60ba8f4a9847122c40a43dd87ae0f74605c58f0a1530262c086fb22791d961cf86790ec9218e2c9886285ef0bdc45f4bdd8b221de433c93ce977719e444c49cf803a008c4dac0c901f52206109828b110126ae3bc886a934b3a0c20d8e8086770cec9d74987a1aa18c24c1c387228922160888192882b10542d344e58dea221209bc13709ca16244d844e5826e173c1ec8027003a00542ec813309ca3e1c0a78f530e463e7428c892e91e7243c0d288e289cb24a408c89b10b1a1bd44794137889604dc2d989b0826f0f5c09b91411bc20f646fe836506da13940c48c6b078e10846d8854103c113961eb8de107ba33cc28584e51251221637b898285e310840f0413786ea0d9c01d844b026e0bc4442803b1a960f5c6f183dd19ea142c4d248858076352c0c48dc3058e2212178c2f103120baa286c71b139d04de09b84d9004e00541eb8de309ca04cc67a413780760d9c1ba8027002a143409b898302660bc24afc723132514361eb8de30076352c01e85ed07ba142c4af82b9130e10649ea850c930f173c2ec89870e46264c4d5498787b237fc1eb92e892bf009c00a8130910b173c2ec87231326261a09bc03b1a96009c00a82b9059204dc67a486387b60f5ca4f444b910a218c320844a910b0f641eb844d110a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x283432c8a0e895312fc2548b2a87cf10a4765409580760de404a824f0d960f9a45cc017001a029244dc2ab067e0bb2447c40720251c16112870490db0e044894863850e47ea41dc6fb241920b62fa88068917122c2478815117e1db2286c21d233209f48a8850d049d20761ce876683af00cc21981d68c47020401f80148277188c8c5864b0275123610e848d22dd206e03384129017162c2d947e18292052c2ea40ff808625cc20186010ed5020e326808308c5005600a80fe8e33005489c4717802a2d0a37ec01514051bce00a89a287cf00541f3412f802a04ba335c0150cd51a4600a888e8d1700548ce4671802a19c2334c0150cd1198e00a94bc8bbb0054a3c4535802a4902271c01523b104ee00a813a86ff00542ee4029802a00a21bdc43319010dbe2e5846280b7109497e805a863f0c7c79e849121890c7e24784931e750b8606b940a85b7133412bc57f0df907be41d88ac833f067c0f78b510cb22d5a0f7c6610cb62f020cfcbc316b219745ea41418a7a2882024c0490281033e00a8f4118ad01263a680cf00920d9c1b7819f0c7a4b7a0cfc01500761d443a78f410bba1884102419d8be61b3c3424141809200ec10740e180a64932038c37f1571012602480711b16078421f8c4480e3038412b8049019e00ec0ce807103de05048048d371a7630f4697843f16da178439586d310f208248f9805b05c2329a0a0c03b05b648242f38209033e21ec43c91bb23e621b4000803118a21e2c9ac814118c1067e36285350cc61c640cf8dfa85b7385c62c8deb01de17ac213871483df01c412b87510e9a17f441986850d161b2c0f78c59191a37ac3fe8e1a83df005416d86b300761d3c904894f16d219a4104860703de198c5a3887b0d3e46eca258c9485b700ec18f407184ae00ec3a8874d00e217f441986850d661b2c16d831f987a34bc63b87fd1a7d0b6e1178c8d185a321c077897080e300ec16d80ef00e234ec70b8b0f1bdd01c616d80ef00e2010c01d82310d8634dc69785e100aa1e2c9bb831f0922329c10482e18ea2189c13c86b085b700ec61e823118b90676024928f033901c601d82db00e234ea16dc231045e324212bc03b06f20d9c12788330129038602480e11b9e07842198c5883cb1b2c5bf40e181c2071621881e0833b00ec10440e1807634ac2f386c5189a10fc0778031081a25c40708d568093080402440e1a51e371a038c23318ed0126067875106f20dbc02480710c3e277c36691ea80e301c401d837906ce158c1b7855b0e9a095c13f8251038a03846308e0b1c560c7c21e86c3129e0b845b640e1807606746998d5f18aa0384703419d80761af40ce8c41187a31741308231169a2514170419d807610f4077819d1ace34ec130861300a6500c926419d8d7a15b42ad81e51a8a17dc31e847f1b9a06720f2c03b129e25b411882611a41071601d8d871a9e34946c98c45087a00c4a04940d195901c601d837906de0dec98e827f00e2353c6928d9b1a02311401880ed03c901c61ba836f263a0c943a786f309c635ac67e8c410d7a03c40f080510062058c21980711aae1e842fb92d105b646ec3678cd51ace029c3238231038a35ba271c69109c638f463480f100622812348d31d1a2a30e407881e1006210cc98a8d0502de17dc16d8cce89c706c42718c6101de00c40f244e38c2e017418181e909c609844b489671a8a1c5c2ef863d0b7e1a445c646f386ea0dbc192803b1a7e34846a38cf904c21af41818967171a0b8631e8d4483ab08c44a5419d8076355c6e98c4d1a56375c070c23101a90126067801501c200ec3a883790e9e0d9c1b780490d661b3436786390c7a09fc12885dd033a109c4d3894f12da1a7c18f8d92833b31046228c61173a3172024c0e105c20de41b781d504fe06742138c41188a0124630419d86f20dbc13f803b033a34fc6308d6b1c7a00c4076912c88b7116c34f86951751116e5cf8697183106760ce930917310c7e01d8d3f046238aa12bc6cf1c5103866ad87510e9a31446c1805301da03842f986cf26ea1a146f9822724b903866c1803b1a5e1d446f7823101c21b3491d40cf84ae37fc067842718d90b863a7881c819f0c7c0678d7705c2264a067c6f31c4e0c7c0678e410c361d3c4af40cf802a1a3c0ef86f31c4e095c6ff875106f21d3c1b78d9f04fe0984067896d0d2a315c5cd431f8de6389c12b8dff063e00ec6a582011aee31b46cf922d006220f43d4897884af1d443a7845b0de6389c30f82568de7078421f8c6c88b707846f1843318d9095e2fb825723610c7e18f83f59b860fd46238e4d0e621cdc724881b1c250fd66e1803b0e9e0d9c3a683751c4e116c39d92c11c2639243928c9f0b82202a18fc3f5063e4a3c6ff431f802a0fd40dc8dc30076352c3a883790e9e0d9c1ba831f1c4e18842ee85f50bee17cc8c78e4925d238d46cf8251058e08c45a7431f87ea1d3c1b783750de64cbc18f46f387ea0c6496043f585ea370c01d8d4b18da00c41b783751aee0c7418d934f1bfe4acc3f087e723760c8c9cc83f51c92384c37981c9256a179c713481d8c3a1c8a40dc03b0e9e0d9c3a683750bea275467b480ba4d613fc17446f38076352c3a682b9058e0b1472486f319e91f7600a825504a202048d5470b843a11441d9837d09f2000c0318657017e09422ffc37106c6) (ReplayFast.packedGroup 6 0x3852474c397272519261ce86488cfb164c33e48e78592498a1b3c36b06cd020e23b80828f970e3c3e548c9865a33ea132c26b04c91bce2ce906e8baf0dcc621435b871230421a9c35306b50b4e01d82d28b8f06ac6f6437986962dd21b3c3790de50d7e1d7847285f30ac40a49264816f0be405b40958026009447c90330762025447440b7873e0d9c05b42f9873e23b20dec0a1170d00de01b8293121502de0dd81bd016e09ba0f7c1ef228d09be3a68db8806b175c2e481bb036e093c01a91a4816f0d7c05b8f41119217442e481b90036176c0db81d90f2216341a5826f0412190c07e83550b8e0fac48c82f9127123762f881d684df17442e481b9036e150413747918f22242a354c5410b6902de35480b70e9a24dc01146a987320f249b383af0bae174435489390742176c439821907961c9419388dd034e24cc47c890511fe1374890871d07161bb467d48dd91ce237434b9106919b0cbc48848c9919a2322478c32905463792476c679234923ae1cf8bba91d30ec449b48e585ca0d3a471c3b30649237e2c0883b823e20ea466c909119a06ec0db8399049e008a466c0cb0026008405189230149016e248805a8f23069446f43678f224692174c33d11990a4e47185db0ba21c8c0dc81bd05d20c9c1998321063a243c1af88ff037a06dc14942e9927e24ac1d381a50e36515417488bf115e44a446f86ed036e24941b3812d067e0552471c3a711c651544cb8f271375238e0d2801b004a22fc45788df127e055c89490e506ce2494096853d0319237638e88ea85d315fc37a852718550a4e174812d05251ede30285891c651c3e45794508ad3084c34b82fe877f17442e481b9036e09be3218208847308e447488ec8473046408b89808047237401140e78d923fca05bc3bf1e81008e01180e707620ebc1d088f511fe241447c821305460e2405b88df029b0cac4098801022e0b3a011c6ed01ce0d7c0dc81b70ad2008c4a486fb12b216443b383bf0409008e376856909ba039c1d883af06be008c3b58591029a24ca011c5690bb6039c1d785d10e4a195c37684dd07620ebc1af893300461d9c2c8814d8b3223fc1c486fb12ee05344ca4023875e0ec437684dd12660e842eb85d10ef20efc9258599004626744bd8967051613841c48213047222fa011c599036e1c74a4688c30fea1c3c0dc89651316084c145802304dd1c3e38e8389065a2bec82182291ff515a61b3893e8ab713bc23d43678dee23fa0a6c21315f5039e2e485db01ce1d342ad83670ada444438687b7029a0f0c1e4877f00921acc38788e311ae23942b48951136e126c4e04569a222039c3a688e5131a17242ed870d0f6e0d9c1e4814d0efe1acc47188d700920f0c193856d0ab615a471691db08fa142c2818189068223c44e68d59133d239607391110b92176c3a6870d0f6e0d9c1e4814d0efe1acc47186f707861c3c2bc83910b32239437b83910e9a235c024856d0ab623cc330895112f923ce37b875b115a445477f834112f523960dc81bb0cae1b2c3ad827f115a259488a8c3f1309238e02484190e9a175c0dc81b71a8635bc6cb822f046232647178e2d033a119423e8e1f1bb6183c4c7470f8b92176c3a6870d0ba224a41a0872513361c74722414d81ce0d9c1e487b7222217242ed80e70e9a1c342b6855b0bae1df402486850e1e053447189d308fe0fac36188d71b2d1c3e2e485db0e9a1c342b1855b1c5e1c3c46b48e38b92176c3a6870d036e196c4978d430462365a3dbd1110b92176c073874d0e1a175c4798d971c921edc3be868512ba1b0c71747b7a22217242ed80e70e9a1c3447989611c9201244a4895b0efe15e42cc864122f233b44568341222a3bfc4a640e781ce0e643db8347078523761a38f408f6f039c0098021003606ec0de839906fa0014055921d0aba000c32b876b0ade17442e485db0e221edc89283eb226905360a689d30cba26da0a6c6610cb626ca073c0e7029a238c1e583950b92004c01285db036e02dc91e870d11ba23cc472893d1eb208c47b5493d927a08c40b78e9c927b05bc75d48dd836e41ec80e88dd1f35238e0a683c891bb08c4471414d837606f44a1837d12860f0c009801b004a02dc1a0923d029a479c46f48d791ba1bdc46b40e78006454c073893c92870f047a0493d816e0e540128013026206e40db820911fe237c2eb85c9037206ec00d8021127a1a14364827f019203ec464493d822e17242ed870d1f1e1bdc49f47c3886245f205bc1b9036e02da073c0130042032c05180f10f86039c78c47c38026008406580a30bae172434280e70196175c2e885c9037206ec2ed80211e1624f413f87c2927b1b2c78e4937837606f41cb91a50f220df2497c98b0dee274a494c9890dee2742491c681073e46920ecc1d9126523a608f88e8923b05c472e4173923a05cc0be817f1cc9247648e8ec102e239aa48ec17b02de3db2489c913123a058c0b78f4a923b244c735815b1d09244e0b9817d02ce3972005c397002606ec0db802100164692487c01b004a053a484c1a91215240e2c5942091ab1c8446a48fd91fa109c2198f7491fb39a420d8e6691e7252437b896091cb23a437b88f091c7252408b88e491bb263437d89c891b30d7c18d48d78dea260246ac2a31b41234e0e7820491a3187c99b48cd83d6471a25fca33140e)) (q (ReplayFast.packedGroup 6 0x113422980430c7e100a4bbc20d040a17e49ba496da2f22cd24b5c5c1273525a60ca91b28f671ecc129464b8dae192c35848a98aae22a24b3c6290c3a114a4b2c593077d258e4f984a113ed258679c80d71d751f663ec89e3022e287a4afc34b152d2576229844d0bee100a4adc22104a90216328808508c519ae4ae866b12b525763358337066629da4adca83066a2eba4accc0117721bd45d944eb93f227c41e28a00885b1bd42754421a10e3b24210908c883f10b420f4955a91a2f5a4a9c34b039a529a4a8c67f0e21251633c915092830ac4137493ba53640fa49cc4a713ed24d6a46871d065a4352482c71d24a652322ffc0b1122a1dec48241558bfe51140aa492d839a450c129875f142924ae04185709253174c2e58722924f207c486d11511fd238e0fc88e291eb0fac29d844c8e9714cc37d874a858346241c083a504260b0460948858cfe19bc01b40b191ea27ec482890d293227ec058888516720a5c55b49258e3a2f62491c3b3225d221647a8915072e4f0448280b111ea24544fd94991109241e38e8be8910b2b341488b38816302c459d4857818a3cda058c91501620ec448288f513f6215c88789070a7a0d345709147116e1e6c4428922920f241c8948ab715c22cbc45b808d0f3622aa491c3930b0e24940d04857922a02c400e88f488b722e492140b1920a23d448a89fb08b61df406280b110ae0e5c18b8922924b023455b445b93f6031406380b108b63cca491c7270fba3cda490c5412901246e19791231e4d24564fd890d83522c0a485c32f08f1241e37b86f51791226e1cd889a8de31bc497549058fc22cda452d13324ea2292058cacd01622c9a480c74f239123fe66b8b2690c3073488646f1910e21821e3c3c70de1044e1e3811290c30f1c43045bf878e16fa3c6c3c70f191e3e1e3878e91f71c745f048f591062962474d2c3029d2386319874891af23a410081369197115c24248c58f0216ca441c1a313f5215e5668b2704822ada273c3df09cd205e1a382628fc306ac4fd47dd8e3a2bca348c6f7128910e60498f2a87df0a4c21c43d5a1e24574a4643d387de0d521e7c61f26090f1e1e781a7035a15ec1ea83d3121a23842cc94c5102e22fc45b948d120e0f1c4a08393228e44a487889010dda249c1ca9228878f0f3c0d388e1035a24341ea83d3298a22fca46890706860ebc1cc83c7246e1de447d81d312750f3e1e789348ce30fac91a8480892f18bc3a443d18e360cd43a243cf8d22243424b891b079e24b433883d1128119c62c3867087a324b438d859d079e0f541e884dd243a1bb40f0852d0a36210444f893b0c661d0224bc585092e0f3c338c6710a5a245224bc3cf092d19c61ea83d107a6167433846918fba0e9c348892c8fbb0f3c0f047998e12452a3c8c0430d5d1c9644884130b8200341ff46918a5a1e4224bc9a9093226f21e7c3cf0d221c941e883d3074e24b42ce945511861e644908695284a125a392c9210fba25042cf83cf074e0f541e98587102a22fc39247dd92760f3c1d39457125a148c3c8c3d507a21e423e4c71b193651523c8c71b28aa167464d4691919606a41e744ed902a1a421e7c791121a0f3c1ea83d10b1a1dec26e85b30b6a1bb449685950e36148c29d85410a36249c4708857109e13b23c8c90d1282161c1ea83d30f22249c87288ad1032167c490479187aa0f4c29d87130b6a1654496877d1242205c38d893b118a456a3b1c77d1aa11c96a2a892c8e33442c0454691917e5152345c819192d19c640a88570ce110e610e8361056209448a88041005110b621690b508424342216c439085a42922a7c54f0a9a19c638d851a8cd70cbc198832d14f119a62c6876a8cc70e0c91045798af2445ca46462381422baa286c43f1251002e005850c8bbb002c49245db8016248a2eac00b0c45174600587e08277002c09d45c980161f72271c00b0ba900560058014877f002c38c437f80162552149c00b0cd508e6005869083b3002c34541bb801619c20dcc00b0cd106de0058662816f002c2ee40958016220a045c00b09c500de005837e8053002c014403580ba4aea012d2d90ecd008e2c9876280370eb488e40138c820822005c1b9001602dc011890a8017172400981bb004a176c0db801b006e008c4a883970016089c1288ce508ca11f47a0834d068e0efc098870d083200d4284853b00bd00d62e485db0e1a004c0128131036e08e446b8f5701163de2010c53d0c09006e0dc890b00460e5c01a809504b2006c01089b483730edc0dc829303b106e61db85d1037206dc3e445d1816e0e141db85d10372176c0db88f503b224143c8832f040a0d2c47f872512561c742ce891115f60a5411489390eee407a3e4c7c90f2125460dd81b725f2008a4a7c21318f925361e28949915a4454a5249458666260a0e8c1d11131250e2c9876a8c971b5c32586d8927f187c49ec06b082d189e313827924dd0b5e16b8d9c908b182c118884485c3109c17049378af21bdc8fc9178926713f44b9492f886624a607680788fd300cc21b87e886130c3c184810e924b025c2ee868b1a15248e0ca85dd1971246608881a08a1b0ecc10e827d03ee1d341cf850d0bba0654689450d873e1d341d9821d19724724286490f9eda057476049098b3a486247cc11f181110a6215842891e70cac6ac48ed8d92) (q (ReplayFast.packedGroup 6 0xccc2c28667074e2cdc10a871b187e164446089b50f2e1bb43a285230a5a06440c98b13029606d210acb3710762cc20dac11b06a9044e55c8667036a0aa40898ae31446199c049838315ea161410a42179aea18c210ac39d0c2a2f9c1a587271e3e2cdc26f88bf11821f1c40687970342085408882a1031646a466d421587460c1c718813d03be06441068523092d044e55c82b91a6a024c2c28af512622cdc38e82a30702167443684df0f262db445f88c1027a050c10a821704521f1c401880d0f2e36440d08e310df20444089818d0c1e2e7a154c667054e06d415482ff064e0ecc571839d055607ac69382e9299a13e41bc82050c72052c0148723017e088c48042ff95c61924598833f242e07841fd853307c2150c84042a98572099e1a281eb299a081431e827303b906d65678667054e0f1c3e581b516aa2d7c2c283a5065e0d2c5bb84590b3e1a7c5af871d16fa1c9c2769097212a2dec3658cc6836b0f1c3e587ad065e0a1c0498213070a1614431881f1042099c17f87c7231206d4154869d0d36068411e82370cbe00e43c687d303911eb65d8839d0126084c14383850b0a0e945cd832717c62dac45f87c723122e643d64b9b90c6207c88a8b6b17c52e661508b988f970f1c3e58b5f06520a8c1c083a504ce207c8fd8b9b16ed1f2e1e387ca94c707640c647cb87020ccc431881f222a2dac6b443c78cce0f1c1d28ae30c922cc459484590b3e298c59b45bf8252062a1e3cab90b0a0e94143821301261f2c160882110c50b0614383850f8e0b040d042a79772112a089c1130b7e0f1c15382cc92a70d2c4a9812313792eee1d38cc297732cf45c3c49d16512dc6a12801a9533445466b8b28951f1a5c1479076950b0e2c6a44a7b871622ac37d8c1a86372d1418d4a719156516447c48d383d6349c4dd834511a529a683883bb212528e61978b8a91a702f405d88d3005123c6478917f1155269e1cf8a3890832104a514953843a254a478c11f11e11e3e199866288f30ccc23c446f8f1e11ba094c123025200a2478c6fb11e1254e4a989a694a30cb46e449e588b21a7c5dc48bd8b3a1c6ca3f88228d17493c4f2466794a6296c45e8a8f0cce2dc43be85b514be160c52a8a5908b20e4c3458a57093214ec528466794a64f141d7856b0cce1374a428cd90efa16d45c389ab011614ec0f086390dae1a3c24c8a9914d229c453d8a85071e084c3794b8799b208645c34bb98afa1c6c85c4baf91f251646064ba98b1a1dec2d94b718b3a167c54c4a878e362a1a216c4cd08591a2e266868a917b22f452748a7914e515245eca5314b62a3c5b883a7290a297c2c1838714b2515445f87c7115e1d6c3ac91790cae1bb445e8a4a96e32a3c5b88a5a91b7198446d876896e3291c5b88a5f0ed222b488a8ba896e32dc422c927728ae16545d7853b176712640f04baf874e29645318a5697530e9ca2a8a58950f1c7454348db91b622d245dd45511762da25cfc5230e910bae19e82ea951f2e7c5294a638afa13b24d7ca63135e2a3a531c28f0516298a5cfca5d093a29523aad11106d6218224ac1cd068e444424a8755237122f645e8c07173b044487d4b9b8b3e2dac9288b8e85972bec15182ca973331d40d04b8f8e3a0cb45b682a327cd2e361a0928294e71c6c5394b878a8e4af4320864a96ff162428341bb8e0206ea501c21114052d1e5a3889096eb38ec8e986d889db13342764b6d87162bea5b4c5271a792d663bd936696af0e7c33f85f50ed52d468db8570969f0bbc07d4b4790362d1a4a0c21d076625021f3d19b08820f9a5a6ca8b023e29e25a3c625251e0a025a1c4550c3e1132587ca4d023e4fb45254aa78e3e24da54bcb8f16d62fb2541c03f23d129de09f8ae894db0cf46334a3d95a20a545534a3984a2340c3b54a33827e27ba515c1cd18a5285626f8c3f158128461c883d4941f0f7c22649d5810a27542314a0d816e2512502c6c100fd280e1d9922a8da3126c36849d5844a09fa4e9c0bb017a00a24c6c03b131926c610086d68da312cc5954603834e2922171c77907321d9433c8bdd04a2180c17189b10da1274624d8a54939f06ac50049cd86d611ca4e5cb21094e2c6229ac1a714a9095632c865d1579076e05b888504aa094c110853503b600da4e4c5b9242527161d68a48938702045a249c18d2a2b224bdc04712f524161d5890491af1b3c46b46718b1e19c24dec39b291d253e145894e91ab0eac46a4945873e25124ddc21d08a10ba61d982e893730d1c34642d3a2b208741d88cb9072e0b4a245c59f09151f0e2f287c291ab04fc46a47bf80721efa206c43f081926de2138a3c936b0e7c33c876a9367027407e49b185861c420dbc39d036e1d9a4d7c28714d926a608c8bb290c70e0c43149a7816e450a4d1ca390d2e285a4cfc69717f1263610e898c92c319044c746b192c21ac24cdc3ab13352676367820e93370eb4508499980a2057443a4997872e35b24adc037110a256a28bd1bd0a2e09424cac58f07ee1412368c3970cf21b441018250932714d41274961844228aa06ec96101de037472d498f869a08324c6c1f707de02fc1be480f965a15e457747618ec219bc407498b80c646821f7c2b303f20fba4c4c6fb16690b4e169824e930b155494e4983803e04c24c0c3b9041925f609a93b692f74ab4973876a92f3) (ReplayFast.packedGroup 6 0x161c1c4809306521da445688b710261e6c93e435385460ea460984888657174415e84e2865319840498cb30ed10abe0a48d54854f0fac8ed845f090632ec33842a5823a47d2105c36126f907d6008800d02ad0556761816f1edd0476217843b087a3b3a066c063238a00aa059c04707fd02460078b6680b301649e880b3023a086408e80b300b202440ac839f039a0d1c4968155013a07d415680cc83eb0d1c5c2836b222103360998cc70e1224b42d380b7055e22140fa947481672b8c153811d0166336419480908167047415382a515c61de402c876517ba02440ac820b026a02cc0488059022e2bd438e80cd1ee50a961958bbf054a2f42195c091054e0ca61948c27181e127460b432991e62f7c5f1849d17d50a9e02c811d073e35b208ec5bd012301649e882a70cce370402c82a70cce04740484315a90e06820dac19105ca063208ec67910c20d2c0da841481230164153811d11d606fc18a8d350122164458282a700b226d43768af516522b8c2cf83810e3a36448b886308123016408e82a7062a2514044809115c62bd44788b30862b002c05e8a0d0bb62502171c5dd01f90476582811d163d0aee0a582ba8597052489542bb829202da08ec11d15c50a9e15393d100b10a9e59e8b87163d08ae3bc83cb019b2734171409197b62ff469a82a7176d01660488059073a033464986ed0cee331c90e82bb16c62dec1d3858104562df215dc0cd00b248745828059019a02441ce8c930e021c1c33b8b2904ce2b3c11c87050da618e44b242678b3e084c143869f16e108ae2ce8527099a515427688bf08ae213c273913482271de448b40cd80b2033404887790431033658281132589024606680591b820f7457180cd00b23704048421789f62612048cb05019a024402c81131a6a19dc1c4821715ea1c74594859f15f608ac393807e842f26841de881f222a2bd438e82168123024415d8b93019a099c02c42c1a3be02ac0ec8b5c829b02eca6040918576053416080590cee16440668091159d0b06066811382b2044a048c34503d6349ca668205012218f400681dc85770aec1998b0485770aec58242bf86c2236215ec2b1024a517215dc863103e44545b58b28829b033402c8dc102990a9e1518a7a829b2b8c582814d15ea2cc496388f0829b05345714265874e237a0a6c14d019a01641338ace8453160453888f9099a022442688cb103105361148bfd01fa02240a688aa84532cc42c0833310c6208496382c0829b1f1488a8b6b17ed044e089844a819b01c40668059258a48741cc8779045216443b386ed15c6199c1c482a3075640cc5678213029908a690e83990ef22b8c1d5866707120cac1519033159e084c4098801150a2cc2066caf500b20d7c962409189c608a202ccb3d00b20e6404893c100b22ae41cc8acf1ada2bd463888c30fea50944a74091812201649ef807100b202441a380cd054e296a0f9c26d04ca07ca153caf506621c74567828b0d2e07ce49d9042825f04bc0bd81651d1504be76281631f75033602c93ed012301c402c8091073248dc19383b10e9a2b8c1c48d6d14b62ca457a812f022e167c437871d22ce2bec45f91610422200c1658d99019a3da2097cb2915ea167c43782a307561c7457d88c1042220344ec409180b207cc5358b55012204bc5af82a306561dd45be41f3854e031c04881f317062ec4145871d0e4e41d20f9c1f301221c9c5f3921120ea1db414588c1174e2e2c40688d483e729d454481f3153502ce19580b283e7084c0f942a7825e0162152c49d178908f646487708037084c145801b015e52843f6405980b22c12110c52d1fb107ce2cf8b6c836f14bc10a413b8a7e276a097c3991ad902ce19a8bb081231a5c6ae4059967a01641db83dc80b3069414a8385074e01645949119118e209451183bc80b30e9c02c83b7054e164c14a838507662ca488c88c7104a0ef4193878f15c602448b391650f0e0e7409d918b025e471a048c05914b60e9c1db82a716521a5488c88c3112e231c412878f15c622fc8c4839d076e1d343c381b71c7e280a02cc1f3070a031c110805914720e7415c80c70d2e0e943f5889504260edc1538593052a1e1c8c586571e0e08f466986c70a1a02442f3831480b30e9c1c280cb1bb20e943f580590b3e377202cc69704260a541c284e10036230c3fa826d036601640598265176102ce14a82130d2e006c1c2832917c602cc01382a505760afc1a982bd012211bc1bc4221852a52c440f911504420e9688a82950ad2335c5f143a38ad2207c48541f385fe0edc1538acf0d2e084c1d18ae315321fac44a81b7867e0e742c98295076e1e1c8c586570cda1b1c66981b70c5e06fc0f943a3959e0e1454c881f08f10de67818e9b1a2e39c217fc3b725890b4629f83eb06a90b3647c885315090aa629688e08453120c24283f908c200a2039c41900e5088666b8ba0843f0a1410f8128836b098c1108701019d04760da8113054e19e41148591136a1bb415c8d350cf21acc0658381044e2bd456782a30e3a3594400889f059a37944d387450e86179c08e821123de2bec3eb859f108e10ec2634229857234d44bf838117ce484431888bf1182231c3e38803101a209411483bd17ca2e3c5d241b5854e06d40894229823e1bec45590ff05a1085638d90d5187d06d63338345159e)))) (q (q (ReplayFast.packedGroup 6 0x487416e8a7113f515e606783fa8aef06ac09d839903ea4f0433889ea896712cc71b8233148912ce803896f20b50fee0d589ec871f03f418ac0fb059b1a740c941f5a27604ec18a83fb059a033c2bb81f509661d741c78b2e89672cd45d78b3a87f704ec6e08315859a033c18a83fb09662ce21fdc3fb09662cca1fdc4b30dbe29c218ac4b315c90b3609d80cf059a15e40fa8315165e15ec1c7cb3512da11744568af1222a30fc1af8aca862b0fec9638a7083eb15ec1c78ae115be2b9c0fa88b3116e21443cd842d03320f5456a8343062a04f445e4579859a10e409d43fb96760f1ca2842cd8276370417e813b073215ec9d882cd1666129c59242cd82761bec166893515e50b3637d8399059a133447c8aed109e164c38d83fb11421d148ba8a1485fb033c57284a715b9006e34b801a85b7047c16d42a189422aca114c53f031907d68788ae683df10cc771413b827606e62c78e7a8277166406781b903ea04ec17b8229035a2b0c06781ef0ad108a617b8e430ad210d415e8579054104ee0fa82fd027612840f041f59c86033c2b481f504520bdc9e588b70f3616fa114c2fd019e08a22dfd2c70b7d08a60fa85690b2619dc11485e68e07349c21a46cb8322062c29f8138857b052415e458f893606e209dc53f07d62d0c2c786770e3204ea32fc5bd147916fe45581f48ad306b456b4543827206549a245258c524cda280c32d0546241227bcc3f0e1e22fa274c9a30d3e1a5450c44e7868a527222ec52b08b912b643888ac89130e649e0445d865a2a9a1fdc11f117e1f1c42794c5115613a422b83f5811251ba16dc52505b50f1e45b879b258e22aa166c2a3065a0b32067c57b019e009c72543a5895a128458c40cf804e033c0f084a103710be608888ba819f009c38182f9067e0e9488d81f5019e12243b28c3f1182461445f884f0e36009c3818597099a117428d813d080a062c08884e907be539a1d2c02705f90be63b2802705f2048e2cb81231182461415087210b461c9c87681b909360f1c73d84cd074a07d217cc7650b2e009c09188c1230a0a84390853f03ea133428d848b03710a860d68ae883eb06b458041b9835a2bfa091c1ad23c5033e06781f5054210d409187cc819f0d2c15081f5010e033c15583b318e604a421a82af02920be49db91ac819f07d415085a3004e0bf421a87270246065438280fb01fa062c3c1865f02160fd42d086410c7211ec2a184f70b1e06e488580ce85fb06b42b441f586960a843e982a101f603f405e80bb0b7e07d48ef91a901550bde0d68b088543390c013c2b9004e4f7c23c402785ee0e541a482a12762455440080270d9607844b080fd138603ea17bc0270b461d4c18b42a1804e1664089839106920e546b6910f06d206ac4f783d51dfe139c40c4113835627a2013c349072a009c8aa84890eca165c150811327621c6c61f88c11002461459a83fb16590a861a4802705ee200c150843885ef148c893913a8543455424482130eca0d2417e82a116660e3c1d68c3f05ee140221cc5a3062f1dfc43942fda88245543b284cd0b2e1224065834905422bdc1c7871b142a0eb445f88c10f8e46141e388231c3a04f40a187eb062a044441a88ba8543455424487650b2e0a2c109869716e1009e4018395139e009c3bc921d0eca0c5c0548727035627d438d8438804f1b1c17e83490b32206428082a127be0e3c0138488903306ac4fc42fd8d8e16643f0915509124fb41458213035627bc4cd838f0e361dc434b80271182230c8c287f505fa208a401cabd02262aec2538ab2900304b40c5930d01f51fb655e90e515691fae1a4818a8fa70d2c15581eb1a4e31cc6fc8029017622722f1c6570006071a2ecd0e51601110636285d8810f088c05d84610132021a21ac0fb01fa02f42714429a2161a9a0f6c3b10bc501be0f6806e87cf466c1f38441085210d23e5d1af266d1c1e21390c0874b0e943c14705873a19dc64985930e0e1c0411c87050da618e41df47ad8c7618fc01b478da3220a0413e916722ca18941b3475b843a0e6ca6e44798eca137c0d384790af6297c1d69455072622fc3e388af21e21d643ad8a570dda195c3c6879393a2294a3c6c3bd03c2128452a4479834e392c2d1852b0e361e344d5877927da151423c478d94ba129c52a4775949e295c4a68a5e82eb05d474247658bce0e543b293ed0c060d24089910f06d22cec579839307aa52342738b2e8ecb2ce42538b268de3190422946cb89422acc5778a11164912ee25d89628d8f06ac4ff469d8baa064234dc1a714b919e634f8697165519c64fb866d8482129c4ff465f93021b5a324c081005114c62988ab48c07069c52c45e7835a2c0a2eec111197d16f62de828f050e2aea2decb0705162ab22b4cb07094e2bfa254c4a9127227fa26fcabf0913180c24484df06920e549d88ac1221e0da41c983d5291a2b2c273c8bf025a22bca4a82ec8913180c26f8ad302261222270c1ab13d5137e0d68ac2892f0a54530448995a2129c56443cd873a0f3223cc72721d90ade37482b688df1a7c4cf445f8e36249217ec2fd04d90fee2bd84cd0a4a0f1e245851a877b163c53383eb147e159c5ce850a837b07340de43a98e36241a1d2c39d0e12338c43543798c8e1bc211fc1a1058a08fa1afc1eb10e64f041b1834d076225844bb827e8653) (q (ReplayFast.packedGroup 6 0xe9ca2a88bf0b3a33fc5968b2308b2161440a808f03ee2eca047c3a728aa23043cb880d0b3a1c6c1998af9054651a418281430a1e078c3a484990df2023a165c3a728aa2304406886d0b3a33fc5698b8f05962be2154c59d06be0e9c67f8b3483eb2ce42ce835f295a2cca005c4a9094e002c0138ae500b207d429e87a315ba127456d41f595c20aa40fa83a715ba167456f909115b50aa655f859d074e2b7456f89e527a22b6a0e9c5230429002e0e9800b1672009c02c853d09c1002e013833300b2074c29e87a3074e1c6c436945511821e5c244828f0552078438985b501f603f42af8565013a132c01380590a7a16344e9800b024a1c9c28386ed0ebe28143a144cb959212745634489804e016429e87a31642009c1d394551182203445f859d0e360ccc02c853d0f460e7c595858508b2205426584f709122c5438980fb0aca02f405d800b085a209c57b44898b3a1c6c20c852d09121bb40f144f7874e5154460880d10da16745688b8f15ee0b2e1a282cb223e137e05b80fc83a7009c02c81d31672137c588854109c31e8c593849d1639137e0e98b390c660ccc59788ff218e1d2a25dcb2f0fba2c9c315859f2405074e0138333074e0e7c02c858d0e361674a2a835f11821e5c59982a903c215043d180fb01fa03fc0e944a7955212a425d84a7004e01642c6853d0c0a16d42af856109c2137c55b44e187d6299c3af850289bf0e9ca2a88c10f2e1c6c19981e105522aea25dc4a7004e016429e858d0b5e157c07d80fd01020b02253cab70b3a129a254c02700b2521493b94570b2a14f425444b98cee008c4c2879115d512a655484a7956e0d7c55a44a189422b7c37a8ae689431bdc4c442a59d6e034c79a411da232231c412866281d70a9408e843f0866429a06cc0eb01b2395a24dcaa9114e2b6a23ccbc7178642445e6446f95b62b7c56c83a707c215f445d445da7b24c6a21cc6e70d4a1c8a091c78902450fee0f58d2887ab149c902831a85ef318c3ac41ad865a359203bc41900ed06ae0138be6834f149c18d4123804e301451440cf97ee009e06781a70246009c30141a7819e11e2091d13f019f033c2378439019e0e5c9d881ab024627ec0d3839309c227bc50a84f707aa22fc1fd89f9115e0d24887812d153a44a20d3c45d227e0bdc24d8027034e06b490e8aa2835b11740d3913f0936009c0d6449b88ba11e634d84a70a6911be00e843888bb10e409189cf1b82048c25444398246390a1f7c46f07dd0a4e5998cd7164907e610e83b3120208e410e83b3120245bc0fc898d052609421f7cb950d2a2e421d2c62106410c2e1b091e485a72d3408b89a884db1a049f041f581421a041cf9150804f069c17b812304da0c2c2bd81f51496009c05082d284db048c18583a507de0ec42cb852b28a2117438d8937115a29341939115246e09b43b643ef874a51444569115187e51444598797115a445437b852b0572165c0918a730f3a1db43a083270d1e18bc3698dd501f90e9618582f7243a048c52f41ad835a2a32185c1231c950bde0d381230f2507d60fa8a4a845722bc3e38393152a068432b8089279108a633c857715a107de1d9821d057a08a40fb41b9803e0fba091c0cf024600740dc80ce801708741d9800b04de02ec05e81d9061507de07b827d03ee02da114c0bd0a7e0af44e983f306a9048e09180cf0da203f405089ca8247033c09183a501f603f404b8b4512c1048e0d6822b074a15ec11484df0ad20bdc3b2852b187e22fc45784a10bb20bd429f81228453033c07e80a1045203ea115c0cf045606e69e881b88453033c04b8089035a0e9421c802b04521f1488a8a970936255221cc089035a033c15d82290f8a445454b849b08f108a61c5857b1156068421c81110451128606781ad05ee2ba48a385d9225215a409686ed113512262c8850712f6140a1d2c1e1019e4f441d24479972230fc5fa443997e6126c5f7442d8a7e298a1f7c34b025226f21b6c38728cd0d7e293836c8443166c110431b8afe10b218ac1f707dd0bf63638b3c80df02f403742dd8b3a524a16dc6c911ad0a9e04e875a854306544a041f5857211e208fc10d056d044e3a68760804b1d3c01240cf8226033c558849b1565044e067811f022607d41508aae83eb03ec0f6c53f07d6074e22688d108a904ee29f82a7069a0c52067c11f03da14fc0e9813b019e0d34320820f0aa611520f6c1ed03ea07b425d426d8d1e0d8c89741f5835627ca0f6c13b023e07b429f80fb01fa0d3416641ed83da074c0f083a502760d3406780fb01fa02640fa826d075e4ec41af85d106c20c6a136c4a1101d07d62508adc83db04ec6e081d38276047c0fa82fd0b460d340e981ed09c1074e363821303a61a5c1d688c1118646143fa828b04da12e40f0853f032204f428087e10a56242433692f483eb04ec21c82fd02760e640fa82db15a216641098b6d1ada2bda16dc1f5023e04ec1cc80cf069a35b416d820f040a18848d18019001a01a403286cb01e6190c33e91de85b704ec1cc834d023e164406784b903c214fc0c9812b1a2e38243b541f5891204ea08fc1f5156a07d40678aa90df614c42ba838b023e044c16d87ed28c622da16dc0cf155204ec1cc93b1126a2aaa0fac1f510320b740fa80b1019e0fec16d89ce8aef19e44e042dd835607d42bb85790276) (ReplayFast.packedGroup 6 0x16e013805a8ad3009c5b04539804e330229ac027179514c60138a128a57009c3ed450f804e296a284c027169514060138bac8983009c26044f7804e2902276c027185113860138a308997009c29c44c9804e1322263c027098d13160138bda8987009c59844bb804e2a7a25cc02716f912a60138b36835f009c0d744a7804e2c7a24dc02715e912260138b0488f3009c59e446f804e27f2236c02717e111760138b5488af009c5df4421804e29fa20fc027176d10360138aa487eb009c50543c7804e2e021c2c02715710e060138b7686ff009c5b9436b804e2dea1afc02709890cae0138c1c8653009c5214315804e2e4a171c02718410b460138b288567009c59f42a992ea45b2123c06b089d0296229824d089d01ee51080a4802f009c03d8d85002e0a9c1cb836103d60ecc1058667068a4e22105c1590247009c33381a5172e2bf424e8b06814b1f647cd401783d60ecc03d8cb9043a361405282391202005c12486c90411005e1d9807b197208746c280a5047224041cb84c3228626ec1298123002e007c05d824704160aa499b845285534cdc36c844f0f06093629d9448841726ec0918d85076601ec0528239017632e410e8901072e09341a29143003e094c0e78131002e091c0f589df237a07841f392c904161b8437291d70a8d082e0a7820a849b048c00f801713760ecc6c2807b014a08e40f5821d228632e4480839704a602ec1068247856607ac1d982030d9a190425a926513be46f40a7824724aa0782123c0b11c9e078412392cb1441091e1549373080e3c8c869846d13e9048e03d82531b0a029411c82b3137607ac091820324ca03f48a4412383d60834013807b04a6073c1d98cb9043a3614052823912020e5c26182910d46450c4dd808503d60d1433386d90f0603f48a4920b041604c448985ab0b520dfa052c6751b6901ee0138d8503d6089c0528397073609341238209040a49c41a2866705a2048c04e922508321e048b38cf700f649e4943820a80f74b142da886705c605bc76c8e9d00f63c22171cf591efa38947c94123804e26ec6c280a5072e0e6c12381eb0412081493882d102460d1417141238246491c01f8043068a45943218781062a0b4c4ac868d1f350c5629d850922ce1c32168c9bb05a2116a17ec02705c7069433342d1804e0294123839703d6234c33382090c8207e60d281e1172e126457e41d1834a2c22052c9bb0102361410e83b305a207e412881d1008208e40528d7d13a507e632b8675000607e2168cd85137607ac10e83b305a202f42ed80b705620df48b2885918690b4645c8d79248e17240e788590be60822153c21d1b524542007c00f001a0a9c06442cba1d64a1c87642a9a9724212152c5f310b10a463a78751006d087e0e6839b2286087c9d4414d869a455c439836906d605340e68b85221a26743bf414da44600740a680cb05fa088414881ab0e4e3ae40698856829b455c1d0834d1616053206cc0d90549053606580b1004e05345714221804e2b3a0fac027159e2bd45718a51167d023e01985e50819002e013808f166e023c00583a715c20ccc0fa8221055214f42a082cb1672249c3c742cb96220ccc93b877701fa12e425d8b4707fa0d1421042a9a8ae2c9c08e8b3884430ccc5668863103e44545b58b2683eb002c0478ae1074e2cec19983830dee161c8a38691115a22cc45b8287100a1e6c566857301fa0ca44098089163a0a8c455843515e60af4597408f811e009c02c81f50287009c571408f8016050c14a886d0286002c14a8383044e0e9c2ce9455011e244445f88c115ce0c9c19787c7109e46142c68ad504422b7c2c082dd09da04f422b912b03161504088846f03420fd45b44221852a0e0c488832f15aa0e9ca2a88c1230a0c9c38d853d2256447c56e813d093a088456d82d115b1050e0058143044e0aa41658b41074e1c6c2ce886d28aa0d7c2c68b33050e28f446091850a7a2cac01080fb0c2a03f42af808103b20b040f6818d162a04f411042cb8666089c1d3871b0b3a21b4a2a835f050e23043cb82cb24ee1ddca2b86a90a4614f40f08749159612e43178b4716ea107a165cb3515a614f42c4802101f603f430a855f165a020416081ed06562c5c5a38727111d0aa6005814303ef25248a3414382860e9c38d859d28aa23048c28ae715ca1ddca2b86a915ba148c29e8ad91f4a2b7a0a1c383044e023e2c38753074e515445f87c7115e44a454a86ed0942195c24d853d0b12240c044891908b9002e005808f028607dc59d81f7228e243445641f7804e0ccc1c086b3074e1c6c4369455117e2304457879703ee2cfca5682a883ef1bdc3ab86c10e85050e0138ae30016023c57086b30f022b9c1d39455117e22bca0d8a950cae2b6c55486231015023e005808f0f06050c0138b3703eb009c1d3814d99fe2cfa0a1c027074e2f3c5e88bd316aa515445f88af152a195c9e88bc5177e12646a68bbc811f002c0478ae115520e141d39455117e22bc3e393d1028614f42c480210abe2b9c2c387590dda4efc28341438286253456f4143874e167423c408f8016023c55b83a719fe2af2047c1f5011e050c29e86050b2a0e9c59d8b27228e22b488a8f270ee62dac579868f159a08741d9919904fe053405e831505c5050e59d8b2f078e451a047c2a90a7a0b2c9e882a904b2))) (q (ReplayFast.packedGroup 6 0x4f7c0cf83c101f61f2c4e980fd1226010c29d80490f2645ac1be82b70a15067e0a885730d1205542e78335033d071e9ef820703b216241ab877d07624f1429e84350276155c28381950092071c4ca870d120635f48b383c1059a0a0a103c4350e8a05441ab81d90efa0ec49e2819528ba134c1ba82b501f61f2c0e38429040e16a41b0847501f90d8627d916b0f25081e98d89950e19071e2fd931b181616a40e341d986c203f41ab83f70b5203ec2e4853b009213cc23b80bd09c60ec44b483c1024e021c0ec803f0e8a1c9c088877d278a081c3a783c987921bac3bcc71b0fb90f261e48ae48e9f1c9c3a786eb14b91d3e38d8a588dd701fc2ecc6b50bb10fde1b080fb017a03f42718107024e00fc1d8858906ae1df49e2948105f2158c6d2896907820fdc92b85fb0a050fde4c2842907ee1206107947d04090d861b080fc87932bdc19687a2840f0ee48b2937503ba081a1b0c03f015602ec07d435787960d3411cc3b107920d843a2823928b60d5c375858b101613b42af81510902043c27146eb86ae1d141d8823907920d8c562943d278a15cc37585b501f603f40a8853b01761f2c34680ab089e01043208689084a1de2375c57306ae0ec41e4874528b608e41b18ac5079650f407d80bb01fa02ac94080410dd608048da827f2606078447e842582b605bc2128e891cfa08c473c46eb81fa03ec05d80ab0082082494787928ce7045c3a74425822e2aa21abc3b107921d14a2d823906c250f407d80fd02a202ec02180290156043c2af880a84ab04fc577423987622b1409a858907920d8c1b083cb287a4f143a287270ce61bac1ab85b50b6613f429d8b470f4a095411c863d0e4e07843e2842484ab1c9c572916522ee261412a87c58e3a2b523d2c27f04021e4e1ed81e08ce70ec4562813509fe16d21abc0fb06ae16d212ac25500fd0d5e1d88ac5026a0f241b183610e8a1c9c37583cb09fa14ec339879307622b1409a874502220f2c19393c503c20d5c3d184a315dd1e8e15188f30f450d5e1ab8a5e8f4733a459d479395ee29744798b388ce71f2c3938793047218f436c867303c210943ee871f15de12645764793936209fa3bcc4a10ee73d440b18e728edb058c73745b1826a13cc2d847618b8a4a923add3ab1fdd1d163ad874507620d041e192830ec11d9637b86fb18491d861b19287225d1d762a0838e88af11743b484568eb7347c1a081eb00b20ec41e18363225e08343acc6cd0efd177683186b520c90d5e37b85730b0e29643ce8cff0a4614b41ab855703c21774a2747578b1a01623a7c11915bd1d161a087448e97172407d474587661c8691b836103d60c7238cc46b25ba4da4264470f8c3e52ba383c16f02c63d4a382ce7702b63a4237cc11715c915662ac86b50d7243ca14dc209041e0c4414d44258df2109420d90b28df3428c21890ce830306047e2908902d23b6a0c0c1811f6e05ac75f418182da060474140258ece462c01289508ccf1acc3c28575018e199a1d1c38307451b9e37284251dd1163e02784912746163a372c43d0876108c76e443d887e10f4383458f884e163a36fc67d09462e5a368c1a516011b1e0d28afc8d8308a435dc6bb02fe05947e646bba11e059c7dd46a58236041482091628bcf141c9cb86688aaf155c9ec40ad89fa02b21edc5e708620f6a351c10b029d1a76581821515851a6e73384311cd91a2e0f084af0cfb0694583424d849a46f233cc1a515d119d62e084168ce30b7460f45e78bce10cc20d8edc8bcf3b3c213909a8ab343f42f390f689db15649bc42f98ab24daa171c527099a1f2216ec2e309da2ccc26685270b020e9c2ce871b28aa23048c282dd0a3604f420282f9162a101c59542f98a8211340c683df05f113b60d28a5c85c70164171894d09d919b6297879c8a13163440e4315862a2ab414785088ccf41dc18a8509151e2ab218ac28b052a0c52331d0710d7e41a2315c04326f5188e02c83168c0b128c2578bec8c0716d493385ae895b12b489945e78d8241da2ecc6c320e913de38d88fa89c3010c07e43f58e360b74415915a878f0f1c02c83f4897f32dc434442994ce158438943d18a5e0f420bcc5c1194505de2e791ed123905d60bb8175030205e472e41779cfe3ee40bb8f488653469c214425584aa2ac432d8b22832f12fc2b584e107ea197427b40e58b46000c32b85c9032e039465c85e70652176425f856b00bd0ca632b87790efa26b427083f50cc20ca22f3c3652065176665c80030cae26b20cbc377032e06542d185c90d7600a403180030cae0d948e88251039a04c48f385a30b921aec0ca81970052474403280030cae0ddc1b28251076209fc8ac8d6d0406000c32b836500be15ac2df868b22ce4584058871b1c421b046cc45c98b4606541b289d3017a00146b6803f09c6323c8f385728b470d342d145bf8efa40ca090c005017e0ddc1b280030cae094409045a387620d941e145999ec605bc75945979d72058c7d940c38a5e030a0aac15502f605c47374593872e2dba2c8c0590f11163e24884c08b0b17dc2fe86d880970274025457d8b0e29422bdc6c30d7a1b14877457984061b4a2bbc02706a70e1c89840e1885600c407085ef0f4a1c543d0879f23761ab40e4846706a64aca2b4c4330ad1009e0138a2c8aeb009c5d54059804e01622b9c0270ccd) (q (ReplayFast.packedGroup 6 0x3fa0fec7b50245076e0ed8097812e03f20edc06d04da0164a42802b01922d1403381db03fa1dec08283af254221cc2b9854708320d1c39380c7048619cc1148f4e8487058c0ad842c83fb0ed40ed81fd0f6a0164a42806d04da048a0fec0590dda1d5c036844f16ae148c13694850e224af4370864306421504193869d0ae5076e3ab806d04da0164a42839f09ba1dac07e824b040a0ed41a28122824b007c00c80c881ff062c2b9866b0b9d02fe2b38463021e0b9c349406d80da02fc27d80fe80db01b407d41138f5a083a082c0590ef60f2a036c06d01ff03f43ab839f014203fa036c105001e041402c806d02361e64a42839f01fa15cc1ed85d50d4a274c06386c0820b01b408d839f020a0274089411b859a03f2082c0590eae01b41cf80fd012e02842b985af02e6159408d81310ed60064082824b048a03241378277040901b603680fc8227073c8df809080db1d5c036914b073e03fc04e80bf00b2137407d85570bce044c4e982a1024a049c1a7411381f601b41cf80bf229602743ab80590aae179c2ea876b10661064122824b01fe025c32b800309ba52140658227018e032400c8067022604b40058b0707de44ac393845f15fa406486c8f05093a1a6a089c2d5026209bc19e83b4817f1d5c1cf876b0cae000c3b3914b00b216a407e809701fe13bc089406d8eae0e7c03684fb27a203fc07e406d8c020164a428757073e03f404b80a1013a03fc08d83ff09ea1c2437f824300da002c0c685b501f60aec1f9802b0ebe2d6c393845f056e01fc05f827b0bb22c1a036c243069e11540e3806d03fa076c05b806b0879076e9b882b1061a02fa036c39f0412530c036830903b5090e02c877b0b6902fe22a81c7041201ac12180bf04dd11561cf82030f5a19bc617443d814210f2075c0eb08aa078216ecfab0d7a3f320b6c4af03c105a622f82dd120d057e0af816d02d239aa338c67117fd1b962cc86b51d6a05bc7b2469d834a1a72285c4d30a1514160f08505236a23f234dc7150062272202fc05900bd1a0e3ab858d00bd09f68c8933704f9101e20381e08c6f045c08c8b528c473dc40b78ec684731df411c45fb8d9a4e440e342358e3627ea119c417082608cc31b847d08a908ce9c88c79082d08be11a822f1e2208c4790422f845e08cc80141ef83de106c2138ed483df07bc85045c99d72109c82b45638352117a2a8c7530445114ea5c8ebd084e41fa0e3c453038e0782290c5850801113e227879280bf017c23792c903ea0d242a6824105a10f861f081e08a3f14842a8851e8a9b331411045378302108c2138ec088eb14dc0f040d181a211d228bc4ef115108f62a683ab04790bde37a82f686b70d6c37b88a28a0b1a6c219843f1eed10f64898572885b39a472e8e6110ee39d2212d40123e10fee36290f287ef1b4c23c43f3a3220fc61f8820108a607821f8c201038d0f9e1d983fa87b705cc89385728793089c32d82971a3507d6065838500be05360fa814d08dd0dd60d68d0686c30b445b5822083eb0164439877f03ea205c0fa88730d9e1d520fad22300b20e5c1a692370c461acc111858703e90b5e07e80fb012e2d1215bc097016e042421641ad8e3a0eac19682a3222a20240d688130ede0c14110821128ed0a9e109828b260d0a0e3be86a884eb1d9457241ab835637c2111c479044609d415982830ae648740d48a4e850709d423c82b31b82171a131c34b0f6a098c032919284eb0acc111847904ea01646e089d684eb01643d34223856601640d1846e840f0edc00541d9866a2b920cec3711951066e751881b1ca504367b086bf1ec501be1ab877d07624f141cb821d22b201bc12781fd27a20a9c13f406f804245641a693df026a08741cb83570efa0ec49e28745014201bc4b9819b0be60434024844f0f9603ea086c3b10e8a4f141ab877d072e4f7c8ac834d004204d4050806f0336171432b80030ae608741be811f1c1e042432b800306ae244c2d485ab125501be8ac834d014215cc04e802127be04d410e839706ae1d141d88251186a07f413f827d010a172405e89d306fa4684086806e833715cc32b868300061d443dc864d1956262c08f806f9126244a010c06f06ae16a40cd8419009200848ac821d072e16243a283b127be185407d85db01761f2c1be93d11a46145c2b883db04022752037c58906ae066c20c8049004208741cb877d07624f143a2819d03b205449ef806f0bb60df469193d1040e145c8b58502840f10649e8851707cd07661d891570041066e01083b122ae00848ac821d072e0ec49e2874503c2162429d87130aae158c2b2837d03b214140cd87b683b30fc41f982d505ae141a0cec7cb0f190086111853b03c2088c29d874503b205441d8802106c60f0c112837106ae03ec07e8275168e06741ed84fd008651744e9419d82a21df41d893c5033a4f7c101874f084a081a111c1d907620084111822506ae1df49e2874501f603f405e8275056e07849ef8282856f0d541f983eb01550a0e2ab858908322d1c0e3819d22d6141c08882078e9e1c9c1e441d980420d8c9e041c78dca10f43738eda833f0d340c9402183b216241ab83b1278a1d2c0cf91550a7a00842ab85070a0a158c3008d9d06fa0f040c9419f838e067c00f80111e2d067e3a28151038e15cc0ec874b07624f141ab877d0b12) (ReplayFast.packedGroup 6 0xe9c0d28a5701f61a4456f801904c50d4e9e88b35074e2c6c0d489f90556161c0128953092d0aae0d489f9166a161c1c38ab50ed219842318093034a22dc1a988db14ae1e6c56581a1058a0cbc56f87d315e1073659a8b3305562ad40e6913285572ccc59a8587074e0aac565828f07362bc400c84978d222b7a1cdcb33051e0cbc59a838717762cba155c3b708a6069452b829392a6081a0e6c8ad222a0a4a025c1a514ae0edc005845280330edc2298019004b069452b401989860e6c155833f0eba10940258019039a0a140124237842620943e787f123f6068411b832716910f561ea90f088c71da433080931bd1115624e89fe88a710dc4fc443f93ea06a457e443d89660efc117441187b21044597443b83522bfa21bc1a9160110660a6914708b901d620c80748867106431a443188321302217c419099510b620c84c888571064263442788324d0a1f1c41907c5108e20c91f6881f10642074079883201e220ec419245d102e20c840a83c310dc0f0441b8962078220ac4a303c1104629981e087df12f40f043db886607821ecc52d03c10f4e21581e0877f108c0f043b5883a07821d1c41b03c10e7e21f81e0873310ec0f041758a4e05d213ed1af04f90bde2bf82f686fb402c3ad436f8e0e1c1218dc28b0745065e32b8196861b109c2c742e3874e0b8a10fc34b043d04761d3811c8417112410542a588621c620fac1f50b8d06160198568815b061405641b98d920a9200cc01903710c2693b8058860b1a0c1df42eba8ae0162173c50900bd0b565ac805885771a0c8e042b7801a0f4a156c07d01d50a8629d8557197d02ce2fb80b2853310bc0f0426fa802113a136c5bd0cbe2b0a122cae5082a2d920d6c5ff122a4f3c058411f8286126c108814d070a0e240d6811e84231e1c3c186b30aa1047e90888ad0936050c19682a307561c7457d87711182203418281df048a143c8a38211113e126c0a1832d0e3a088c15986b30e9a01643c3846f073205341c2821304420ec42d1837d096e12f408f84a703c209b43a1862f131d09b637686fb098614fc652424589361c741d5832d05461dc4460880d060e056429c42438f7a144c2888fb2841715cc29e91d283df3ea43de851520ad076e10e839707620df20bbcfc103c210cc747417587b20c6c37a857f06a22144a264173894a07820b5c9af092d057e07d846e822715ec2ee86b90d7e41aa07fc5d502e502fe22789df0dad02de92481a513e102760c981730ae5025e04b815f02ed022e045817d02ce3a2a045cfcd02c63bb2036c63303c1009605b8992801f01643ab806d001e009404593da812f05d4487816102d63992045c00f00b2155c02c948500da003c3ab80eb0116009404b845503c209b42818709013a0d3407f409d80da09b42b98757001e009428180eb00b25214045809708aa078404e856b0dbd027600780590ebe16d204bc6ff123d022e036826d00b2003c04b81910ae602fc012875701d62d5ca42839f0226022c2e985cb0c86256c1aa809d2865022e07581db0a061bfc04587ad0c3e14dc0f041db89a21eac3d6848082270164a428757198e1c240e685a70cde140c24086e9022502fe04b8059001e01b41369485064e04140c88122812f003c04b8183071d025e012839f09ca054493c870905560734175402580da003c075802511a203ea012c75700da003c0758b5700b209b4a42844d03c2190c012809709ba02fc2b987b501ff002c3028b2109322fe205fc09700da016426e948504da082a04bc06d001e03ac3ab8b5700b252142268643004a09b495e87b528ea0b9419e857302a2244a007c00f01f500963168621089d003e036826d00b252143ab80cb073e089c3a6809704b201bc05d80bd0bb6076c012800f136600a405f82a10a8203f439381e1103614142278b570c86181c2e685cb0c4206e4388846300161dac0f7857108be092c08585c906020a643fc87f723761ab447381e71fc902fe0078097017a02ec02c806f00da09b401482a1017e0d3c0a880fe83fb114c0f040bf812e02f405d8029004a076c2ed839f043a01b413687570e9a1bf413b80bf08c6151c2b884d50f5a264205fc097043a0e7c3378410801f00940ed8097017a176c05d821d00da09b402c8757073e1d340fe8135001e1c5c0148015236e15c4231864d0cd202fc12841fd804a076c04b80bd017601b41368059290a1d5c3a68541025203f440d809d089e150c5ab836f0c8500960ed8097017a176c02c839f017601bc10e806d290a1d5c2af85a923161d9c07e867f016e092c150802504de09dc0fe810f048a1504121881b0f25091647282048487150409492bd0c8507f60a88187040900961cf8369055a00920edc097017a02ec02c806f00da09b4a428757073e14f429d8b47089e2d5c32185cb0c36118c6c2815103b616a43b3886b09fe090a0edc5db00da1d5c3a684f109e6142c26f409780b2025c29e853b1036033402c80970a760784036826d0a7a15cc0ed84dd09fe23f40ad816f1349076e0368059012e5214136853d0245025e036826d00b21d5c1cf874d024a076c04b81fd0ed61d9c32b866f0b52000c23180fd0ae2091413786e909ad07f63ab806d03b6025c0648067089e2d5c5a2802b00b25214092809104da4f140fe81390e224af437086e30c860c942a08243869e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fbc02786bf1fe2016c22789731e1e00b47fc8feb0c1a03b41be86b305c23cc44778ff70c4e44b47f1405b9d26057c0738fef009e0df40f9854108864e0c7f48f310e5a11942b981631f3e091c9c8404f9d2607cc0738fef03be3cc406b804f00b63fac2218fe90bca00cc8c88e9303e6039c7f78fe30c1e086e03a93270865077e74981f302be15040738fef03be3f8c10d8feb08864d1c1158fe91f3e00cc11984650f85086e11d8f0f03be3f8c749821b03e6057c29d80e71fde10143068055089e25cc7f885e108661e2c43c82371fe508ee0ef8fe31d26086c0f980e71fde038c01682a51fd2110c7f5860d00aa1ff403a8ff30f3e08de13c83b923e60a6c187840f1c323fda0efc0e703be082210dc0e7041d057e10d8fe903e63a4c01980e71fde17940af887b10fe21541918427046e0564286423789b21512119c1630ae508ae30493831fe5057e0af822b1fd6039c7f7821b1fd217940f9938327563fcc304843282bf3a4c79880d702bd08ae10d80e7080a113a10dc21b03e63a4c22180e70a8a271c27e857302de3d5210dc1f31d26110c7f5805501ce3fbc30681590a7e086c0c48f5501da00bc237807301fa0c8c4b9887f1fe2178435f843284373fbc7f387350e763fe47fb8ff5270a4cfc9d583f683e7039c7f7839f1d25039e749805780ae3fac02a80b908923fa4019821b0a82039c2dc86191fc608047f381f3084620c43d4817b00ed07ce232817b0ae5039e02b8feb0172086c2a0863b01ce11247f4803300aa03b403a89b70f421e7c7f9885523e61b6c115842308ca12742b981f313fd08ae2f491a71fe1086e0768ff900ae3fac05c84491fd200cc4db846f1fe601643ac4215a42a10c2073c0571fd602e42248fe901da1acc0c282151fe2184407342158d6602e40c28ff10d923fcc247842b242a1b6a0f4c00d0801015e98e8f9f088e08541008fe303d23fdc181861700ae50347984215a51e08120f4c44726c9015e98e8f9f00ae111c0f487e706463a4c06b83db0b763fa49588f5483e73a4c07d80fd02de058c7aa85d51f3d079602c87891ff1073640d80fa834f3bd405c90cc833f04641ea416785460e241534161834a2d92025c04b1f9e058c777404b82fa059c747402589ca4744474401b8232069a00cc019156a03d458084c300362cd4a4280251665006e07a8b0100322ad426183971ada2bc438e8753003616fc941949915960d1c52b8adf09420e3411e8a50803703d45808019156a0e5c6b68af11666012c52b834d2782455c56583690b0e31c452888bf15be28ac1154019801627e400c801b001627e40b0828901ea2c04261877d25060d1c4dc84a120f5006e07a8b01001627e400d801980322cca0b0c0f51602130c56583b102c24f1459a416181ea2c0400589f90986058459981a32932295a0b0c65b001627e414b86b307221d4c07a8b0115960ec42c39133011a068c45a88b714ae1fbc3cd910f069a08ec0d08adf09420b141e440f5801606a44fc404b8016068c4fc4025801627e4261877b04d212dc58d401b801627e490e8b1b093e2c9200cc4ab1649002e00d8adf01ea2bc415183ab00162ccc0258b35004a2ad432d801916020e242508b0d065a1c74402880d0f2e0c1c167948b02c20444291819f14ad03d60058b3300962cd40128ab50cb60064580801b0e8a2b2c34b828b06821284346907307960794836404b80162ccc0128ab500322c0416a8acb0516031c11484c30ef641da00cc01b15be0ccc0128ab50016006459940258986003c00581cd160201bc5658397166a161c00d8adf1ada2944578401b80162ccc00d8b35004a2c041ca9111068e35b49ef83a115e22b2c38e8c71117e230c45787f500962ad4049c5870929012e34b839104260a2c0f9894e804b006c00581cc8037130c012801b160100963bd82188037006c565800f156a002c59982950706069452b87d3165e2334578401b801e2ad40058b33052a0e0c1ce84c30b1a084c18d869715e2009458d81a514ae2cbc61b859d118232143cb80af0096006c07a86570ba2462c2d4912a80971c6ca408523124201b425f865705761bb43a0402580162ccc24e8b2480330474592400b8986002c55a804b16021df410c800b156a130c0258b010ec60ebc578806f1596521459a858714a22b7a005c4c300164a0c012400b8032024c00582191601024e261877d004b2c04005c00b004900662618adf00321df43bb8b01166a0e9c67f8b2e80330c9c00c8b01046e0e9c592859f0942130c2da852304362cba00cc32709860d5c56582130b6a148c56f838900322cd42398b25075e2cbc34f86f315e1006637b8215165d002e26194991602002c565804b156a08dc143801880170edc592861500962ad40498b1b0e0608cc578872708262cbc005871d065e101c1a5908a8467130c32081a514ae150411981c685570cf44a3423381fa18541194093846e2cd426185830cc21da459288b508b220fc04981a508e22ecc52b83df0a82461a11bc4c3046e2c6c5928777034a295c2da8541176508de2618777076e0f3400586d114ad012e1db81a508a6295c025895305ae1ed200cc3b708a62cd42c38387074e0edc00c8ab505562c6c0d28a57165e002ca2a8911117e231c19788af15e244a438180fd0dda2b2c044823680330d4c0e68b350b0e) (ReplayFast.packedGroup 6 0x15c41be84d309e6399c0ad82c91d022b94031833d02a50df676583bf0a8e3b321acc63f0bea17cc2fb80590c7a0d4c03b85f9065a0cac05c817b20fd0cae74a8eab048a3af2163c23116f109161dd8231058e09141958ae486a718fc2e0863d00b2036c590841b169e27fa06dc5f701b60d6402c863d06a627fc0768eaa86b3016431e835305df03c44ff40db8c7a01641a989ff01e218fc1d183db0c7a01641a989ff0b823ab41ed82ef01b639521a9c63d00b211942fc863f0b82032c1a98b4f06b20e8c1be438384622a4c5c4437d830a177c7568e97046200f45c488450fae0964443926105f63b821acc63f0c7a17dc2fc805908ca17cc065923306a617045a785df06b202e48238ffd046200c4422860b04b21f5c930888705f6427a1acc4790b1617047558e951d9608c45bc848f06523b4a1a9c5f30bee18fc2e080d1969e0cb202cc63f01a218fc20a816d07de28bc31f83ef08de01643a985f70be618f44c2858b118a18fc1f784150bee01642fc85f506a601f403b43538dee28741a3832ba372444202cc63f082a0fbc2fa805906b211bc26e8a3a81a317dc2f9863d06a5016631f841507de034423780590655034631f841502da0fbc02485f70be617d42e08359144e0df44c288a9271a120c2b784611476452c15d91d101a228748d88a370df601da1bec5f30bea28d42c68b570576281c50d829510da06b21acc5f70be618f431f83538b8245945a7832f865a1b0c35a904b07b63ad2196c32d074602e4768432da13a0f6c76f431b8dae0c1e9c1844e86071504468844c85ef069458142e7a80601d2170ce6d022a39a2167c1631fa10b16776839f07b602e486f90ab25a24312151c2a31dd50a9e7e280b91d090a968ea919106390a8e05c90c285371d848b64297873a49ca144c7cd0696520c094426f84de0e8c05c8ed884df3b9c1ed90a484d30f6c7794247a156427c1e98ed2847f2ed437d8bfa847b1d7c3d8423b84763b7c77583b51da108ee11d90a907a6427211dc1e105e2430a03bc077214202e476a407787b601da11cc957250202aa11bc23702de056c74442378eda3d32119c61f169d08b61fe80fc83a711e42988689062a41c2036c06d07b21d220dbc05908dd041637b81b6811b29542b98105243a143c3be8a5914be1c6c04689d7047216d411989c5003233fc29d8a4b080e073419d872721b502362b98105243a143c52f8a590e361df40468a4b06761c9c078907c811b161c1c9871b0ae61bdc67f914706b222b445988b5116e44543cb87ef0f3621a434786d50dae49b432b862f148e1d0c046823e820b295452e822d0a1e08dc52e8a590476297c26e877b05aa041437685b503a6292211dc4ad226629344568745222a2dac52442378ae608dc9e88a4683a70c9c0e9423793ae12ac52e423387260bdc58783d4819b033407d422d8956275a115cd1f02a1084636183fa82d726bc0b58a6e83e7084c14588a483bf3abc178904883830f4c1da8eaa837703bc3618184830716148e1415f8ab645a20a3c47d0d9e03aa080d1650801039e0d48b06812b3b5c1d18ee480ef0e8c771405f83760b9a02dc20d041e4a3c137405187ce139c21c84f8809f121c1df8eac805b00b47f68e93090e00be0278e93005a3fb40be802e809f3a4c0168fed00a2014c02a8f9f1fc63fac0278fe704023fbc39981c0809f3a4c0298fe300aa3fac31680511f3e00b47f6873d0e6e3fd48e78ff6805f00bc7f78ff90306013c7f5861f0bfe4cdc07d404f805a3fb40278ff702be3a4a027ce9301ce3fac0278573005e3fbc0c180770bee0fac04a805b09763fd437a86fb081a017c210407780ee039e0178fef1d2600b47f6844501ce3fa203bc02d089900be0168fed0e723fd43998ff70e7e3f9c0ef91cd1f3e18a4370862f03063a4c07592d31eaa00bc08080770f3e1f042a5814683bf00b431781c6838347547fb418f893a27da0c1c18f0382060c0ef41c1805a3fb40e0802d1fda0f64297857308ca149c0f98f9f0a263fac2228e931fd2014401983e310621ea403980d711a23cc20f9c02d1fda4ad47fa873d25de3f9a0efc02d1fda07067fb937f0a223e7c49f8fea8307060c749418f805a3fb47f787330e721cfc7fb8ff51fce4d241044183809e3fac0c183cf1fd1060e0c18f9f00a205640168fed01cf078401992b51fea03b407381c08307013c8ea8fea809f00b47f6804f07a5039e41887a900e5013e0ac802d1fda013c7cf85130422025602a8405005a071c2da80ed0456483c03c404f82b200b47f6804f03063f9c0768079012a1cf47fa404f83be01540ac8f55005e01dc3cf86ad01ce013c39340e79eaa00bc202802d1fda3e7c0c7822d03e502560ef802d12ce039c7f480950f3e1ab4394804f85ea0c64027421183be039c7f4805502b208447f38ff9080a00b47f681c70bee08ac41c885f085e1cf426c805b1fe908ae207840b0c2218642488ff31fc63cc4366934c84233fe40ef80e71fd201540ac82331fea08ac11b80590a6a0d24108423781da11ba115c405005a08ac7f64233880a00b47f6860100b608ae26c842f10ba47cc207861903e70fc47f1405b8dc2016c40341df9fee00b47f6815902bf144496d883d0f523fe42ff80cb00f1039e202802d141d016e02f8710809f4acc7f1402d9d2607cc0af853b01ce)) (q (ReplayFast.packedGroup 6 0x79475d9045006201e43d0885523764e6483d80b5209a219c830817d0e6e41f20bec0d10076005c06e81b7063220b4a65926a816b024c06e81b70be2108c05a8465044e074a038c1df04b60704823403b837e21cc05f4027875e444c9d84017804e00ec00b807106820d1c0fa83270356053406e846f27a215ca038c22100e207d4049847901ba11bc079d2c703e501c61a68070819f024c23c80dd036e0f1c1458500804f005c01d8327012611e4013831503ea4b141ee858704420d141a5865b0aee084c26291fd083d009e06e81b7056600ec00b8327004e195c2448587012611e41e68576804f0c9c06e846f004e080c9194027812611e4067802708960884147836c802f00ec06e846f036e03cc101817d2466226400b8397017d05f606e81b705660e1401d820301a203cc04984790cb606fc80a80931e0240d412c817d0c86187c210417d8062014c06e8093036e0e6c3d0879f23761ab423381e721ae16e430b92d1088e072403f90bb21ce0ae4935817d0fd244020dfc09301ba06dc3bf40f38be6024c06e81b701e623b4342864f28da0dd2079c09301ba06dc0798d71048903ce04992011b0900ee06e846f05fe081401d8293037e0e1c1258249039e03cc05f89d305621c2a1c3c09301ba06dc3f98caf0c9e0dd649180be837f0bfc06e846f040a06fc12580fc837f0a4c049847901ba06dc10281bf05660f74440822085ff037423782ff27a20374237809308f206dc149859105660f7432d8a6909110bfe04980dd036e457c17f809301ba06dc298846f0b2229a4067c46d019e024c24e847885ff0a4c225809301ba11bc2c88479036e02fc0fa80170cb20884838828f09110a4e04980dd036e457a12dc1df03820784756422384b608220d5c587028645cc24d4093835602fc1ba839501261acc11185870726126c253871d070e44a454a86ed07c6195c14988bf0f8e0ef439384a907b20bfc29c81510a923f3a1c3c1ab070d0dd635981ab04460e4c05f849b06ea050a12fd2c704bd024e0d58093070f22b488a829309350d8607d80fd0637020466d409388ca06ac05f86b30446451c89490e50ed21bb4049807108ae0dac1ca82ff869250a2149cf2705a1024e35981ab0446451c05f8093028506ae0d593ed028603740db81ab08de1d141598287850e451a0d5c48903560bfa143d15d06c106ae1db80dd036e1e0c23781ab04c71b6436b80fb01fa4e0c18d81c712e614fc41941ab85fe18bc1db80dd036e1e0c05f81f508de12a44a694a50e3603d4460879703561d242918f91040d06ae1dd8641070d02fe24480dd036e126c16881ab08de09140fa92c50f063c9c45f80fb01fa22bc1e2801905260e143b484a7086a35040ca84d3009202fc2d0847a8357122411080dd08de091435992c503560a1c1c280fb04c6109c0a1442b809e3abc05c904e870f3aec1cf80b920d201f482c41ab81ba06dc3c181aa848b122406e81b708f21e141c38245079b0a3c110438783ea12241c383cd093610ac48d82d08857122423c82950936037496281f508de0b441c289531942050a1aec35d01f50db62c1836d08f1108678080b921ad07d606e81b70565047e1d18e8281bb0b442e38e4f019616dc0a691d1248610840fa8241023e0372210c1f50b8e16dc9d8836308a20904110411f8842047a213c2230afa126a210c3490a99107609f8af902ea2bc2022c205041a0114a4b4215842a1072122c0c7048905b60b6838d13fd039e07389fe874b0d1406883a4817f09bca0680be874b0a6c1d286428837121c1df82991d950506210818f13fe11bc9418349064e0a0c20d877d08de27ec11a872707b243b40a0851c8843106c0c789ff0ae627bc4fd8727046a11bc3be813f02a23f8220dc18f13fe2e34237418f831e27d2207c6b90c1210b44248432800f21d400387be881b3b9c137839f21a2102e2709168880b094c4f44335866a19b21e6c3a709110d661dd908c854f060415380b902ca3b02132d0551f62144c82e42578eee095c17541f78a8214ec04681f70eea29620fbc54114b215042b98777079a15042b9853b0a4607dc3bb82578cee13b49c684490db107de046825715162a840fb8a7c84af0234266826514f22a44169825684cb25341328a8086a70d6485783531de10fee9c1870f266d0fde07d897306350f9e07e897301d50f8e37a8018848703449ba4197832e1a2403f41ef848607ba1eac3d5207605f475443d582f605fc75743cf879e05ec0b88e62879f3aa40b78f5a8793113c49981c687870344321439b806201d21c6c3ef08362c821c4d18317110df60188a6527310d661ac83d303c242921accee7076a3b621a9c2f121910cae1d883c3251a4532164c6b70c8e098430986a0848b15d483b41df83be413a0a9ce7d02b6398a06dc34b040d03462fb85f30c7a18fc2e0805901b62c8420d89ff02a611a4068415380b218f431f85f90bee17cc2fa835300ee054c52e832d05920cac05c8ffd208e091483f42c986962b941ac8e951d960b241df8e6703123b321acc48701723ff484c82c903123dd20a9c63f0bea17cc2fb80590c7a036c590841b13fe0d4c03b80490bf20d64100832d04de03ec07e8153017205bc0b18f750baa3efa0a9c1591642106c23c8c4b1d2a3b2c7558ea104620efc03088cf1d9a3b4c2d585a9010a) (q (ReplayFast.packedGroup 6 0x17fc0cb84a10e3616744c340d98316070414c833f12b2036214cc72705310366227881b01b227c21e2c1cd055a0e3617c86cf089d0e1e0e6844e83f30ab40be815903f10e160b7815b1d190be6156817d047a38ec1bf81c1016d0ab6049837d055a0dfc22742ad85f24d942ff872500fa0a6638d80ce847b08f414c817d02da25ac1e180ea853308f41c68385053217cc8b683c312d609c408e875f0f620e1c2ff4299847a0ab414c438d847a0e3436783bd839a0a621c6c23d02160df45a78298847b46f42fe8833071a0e1411e816d07821ecc344423d870a38ec0db81df04e208f21c2c6cf07090e363d7809c870f1c6c21f841108a60f84856438586ea071a1c0c68b0d8d0dfe27092ac86fb1b3c08583c285af05cc5d989f485330a6416b432988360ca476683a31db50dd639282ac816f02dc687436d85e23bb20f0c1e121890dae2b1823483c3091c0f08ee086af0c7434a80e6865302e41ed9098863b10ec4fb429987320efc14c909a862f10b49b485a4862b2bfc2558b06860710540b989fe85ff27fc24e8a2685f3042c5a742d785ae426408a90a685af0e8c0e290c0802f463400b42d18606005a0fbc1f7002d095e12b8016857b526400b42838506005a150c2a1002d082e1058016856b4e3400b42b396fe005a14bd465002d01be0378016852716c400b40218042005a147c75d002d0a2e1ab8016849b093400b42878852005a13dd36d002d09de276801684e3155c00b426585f2005a12dc603002d092e3548016814b029400b4249971a005a122cba9002d08864908016843f19a400b4215a902005a109c903002d0846405801683f70f5c00b41f58b5a005a0f9c4dd002d079e9e2801683cb15ac00b41dfa4e6005a0ebd283002d074e93b8016839f16a400b41c18a7a005a0dfc53b002d06de2c480168357150400b41978eee005a0bec77d002d05b63bd801682d716d400b414d8b66005a0a1c5ab002d04762c68016821f162c00b4037806e2972085c72f001e25aa084d38301f501e699b9191050101862d2921b0735016624786110429015e0468a59080e2e5a01bc03701f6015c22793830a4a02345cb8a590d2a1c6c83a86c521e9015e2b9808d01fa11f402b80fb006e044c9c186b314b24a1c02c80790d7e362c8288d8920ce11ec28c80611f5901e623e800320a6363c03f847b0a323ebc030c0630d4501662b9847d0142027c35986c50d8605ac70b8003219601fc4e9847b0a32042c7e84057802e15cc01b80570b520844331405781fa03ec0e380eb00ce11f49c88112806f03f400b85730d66027c050809901f6015c2ab82f90256105404688d10d2a113401d83ed08fa296403089d300b21884138827904ee195401b82b500f2043c0f5815080f3005c6be82970269018604686b302d6031c015826480b3005c2b980572902296407d88d102561054226847d011a1654050809f13a6016452784150ae600ec34a8cd7117e291c00c82950b021334611905480b3296446886b304f64a1c02c81ef0d8622c202cc08d02a2042418e8a4f148e0c9c08e40578ae61acc0958415089203cc00b814304b215cc0958415011a111c224853b0142119435980cb00ae1af4361805900c2080c0a680790f3e1ab40b68073204d05b602981e708ce16e40eb909e829b023476280738776293a030c0731d4e3b4c7708e9b00c218642d2914f03cd01ce039909f1ffe40ac02a839b0c32500a039c14d10621ea449740598ae60284095814300ae1b0c35e80fb013e274c20a80cb03fe005c31081950ae6023422384490a76162c23286b300b208040f5829100e605b477d8f071d8a11dc94985a90cd628942b8416d80f201543d08855029a42fc7ff9083216e0df494990bc829b00cc2d28423203640442f69293202d01ce84f8ee1200a24bc90d85a480af096420a85730d2a111c22484650196415475a904b00aa00cc03987a10f3e215435685a50846015c2dc81ff03ce408a0a1c573025610540468447089203ec04c80a108ca1acc065816b00562d1452483010d3204ec81190551d6a412c7d886190066237403980570f3e080c35693e3207d04ee00b858b0c36070c88586aa825702345cb40f3802e162c30d832881bb3f247d9852b1e59033e06783db038a3bda067d0b3073e3b5a05fc4e1089d02d611a819681270e340b689f4807723d400bc01701ba00ec05a8093036e35c201dc1f500760a1c0a1403b8076005a05ac0b501ba11bc00b8745070a024c23c80dd036e0acc24d84ad05a102d6110809308f20e1406e846f01e607d200bc017258900ee1a38292802f005c06e8093036e0c5a00bc0bf002e00ec06e846f012611e4168849d0896028410f403b81ba11bc1038488802f005c049847901ba06dca668666802f00ec00b8201052500ee96280170c42024c01d83c303d600ec05a9441002e07fc067802d01ba06dc0499441068607c4067814d02b2464409d85310d1240f4759905300aa0df4836812b0d1904ee06e846f01fa03ec09284e282570d0c06e846f2882053404981b702760af46de812b0a7e14c434486cb20b640f40fd873700fd033e06e81b7044211bc0a6809308f2033c14584b908ba1064459885111f20dac09d837f093a0e0205ac093002e11e405a831501ba0b5c23740b5802e080404980dd08de16440ff81590c42) (ReplayFast.packedGroup 6 0x6fc09a80a70d8609d40f28ae50df619c2053c1ab03d200dc0aa81bf005e029c13a822b83ca19f2053c03101f6032c37293830432015403a87a110aa46ec053810d06f611247ae421982de3d7a0f4c1ab01fa03ec04081e90886112436c86d302fa02946688013069e07c433242178062182c3ea839a83f305bc7ab41e98c821b4c084844e83ab11a418b415f8c4605c473940a5814a4f442a941558416038c07e81d502aa057c3c08f0102de3e4a0eac155035607a411b828b019905560ea81ab01f6055411b834f061e190400986d32706113c05280a10aa507560be8d4c82bf06ac071820b046e139407d80e3041607940d581bf01fa0754040800f0156095c0fc8e6f0cfa1b1435e815f1f1a1124079420b835606fc09a41d59d66058c2cc81d51f5d038e0d580e283f30b4c37c82950c6d07a60df81ab006e04d40aa8237078235b40a841d5807e497a0afc2cf0baa05bc7c440e383ee00da01ac641006d00260ea8035065a07a48e9810f22d2010c57580e300120532071c15f006a121c151400983aa00d419681e923a6043c8b48043090a15b4a00815f0012066405c8f2101c607e20f4c15f017207a40db815f03aa00d4196848705464ac40e08f81035a03b40b7808d13ba2784181859b0e3618c421088bf1182065c457918513ce153c6e841f984a608bc4f441e9806a0cb40ea8009000207e46f781e883f302e40af41e9833200520afc1d5006a0cb40048edf18ba0efc151815f0332079e00a840a83c3010c9bd91690a2e11ea0ccc1cf081603f427084ef08f64dea0afc035065a075476f83bf05464ac462e800903c23c040e781990086057a0f0c035065a075476f83bf05464ac4105937b23a606dc0d68159046e055494083131161075601a81d51dbe045477941d5873e02e486541999ca2066473740b38166027201ac07d03f207840f381e900fa085c9b2807f251e40c41f28fd1006a1f9c19181d5103613f479f8f8901ae16ea10bc48721b907a60f0807d2161079e0f0807d1de507861cf8ed103c20e6477541e183aa13ec77e93650ddd075620988910b8207a2056c0ad033704541cf8ee4815b11d487090cf1dee0bc4859816302de3f540568f8a8303073c00a4095812a0f6c05c90a282ff19f401b41178b820f0c00a817f22ca0054227822d0142045c206417fa80217e4227411b9d5a3b7c1188e96822f156408a811721e641a4163900e822f045424790f681ff05f40b54001800203ea06ac19509a611ea027c6bd0fbd000608b80cb02d6138407e8081106607340e3937b08ca000435986cd009e03fc05c904f2186431406a902d03fe2d1480082590062211206ac1171066430c82780cb01aa014c8bd823107764004101908881ff032c7578eeb1dda3b6c3238611091e0d7c421888d05921a8475282591689013e08b80fd039a013c27081c726f602844198487077e3b7c07f82311d2e080c08d8ebf02fe0f6452c40ff87b22ada000c11701fa07340e38833010202bc065928d0786188407f820303c200ac12c819b009e06040008487077e3b8474b8edf0d7a21120cdc1cd038e0f0c310928d058a03f408b84e1039a071c9bd80a11066032c21582a30d7a075411888450002066a0f0c11701fa07340e383c30c424a34270937b014220cc065830103020b1421582a3033608c40eace99017240020cdc6bd16f2252c247902c8303032c0278487077e066c7708e9703aa3b7a07fc0fd039a046c01b80ff03020efc1534145836e043c1fe4117877a08cc194408780e20d4c049823b0d6e021a082c1d10dea002a04bc4e5012d021e0f08247076a0db202ecc0314e22b92011c36506ee191412891de802b041402e80150046079c1d787270fba021a082c05d02d607040df80150046079c1d7872703e613ec27f808d039a1f740ad8f8507463dea02ec16b038206fc00a802303ce0ebc39381f309fe21ac04681cd020a101c02e813f0e362b5408b8f84820b005401181e7075e05ac0e0808d04aa0512011c01500460a2c59d8b27159a161c5b588bf115e45e410c8ae0804700541e5832702d60704046828b00462cb4564810504322b72043c16b038206fc00a822b039a021a0a2c16b038206fc00a822b039a1c9c27b80879f9205ac0df80b902d6070400a822b1d1d01760b581bf039a070400a822b1f95008e0b581bf080e070400a822b011a07347e581631dcd00560b581bf00ba07045818aff149e101c02e816b039a06dc0a68523002a29dc20a8bb3160e2bf40118b0902ca42343ce86f7067a2b5a00ac16b038201745d98afd0a46101c484918511821c6c0e690db1f96478c5b5886909ca4c3c18c8ac30d1e4234043828102e200547c3405d836e05342ca816b0382073429181a500ae296482c83590e3652941dd90db11821c9c9878311230a1e5c17a8fcb205e146c3a4805d24f6133c3f282f30289008e33b8217004508f62c283fe83f3071413440bf81fa03ec040800f0156477c20980be819f134c2a34093819e03640fc92ad0126042c1be9137089d07e606c80cf0126042c1be9137017d024e04980d9871a0f94067c2ad047a07e42b983c503820be40cb86cf02fa113c1e3818b01b24cfc34680cf067e0daa1e3d28f0312083214cc8b90825036636785ff0382065c0be85230316036414c833f0e4e0dac0674299864e)))) (q (q (ReplayFast.packedGroup 6 0x154a006c131003e05ac0068329038e1b3c1098e4f237a02ba006c07d251e04c400f80eb06ea084c20983e50bfa19ec006818d28d604b40ee8208815f000421e8404814705f436b409b80ee45a40d38115073e3b8a00fc1310002050419488330296071c0b58243003e026c05180c5015e123410182cc814705040e3816b048605f40008329028a20cc0d68001063a0f6418f401f8282071c0b58243085605f400083290086474464480a3003e0a3414094b307e2517a0a5c3290c56071a0a0c14100024744209414182824d4403e93ba8283000414c413793e248fc27540a9815200fc1ae80aa82630af401489150356070418e8173063a114c2ce840705c627c202fc05f002d047e0a08a3a814f029c4fa8b2109562c62053c0a7165612dc0c740a7893a127c4ff40998132056c05340e5834a29da053c0e5014d046e73483a31ccd04360e28fd6814f029c74140e581720e7c7e3405d80ba02e41ed8fbe8183030404080e5018a0244092802b168a02844cb811b021a047c09c81310382064208fc1d7018e062c08f410d81ca03140608081168a046c4cb80a100560494048839704060d340868131023f15cc393811f0ef204da0a4ce8b02de3d3a09bcf951fba0574782411f86de05f4114411b868e51d208bc15b1ce1043630d86b081cb039403783b101820874666861b01a20a440ed920b1c02491c8ac82031c1e164c8b340c1872e28248c0821d05b6093c0ff9201026d02be03280c0814f0454743409985c2026405c8f7e81330e7c170409383363bdc05c90ce8113010c20085c5243e0ff404480fb0092018c322847b039e20cc0218521022d022689b85c10081017608f8e80809f013c38d8a8c80b706fc0e6404f8e360bda01ec2f714b100a601e805b03ae06ac02782330382102c014810103fa0eec22f87270129016e0d5804f046607042058029007a0aa41e1810103fa02541dd873100ee09bc62f81cf048a117a028cea1017240a2027c1ab038200f402d4029807a07040d58029041e50040af404189c21002014c1ab038200f402780fd01f60204014818b00a203240f8828506420afc020800f032e345c14b40418466102c08081fd0776075c17a8159019620b403b895905720ce440887d1035d00a601e80fd029603ec04081490052010410281eb1689013e01e81ab009e0e94068814b0292120407e80fb00821922027c03d00ba013c9d881c1035608b427084010ec20c2c2e880fc80bb00f40e081ab02be500411684e10d5e51ac07e80fb015e022404c85d100ba062c8dc8e470251013e0d5844f251e083201ec1c10356061c086822d007a013c1d28386809f07040d5810d045a0d2c1c3803d069a07040d5810d045a08cc15483c3012a042c0538168807b07040d5810d045a013c119834b0079013e07d844f04c6277c04986d2807b013c01e826e821b0d3407e81c103560434a00811b06960972086c0fd030e06ac0aa883302c20e1c07e883304660e9415480db021905860aa81ab01fa20cc0af82330d9e09ba0afc1ab070d055607e809f031203ec0c381c10356046c8b48791080202bc1a2815480bb081c0e0805d0ce105564ba820907724a3c36983a90196066c7ea8f8b21f23bdc4cc900c823706ac0e082b504ee0734227834b0079043622f8094809f024c137403d814a03eca0680a50816090c00480a7020200f41d180b91da6191c24782431da62194750862104020f0c75e819702fa0eec346895900ed00f6205810104860024065803d213e3b2c0188ffd04e607fca4b9029044e013a018c0cb006208c430587df0fae40a43fd829f04022e8a01ec40b0202090c00485e907b611a4770810d032e05f4346807712b20eec75f857902363a5c17d803d1112222c417879507d21bec0e5410d881603f4004829b07862c8404a86070c424af49f0809f1d4601dca4b81b30dba046c1bc410182020e8c1ed8eac82033aac05c9046815f002435f86c302263ac405c935120a1029e05280a7022603ec4ef844f014a029c08986b309c20402053c0a50d664a341e1861f08160cba052c1bf035604d40d581bf02aa07a405280a7006e043407d80af0d861ad435f802f1cc61b9475883cf0bd600e4100938308923a7c7568eab08d2169441488310d5a1e54959846723de059c0e4410d835600dc06586f91cc6397c2f5823103aa399c22184491cd239b439589bf10f9029e07d8037019604d4053810d0d861be473685e102be2c8420793d11ce2154c183415f88ca11a4a248e66821b398c75886bf0df1029e1398203292e003c346815f04ea1b0c1e740a5835607a401b8155037e029c1398135021a02942249497001e1b0c0b040a5835606fc0538273026a043407d81e9030a02942274185835600dc0aa81bf0886019c9c1811302c2003c33a81dc82c31be4346827503763de2086c0a7035607a401b8155019605bc1e78203021a06147ae84430149029e0d581e9006e05540df80a702c200bc10581d90df23d9c115868c83b317ac01880fb01961b949c1821900aa01d43d08855237647bc32e842302de3d74224810c8343058c0b78f4682c3029c10580fd011206ac0f4803702aa06fc0b786c315ca07e40f2800f0ce207642c0838b02c20684118874683f306ac01b81bf01961a340fc8185042e3de402a84431f05029e0d581e902aa) (q (ReplayFast.packedGroup 6 0x3a47d38f2f1fbe09ac06b849300f2285a029c0531fae1b147da405380a604347eb8e91002200cc23291e126d210b2029cfd707be00442328e91089e00cc06b8f2f27063f7c30487c280233a441ed803300a63ed40dd8fdb02d6004474883df1fae113c04780b28023032c2238fcb136e3f7c00881b880a73a440768e9100660f6c1ef89f508d23f6c0b580a700321acc05a8fd7089e17948c88fa70c1e014c10d40b5888e1b247e5848f1fbd011e0df80271d2203b402380e303ee278c4f089fb07ea27fa023c4491fae110c7e5860d037e009c74880ed06de05ec0238fbd016a11941868f2f01760f2407e920b026502ee7ed86bf12e220dc7d140b5849a100c7d185fd12e21afc7ed40b3a3223e9a058c0b10d2a017a058c69514a902a6234838880e3026c03882d7003101c604d80a900e102ae22f81a5150d02a620380188137003400b801502fa0064203803c80af0edc00d800d007a06940718017294a060445f8309115e297c8a38a4b001a15cc00d80e3037a291c1db803d294a23048c2871b002e148c00c80570a3e04f4820843504ce292204bc015002d006e175809b01fe2c0c07f809b1612025c57e85830002006c1d58ae9075a2b0c0068a4f01520aac56b40a98dee45e442d83d0812f03fc04d800100360eb45618351161200345278b03033e2c0404b82a1086a049c56b401b81fe026c58180ff0136515445f88af109e1f1c584800d149e09c42c3801b22522c0437681b70a0e044412f409b801a026c52f80ff03a1026e07f800d0136002c4a6803c81370694000800d0ae60fac13d816b028e0a1a043c1a102a501c648a921d016101a60348fad0d723ec2034c6bd0d8a3f4a026cb090016067c17b4005832a00142718120808b0fec0e3404389420e143b9403f889a0ca2017c015025900a61ed80b91ee9007e013801d001a077c0138029038e03ac1c7800f003e46441044029804e00041ae827101f603f400e800d005206dc0f681df001e0b02014c02700020d7407d838f01fa00740068029031a00fc01781b502520b7c033844d12ba25cc4a181de805f009c00080fd01f600bc0138029031a03f4103801d01f60994006804501520ad446885f7009a2c1c393845f008601fc8b3871100d21b0c0f7823e80d31b0c83c404d804e44aa022c027000200a40c680fd007e03ec05088d112b9010e00e800d160e117c375402f92e60b42014c027071e080c06880010c760d2c1a280fb00c60fcc07e813d064e032c00e800d0e4e0b4420b80db12e62c1c22f807f0dd6459c38886c3005e417c83c8eb9204a038482b4027835600a400e800d06060c7200ec043001a00740d58303004e0fbc595404380520072013c04313f5007600e898f003a46440e3401d801a02ac022801d075e0d0c157838f03264fb401386210786029c01d82b702710076055804502d60d341c78193032217fc04d8071010e01a400e804c810f03c438d8eb901be034c78d8f37007e491a038c38f001a4a34059808705de01c204dc34d071e01140b5800d016a0f0c9468621065608a404d80f1046a436478283d321d102d61a681930322040c01d82b7009a4f7c09c40458e4e0d0c9d8819303220e5c18c93ed008902ae30f834d127a064204dc72720ba40fc39b907480d70d2c0e09126808727dc439871b008651041ca8349221e1c9c1478369000207340e084250129010e0b68add01f601ac57783430e8a0a3c0488001039a07043468043013501ae1d58cff165900660068a550032017e0d189f6803302ec00c80b50232017c5968175164d017e08e806b029a1654055852300be075c23981f3064e0e841d786ed09ee078a05dc06b002902d6006812a815701ac0b540978dee0cd2035c17d00bf00345cb404d851e013402f406982da05f405a405f851e17fc0d5817d0326040c0ab806b00d2113410287bb018e1c6c72c84e921d2425439e910480871bec37b8c14802f151c000401180221b3400a800f26060044366800d0c36017c17580a50a8d00460079303023a186c1e18097008606ac0df80a50ae60aec182801705ca0cf438081cf01fa03ec04080ab047200448f38c3a8087010c0079303012e186c1e186a7018e194c05d861506a902ee27080d103ca003c2018cc7069e114405d8f168087186c00783c301fa0d7407d82d1008602aa04bc61b0786003c981809705760c1400b87090ca20504102814501fa46444bc4145873a003c08e81cf01fa03ec2eb831a82830e7415d800f05b20d8204bc61b07860a3c2b9800f260602940a085f903fe077402280968283003c981861b0786029404e800f0c360f0c147814101ee4d341024141807e260c055413792e606fc41941318156477c8e2412d82fa1b641fb80fc822b003405b40af801a15cc0fb8214801b02bc0068283025a04c457e8115093e2bfa098c12d001a0a0c0578115035610ec0b58197161204c432b867b152a2ab44568241222a2b0c90b91e28263161c0d58265021e0a1c23f843707be133487286f50a4e481a096c0af03520452057c00d050602bc48a4115822a02be00681ab06ba03ec32080af05124e0c369919104450456096800d022a0a0c2ce871b026d04b6096800d0c8206ac075828307d627d44f883a7114e33fc4f4895f13d904b65008115801a065c12540af801a06ac378401f8696) (ReplayFast.packedGroup 6 0x540df8132801300240018228802b05240b181168027000400f803701c603fa002c001003e00d400980fb01fa020400180c900ce000400a800523be00ec022400580020c9c00780430009005607e801f002a02840914015803e048c07d80fd0102000c0648067012200ac0928001003e00ec099826d010d004e07d80fd0102000c015801f0002190401b8229025d000e07e80fb0002007c05e80030766004c00a85d509ca053c15882a50042034431d81eb1b0a248c102836306ce525c25a82ec802b004c00180fb033a248a009c00301f602f407e8001006200e40f58d851246089400a825d0446004c2f9868708fa0d5200ac0290006005400f81eb0766248c1b8832506c600c407d80bd000223dc01b891306aa4ccc10f81de80730cf400140318052000c07d80bd01fa00c4010803d000219041008038807b000c000833d0149008600a8007004100c61d98417232a09f41b888e28053007c07e8003061e0054000802901c62e5c01e81bf001600c409e804507ea19f2022c3270002095c0024029802a000400f8029004200d400a80fd01f6175401480210002190400a801f0cfa00f4372852f0d7a1b0c8714021803e1b4c089817e8007007c0108037002a19e400f8021006e00540018045172e000417b859b0a5e054433e862f027e1c7c16e81bf001621046194045866e0cc457440218012000e00a80fd0002007c01086d30dae000c2b980e3028d000e0cb80010006010e0df801a8007195c001800701fa020c07d801f07ce04140e7814302a20bdc99b85cd18be34641c28571083a135c0838f508043007c0a88037002a0bdc33e80e500d1005600f828b02fa00dc010816d27be04d434680150085001617b801f0a5e00140828057009e147201fc0e9000f03f4003844e807300040df83b30be6007c6c0827f06e2089419286870c3a1c8c2718a6d12f900c600f8151076613948b78130805309c40b580fb01fa020401580630baa000400f835502a211f44b987450766027415983f30ebe1e042fd916f0d9e0112011cb090726013200bc07f0d86165a00ac01f019a1d140a840098c820002003c137038d001600f81d114bd00060e68017002a00141e180010216079400f8381006d001600a801707860004085928d000a002419780070f020a6c02a80948013007c00a8037000a008c07e4001807e005400b80d10786172c0028001090603e40188009082a00a2018c24501821a12014c01f172d002600b8015000200fc10880f9000a120c1e1801f006e00240bc816d0cf9002600780c10f0100060188015002e0f0c31082050072001400080290235000600280010062005400b805303620a6c04a80fb251a014402484650786173430380d1003e00dc06585d525da017403b81630dba17bc02c832f001208c41c183791da5016604f810f007e000400f865708ee000c2798b5080a300140804039800a040400080310092027c0878017002a0f0c310928d003e00dc002803f019603ec029816f02b600e402e806325ca138c067857108ee0cbc0048383108a01441308ed28063005c00f8015006e00141018023804603ea00bc005089d0056002844f01fa007c00b84d90136001c36786cd0d6600540028101001217ac0548ecb0062427a00ac01f000e05f4002810101f6014c10181fd002a01ca029c05301720e8c74a402383fa00560bd816502e201742ea811a800f09bc002c023002a0004002801f0ae6001c270822d07fe1d8402d80ac8047008c002800709c20dfc1ff91650225005600291bd000e083c011822d017e00543c0805586820ea2020c01f034a013a011c005237a001c01f80010082050c06c804909c208b407e80fb0da60ffc2778085004615c2020c005237a001c0c1823d0dae03dc10482790121001601f821109c201240e68007003e03f407d80a11066015401b817d0da6010423d8195000a274c03282c3041a08242a9833d0156136c0494041800e03f4419801f00aa00dc36980fb09c2000427780cf0082274c2e1405581fa00fc02481cd000e1384000801f00aa156c23d8089236e026202ac0fb003e381402a8004807f000400f8181002d001e119801f00b215cc2fb803f0002102c31c8291013613bc0c092b100c203f40038cdf08f501862fb8060800f17dc01f8001081618e414884ef0302007c02c857307f2026c27d84d92562032c07e847b06e60d946fa8c4f000e34b410182ed292d018607e80a12385016607d81e7000213849bd85f7007e102c31c829103024ac407e819901aa138c02ac06323cd00fe2058001003e00dc958818109de00fc010804909c24dec07e847b019a479a01fc00107860604277804900aa13ec01f821f06ca078407e403f8f0200fa02ac5e30215014e74b83db1ff9011e10181c6807f007c04b4033803a0232008c01100663f2c05c8e90806700cc008807c806700447eb839f1d2100460088fc3008e05aa008c3df00a600442328079007e032c74880330c8205ac2238fcb00aa016403080751fbe3e8c3cf81ff0d5a3e9c2338259027501e61ed8e90807f3a44029803f088e3f2c02c8fdf00aa00cc03c84911e5e3ed40dd80ef1fb627ec36481c30c4e102412c82e71f4d01e602c8fdf0022014c1ef801901e5016602a801108ca03b402c403f9d22004402983df007e07d45a1919111a2))) (q (ReplayFast.packedGroup 5 0xc22a89f4801300240028007076e009c12d400985fa000e00282150002009c00183b7016d000e000800313e2001410a80050002002c12281bf006627ec4cb800113d200045008007000214bc38d89ff07220d6c0cf93ed143d000e0008009000602da005c00700020c0c4fb4009800a08840038001003a0c0c5134003800208d40014007800a0004005817d03ae001c0a681b7137200340fd855d068e09dc149800900f5002e0008114801300140d180af02e60062003c1d3000b00040058013000a00444ff800f000e00cc00e805f0162005419d8009082a06fc3ec81351f2d00560008011002627fc003801d016200cc0058005001e15842aa816d039e030c053876112520d044cb86bb0d0a00942424013800e068c01940118016001c1248004801f002c00380c707624a1c00283410e41002e0008007110600ca004c00700661c6c29782ca800b0014003c001000e0034004831513e100260008007001a24541ab8869118e209446087970e360c74073856103520e9c00480f500d627b43c7833319fe27a40368a01001612744fa400b8d02299a004c001122a1c6c18e8595099a160424582e2800f000405b40058e36000e0018001006600140d18a32800b000444140038e4e00740a88fb3000603bc74740038e4e00740a88fb300061194002800700e23f2403e93510145001e7d9800502fa1acc1db842d0c82212c05187ff000e096414e4005800227fc36286bd0d863f547ee920100fd000e00e81510e4e000c0008fb31faa1b144ff80a302fa27d44fd8033000e09640028f0d08d611047e08fa10a5e09347e7400780023f5432580c50c4a0372002c00108b622e49c880dc80071c9c00e8151000e000c00240078c8201c47e4872502ed0016000801d02a21c9c4ff801102da3ecc35e86c31fba06e403f400381da3a3a000c001003e000c01b80e30035000e0008005000605f4320802e80070694003800b05ee1334001810901fa001400c8001003e1c6c01181190b02003c0cb825709162a0c7c340078002010c002c003021200fc002801f00060004063867d000e029494382e902a202ac00b4007800a000400382f70006042401d800b0a52031c07d82790cfa032c94380090d860f5482f904f20423abc02387e3005900260028003250e010403f4007803e048a002c003018e1d148b39161000a007c0a88779009500160019165018e0b54037917700024f7c052400381f603f404080030192019c00280070da608a407d80fd0102000c0648067000a071c00080e3037e02440158125003e04cc00a400581f6000c04880fd010200ac0928001003e001400980090116) (q (ReplayFast.packedGroup 1 0xca003c00714b90016003800504b500060d18000800712ac000c0050012091400080090006002c08f4009800e0004004800305fe27d2005c0070002) (ReplayFast.packedGroup 0 0x100120012000c0270016000400180068017000409540098002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39000 : (runProg 6 (evenMask 217) (s39000,get4 s39000 0) p39000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h40 h60 h63 h64 h68 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,Z7532,(R u1 Z3 1)⟩,⟨(R u84 Z1024 84),(R (R Z4782 u15 15) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1762,Z5736,Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z6630,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,Z7690,(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),Z4989,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1972 u104 104),Z6062,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2780,(R Z6769 u68 68),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4203 u15 15) u79 79),(R Z7847 u64 64),(R u1 Z408 1)⟩,⟨Z1377,(R (R Z5261 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2182,(R Z6248 u88 88),Z2182,Z2182⟩,⟨Z2979,(R (R Z6877 u64 64) u68 68),Z2979,Z2979⟩⟩,⟨⟨Z585,Z4442,Z585,Z585⟩,⟨(R u29 Z1501 29),Z5501,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6458 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7260,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7571 u88 88),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z4836,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5843,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6666,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,Z3859,Z7738,Z289⟩,⟨Z1254,Z5040,Z1254,Z1254⟩,⟨(R u40 Z2035 40),Z6102,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2810,(R Z6808 u68 68),Z2810,Z2810⟩⟩,⟨⟨Z483,(R (R (R Z4223 u15 15) u79 79) u103 103),Z483,Z483⟩,⟨Z1410,(R (R Z5281 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2214,Z6352,Z2214,Z2214⟩,⟨(R u63 Z3018 63),Z7004,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4540,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1553,(R Z5561 u103 103),Z1553,Z1553⟩,⟨(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127),Z6494,(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3352,Z7318,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R Z7640 u88 88),(R u65 Z67 65)⟩,⟨Z1121,Z4894,Z1121,Z1121⟩,⟨Z1838,(R Z5980 u68 68),Z1838,Z1838⟩,⟨(R u84 Z2673 84),(R Z6700 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3883,Z7776,(R (R Z348 u79 79) u103 103)⟩,⟨Z1315,(R (R Z5223 u15 15) u79 79),Z1315,Z1315⟩,⟨(R u40 Z2052 40),Z6154,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2853,(R Z6832 u68 68),Z2853,Z2853⟩⟩,⟨⟨Z528,(R (R Z4247 u15 15) u79 79),Z528,Z528⟩,⟨(R u84 Z1444 84),(R (R Z5308 u15 15) u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2286,Z6390,Z2286,Z2286⟩,⟨(R (R u60 Z3073 60) u64 64),Z7165,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z901,(R Z4642 u103 103),Z901,Z901⟩,⟨Z1645,Z5621,Z1645,Z1645⟩,⟨(R u113 Z2506 113),(R Z6530 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3422,Z7360,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R (R Z7672 u64 64) u88 88),(R u1 Z104 1)⟩,⟨Z1155,Z4952,Z1155,Z1155⟩,⟨(R u109 Z1906 109),(R Z6016 u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R Z6751 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z365,(R (R Z4055 u15 15) u79 79),Z7821,Z365⟩,⟨Z1347,(R (R (R Z5241 u15 15) u79 79) u107 107),Z1347,Z1347⟩,⟨Z2152,Z6200,Z2152,Z2152⟩,⟨(R u113 Z2921 113),(R Z6852 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z569,Z4362,Z569,Z569⟩,⟨(R u93 Z1485 93),Z5450,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6426,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3198,(R Z7232 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z953,(R Z4743 u103 103),Z953,Z953⟩,⟨Z1723,(R (R Z5681 u103 103) u107 107),Z1723,Z1723⟩,⟨(R u49 Z2523 49),(R Z6566 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,(R Z7397 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,Z7552,(R u1 Z11 1)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z4805 u103 103),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1782,Z5757,Z1782,Z1782⟩,⟨(R u49 Z2576 49),Z6638,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z3816,Z7698,Z247⟩,⟨Z1204,Z4997,Z1204,Z1204⟩,⟨(R Z1976 u104 104),Z6074,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2784,(R Z6774 u68 68),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4208 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R (R Z5266 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2186,Z6260,Z2186,Z2186⟩,⟨Z2991,(R (R Z6882 u64 64) u68 68),Z2991,Z2991⟩⟩,⟨⟨Z607,Z4450,Z607,Z607⟩,⟨(R u29 Z1505 29),(R Z5526 u107 107),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),(R Z6470 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3316 u124 124),Z7278,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7588,(R u65 Z34 65)⟩,⟨Z1096,Z4854,Z1096,Z1096⟩,⟨Z1826,Z5864,Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z6674,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3866,Z7749,(R Z297 u78 78)⟩,⟨(R u29 Z1267 29),(R (R Z5209 u15 15) u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 Z2039 40),Z6118,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2835 u127 127),(R (R Z6818 u68 68) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z499,(R (R Z4228 u15 15) u79 79),Z499,Z499⟩,⟨Z1414,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1414,Z1414⟩,⟨Z2246,Z6362,Z2246,Z2246⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z7030 u64 64),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4567 u107 107),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u29 Z1564 29),(R Z5573 u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2467,Z6506,Z2467,Z2467⟩,⟨Z3359,(R Z7334 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3694,(R Z7645 u88 88),(R u65 Z71 65)⟩,⟨Z1139,(R (R Z4923 u15 15) u79 79),Z1139,Z1139⟩,⟨Z1858,(R Z5988 u68 68),Z1858,Z1858⟩,⟨(R Z2705 u61 61),(R Z6708 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z3982 u15 15) u79 79),(R Z7781 u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨Z1327,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1327,Z1327⟩,⟨(R u40 Z2056 40),Z6164,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2867,(R (R Z6838 u64 64) u68 68),Z2867,Z2867⟩⟩,⟨⟨Z541,Z4318,Z541,Z541⟩,⟨Z1451,Z5422,Z1451,Z1451⟩,⟨(R (R Z2293 u107 107) u124 124),(R Z6398 u64 64),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7177,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4666,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5632 u107 107),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),Z6542,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3454,Z7368,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R (R Z7677 u64 64) u88 88),(R u65 Z128 65)⟩,⟨Z1165,(R Z4958 u103 103),Z1165,Z1165⟩,⟨(R u40 Z1936 40),(R Z6024 u68 68),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2763,(R Z6755 u68 68),Z2763,Z2763⟩⟩,⟨⟨(R u40 Z369 40),Z4070,Z7828,(R u40 Z369 40)⟩,⟨Z1354,(R (R Z5247 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2158,Z6214,Z2158,Z2158⟩,⟨(R u113 Z2939 113),(R Z6863 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z573,Z4375,Z573,Z573⟩,⟨(R u93 Z1489 93),(R Z5465 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6434,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,(R Z7236 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4769 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1737,(R Z5694 u107 107),Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6578,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3506,(R Z7502 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,Z7557,(R u65 Z21 65)⟩,⟨Z1042,Z4814,Z1042,Z1042⟩,⟨(R (R Z1812 u103 103) u107 107),Z5807,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u49 Z2587 49),Z6648,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3823,Z7725,(R u14 Z264 14)⟩,⟨Z1211,Z5010,Z1211,Z1211⟩,⟨(R u40 Z1984 40),Z6084,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z2789 63),(R (R Z6778 u64 64) u68 68),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z459,(R (R Z4213 u15 15) u79 79),Z459,Z459⟩,⟨Z1395,(R (R (R Z5271 u15 15) u79 79) u107 107),Z1395,Z1395⟩,⟨Z2197,Z6276,Z2197,Z2197⟩,⟨(R Z2996 u124 124),Z6950,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4474,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u29 Z1509 29),(R Z5534 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),(R Z6478 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3320,Z7285,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z7618,(R u1 Z38 1)⟩,⟨Z1108,Z4871,Z1108,Z1108⟩,⟨(R u40 Z1830 40),(R Z5960 u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u60 Z2639 60),Z6682,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z310,Z3875,Z7754,Z310⟩,⟨(R u93 Z1292 93),(R (R Z5213 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2043 40),Z6128,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6823 u68 68) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4233 u15 15) u79 79),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1423 60),(R (R Z5293 u15 15) u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2254 60),Z6374,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3056 60),(R Z7083 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4596,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5593,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2484 u80 80),Z6514,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3368,(R Z7339 u88 88),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R Z7654 u88 88),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),(R (R Z4927 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1868 u68 68),(R Z5996 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2719 113),(R Z6726 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4000,(R Z7786 u64 64),(R u40 Z357 40)⟩,⟨Z1333,(R (R Z5231 u15 15) u79 79),Z1333,Z1333⟩,⟨(R u109 Z2115 109),Z6178,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2888 u88 88),(R Z6843 u68 68),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4334,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,⟨(R u29 Z1468 29),Z5434,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),Z6406,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7185,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z922 84),Z4702,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5643,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6550,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3471,Z7383,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3767,(R (R Z7681 u64 64) u88 88),(R Z162 u20 20)⟩,⟨Z1186,(R Z4971 u103 103),Z1186,Z1186⟩,⟨Z1949,Z6034,Z1949,Z1949⟩,⟨Z2771,(R Z6760 u68 68),Z2771,Z2771⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4114,Z7835,(R u40 (R u16 Z373 16) 40)⟩,⟨Z1358,(R (R Z5251 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2165,Z6228,Z2165,Z2165⟩,⟨(R u60 Z2950 60),(R (R Z6868 u64 64) u68 68),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4386,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1493 93),Z5474,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6442,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7245,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4773 u15 15) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1752,Z5720,Z1752,Z1752⟩,⟨(R u49 Z2532 49),Z6586,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3534,(R Z7507 u88 88),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z7562,(R u65 Z25 65)⟩,⟨(R u29 Z1056 29),Z4822,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1818,(R (R Z5824 u103 103) u107 107),Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6658,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z277,Z3830,Z7734,Z277⟩,⟨(R Z1222 u20 20),(R (R Z5030 u103 103) u107 107),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u40 Z2031 40),Z6092,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2797,(R Z6799 u68 68),Z2797,Z2797⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4218 u15 15) u79 79),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1406,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1406,Z1406⟩,⟨Z2209,Z6284,Z2209,Z2209⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6977 u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4492 u107 107),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1530 93),(R Z5543 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6486 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3335,Z7290,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R Z7632 u64 64),(R u1 Z43 1)⟩,⟨Z1117,(R Z4879 u103 103),Z1117,Z1117⟩,⟨Z1834,(R Z5968 u68 68),Z1834,Z1834⟩,⟨(R u84 Z2661 84),Z6692,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z323,Z3879,Z7761,Z323⟩,⟨Z1307,(R (R Z5217 u15 15) u79 79),Z1307,Z1307⟩,⟨(R u40 Z2047 40),Z6142,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u40 Z2846 40),(R (R Z6827 u68 68) u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4238 u15 15) u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1434 u20 20),(R (R (R Z5299 u15 15) u79 79) u107 107),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2264,Z6382,Z2264,Z2264⟩,⟨(R u60 Z3066 60),(R (R Z7117 u64 64) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4616,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1620 16),Z5606,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2490 49),Z6522,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,Z7346,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R (R Z7659 u64 64) u88 88),(R u1 Z100 1)⟩,⟨Z1148,(R (R (R Z4931 u15 15) u79 79) u107 107),Z1148,Z1148⟩,⟨(R u45 Z1873 45),(R Z6008 u68 68),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2748,(R Z6746 u68 68),Z2748,Z2748⟩⟩,⟨⟨(R u16 Z361 16),(R Z4028 u107 107),Z7792,(R u16 Z361 16)⟩,⟨Z1342,(R (R Z5237 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2136,Z6190,Z2136,Z2136⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6847 u64 64) u68 68),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z565,Z4342,Z565,Z565⟩,⟨(R u29 Z1474 29),Z5441,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6414,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7214 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z926,Z4736,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5657 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z6558,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3493,Z7390,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3793,(R Z7685 u88 88),(R Z166 u20 20)⟩,⟨Z1193,Z4980,Z1193,Z1193⟩,⟨Z1967,Z6050,Z1967,Z1967⟩,⟨Z2775,(R Z6765 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4198 u15 15) u79 79),Z7840,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1368,(R (R Z5256 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2175,Z6240,Z2175,Z2175⟩,⟨(R u60 Z2961 60),(R (R Z6873 u64 64) u68 68),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z581,Z4408,Z581,Z581⟩,⟨(R u93 Z1497 93),(R Z5484 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),(R Z6450 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3305,Z7254,Z3305,Z3305⟩⟩,⟨⟨Z980,(R (R Z4777 u15 15) u79 79),Z980,Z980⟩,⟨Z1756,(R Z5728 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6594,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3546,(R (R Z7511 u64 64) u88 88),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,Z7534,(R u1 Z4 1)⟩,⟨(R u84 Z1030 84),Z4801,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1763,(R Z5739 u107 107),Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z6632,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3803,Z7693,(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),Z4991,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1973 u104 104),Z6064,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2781,(R Z6770 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4204 u15 15) u79 79),(R Z7848 u64 64),(R u65 Z434 65)⟩,⟨Z1380,(R (R (R Z5262 u15 15) u79 79) u107 107),Z1380,Z1380⟩,⟨Z2183,Z6254,Z2183,Z2183⟩,⟨Z2982,(R Z6878 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z594,Z4444,Z594,Z594⟩,⟨(R u29 Z1502 29),Z5516,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),(R Z6460 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7262,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R Z7574 u88 88),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),Z4839,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1823 40),Z5845,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2612 113),Z6668,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3860,Z7739,(R Z294 u78 78)⟩,⟨(R u29 Z1255 29),(R Z5045 u107 107),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2036 40),Z6106,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2817,(R Z6809 u68 68),Z2817,Z2817⟩⟩,⟨⟨Z488,(R (R (R Z4224 u15 15) u79 79) u103 103),Z488,Z488⟩,⟨Z1411,(R (R Z5283 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2242,(R Z6354 u88 88),Z2242,Z2242⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7006,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4553,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u29 Z1554 29),(R Z5562 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6496,Z2435,Z2435⟩,⟨Z3353,(R Z7319 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R Z7641 u88 88),(R u65 Z68 65)⟩,⟨Z1127,Z4896,Z1127,Z1127⟩,⟨Z1846,(R (R Z5982 u68 68) u88 88),Z1846,Z1846⟩,⟨(R Z2675 u124 124),Z6702,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z349 u103 103),Z3884,Z7777,(R Z349 u103 103)⟩,⟨Z1316,(R (R Z5224 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u40 Z2053 40),Z6156,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u40 Z2856 40),(R Z6834 u68 68),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z532,(R (R Z4248 u15 15) u79 79),Z532,Z532⟩,⟨Z1445,Z5418,Z1445,Z1445⟩,⟨(R (R Z2289 u107 107) u124 124),Z6392,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7168,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4644 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5623,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R Z6532 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3427,(R Z7361 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R Z7673 u88 88),(R u65 Z125 65)⟩,⟨Z1158,Z4955,Z1158,Z1158⟩,⟨(R Z1920 u103 103),(R Z6018 u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2756,(R (R Z6752 u68 68) u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4056 u15 15) u79 79),Z7823,(R u40 Z366 40)⟩,⟨Z1348,(R (R Z5242 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2154,Z6206,Z2154,Z2154⟩,⟨(R u113 Z2928 113),(R Z6853 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z570 16),Z4364,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1486 93),Z5459,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6428,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,(R Z7233 u88 88),Z3205,Z3205⟩⟩,⟨⟨Z954,Z4744,Z954,Z954⟩,⟨Z1734,(R Z5682 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R Z6568 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R Z7489 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,Z7553,(R u1 Z18 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4808,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1787,(R Z5764 u103 103),Z1787,Z1787⟩,⟨(R u49 Z2577 49),Z6640,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3817,Z7703,(R u14 Z255 14)⟩,⟨Z1205,Z5005,Z1205,Z1205⟩,⟨(R u40 Z1978 40),Z6078,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2785,(R Z6775 u68 68),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4210 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R (R Z5268 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2187,Z6270,Z2187,Z2187⟩,⟨(R Z2993 u124 124),(R Z6889 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4454,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5527,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2357 109),(R Z6472 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,Z7281,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7593,Z35⟩,⟨Z1099,Z4859,Z1099,Z1099⟩,⟨Z1827,(R Z5954 u68 68),Z1827,Z1827⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3868,Z7750,(R Z298 u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z5210 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2040 40),(R Z6122 u88 88),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2836 u103 103),(R (R Z6819 u68 68) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z500,(R (R (R Z4230 u15 15) u79 79) u107 107),Z500,Z500⟩,⟨Z1416,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1416,Z1416⟩,⟨(R u60 Z2248 60),Z6364,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z7036 u64 64),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4568 u107 107),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5577,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2473,Z6508,Z2473,Z2473⟩,⟨Z3361,(R Z7336 u88 88),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3696,(R Z7648 u88 88),(R Z87 u68 68)⟩,⟨Z1140,(R (R Z4924 u15 15) u79 79),Z1140,Z1140⟩,⟨(R Z1865 u104 104),(R Z5990 u68 68),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2708 113),(R Z6710 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,(R (R Z3983 u15 15) u79 79),Z7782,Z353⟩,⟨Z1328,(R (R Z5228 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2083,(R Z6166 u64 64),Z2083,Z2083⟩,⟨Z2868,(R Z6839 u68 68),Z2868,Z2868⟩⟩,⟨⟨Z546,Z4319,Z546,Z546⟩,⟨(R u84 Z1453 84),Z5426,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2294 u124 124),(R Z6400 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7181,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z908,Z4668,Z908,Z908⟩,⟨(R (R Z1657 u80 80) u88 88),Z5633,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6544,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,(R Z7369 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R Z7678 u88 88),(R u65 Z129 65)⟩,⟨Z1167,Z4961,Z1167,Z1167⟩,⟨(R u40 Z1937 40),(R (R Z6026 u64 64) u68 68),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2764,(R Z6757 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u16 Z370 16),Z4074,(R Z7829 u64 64),(R u16 Z370 16)⟩,⟨Z1355,(R (R Z5248 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2159,Z6216,Z2159,Z2159⟩,⟨Z2942,(R Z6864 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z574,Z4376,Z574,Z574⟩,⟨(R u93 Z1490 93),Z5466,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6436,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,(R (R Z7237 u64 64) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4770 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1749,Z5698,Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6580,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3527,(R Z7503 u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7559,(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),Z4816,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5809,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u49 Z2588 49),(R Z6652 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3825,(R Z7726 u64 64),(R u14 Z267 14)⟩,⟨Z1215,(R Z5015 u107 107),Z1215,Z1215⟩,⟨(R u40 Z1987 40),Z6086,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u63 Z2792 63),(R (R Z6794 u68 68) u88 88),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4214 u15 15) u79 79),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1396,(R (R Z5272 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2198,Z6278,Z2198,Z2198⟩,⟨(R Z2998 u124 124),Z6952,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4476,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5537,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2363 109),(R Z6480 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3327,(R Z7286 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,Z7625,(R u1 Z39 1)⟩,⟨Z1111,Z4872,Z1111,Z1111⟩,⟨(R u40 Z1831 40),(R Z5962 u68 68),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u60 Z2645 60),Z6684,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z316,Z3876,Z7757,Z316⟩,⟨(R u93 Z1293 93),(R (R (R Z5214 u15 15) u79 79) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2044 40),Z6130,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2840,(R (R Z6824 u68 68) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4234 u15 15) u79 79),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1426 60),(R (R Z5294 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2256 60),Z6376,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3060 60),(R Z7114 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4606,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5601,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6516,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3370,(R Z7341 u88 88),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R Z7655 u88 88),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),(R (R Z4928 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z6002 u68 68),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2720 113),(R Z6735 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4004,Z7788,(R u16 Z358 16)⟩,⟨Z1335,(R (R Z5233 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u109 Z2116 109),Z6182,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6844 u68 68),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z562 u107 107),Z4336,(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u29 Z1469 29),Z5436,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6408,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3158,(R Z7187 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z923 84),Z4714,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5645,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6552,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,Z7384,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z163,Z3769,(R Z7682 u88 88),Z163⟩,⟨Z1187,(R Z4973 u107 107),Z1187,Z1187⟩,⟨Z1956,Z6038,Z1956,Z1956⟩,⟨Z2772,(R Z6761 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4116,(R Z7836 u64 64),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1359,(R (R (R Z5252 u15 15) u79 79) u107 107),Z1359,Z1359⟩,⟨Z2166,(R Z6230 u64 64),Z2166,Z2166⟩,⟨Z2956,(R Z6869 u68 68),Z2956,Z2956⟩⟩,⟨⟨(R u16 Z578 16),Z4388,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1494 93),Z5476,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6444,Z2329,Z2329⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7246,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4774 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1753,(R Z5725 u103 103),Z1753,Z1753⟩,⟨(R u113 Z2549 113),Z6588,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3536,(R Z7508 u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7563 u64 64),(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),Z4829,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u40 Z1819 40),(R Z5828 u103 103),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2602 113),Z6660,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3837,Z7735,Z283⟩,⟨(R Z1224 u20 20),(R Z5031 u103 103),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2032 40),Z6094,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u63 Z2802 63),(R Z6802 u68 68),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z475,(R (R Z4219 u15 15) u79 79),Z475,Z475⟩,⟨Z1407,(R (R Z5278 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2210,Z6286,Z2210,Z2210⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6980 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4494,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u93 Z1531 93),Z5547,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),(R Z6488 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3337,(R Z7291 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R Z7636 u88 88),(R u1 Z44 1)⟩,⟨Z1118,(R Z4881 u103 103),Z1118,Z1118⟩,⟨(R u40 Z1835 40),(R Z5974 u68 68),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u84 Z2664 84),Z6694,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z329,Z3880,(R Z7762 u64 64),Z329⟩,⟨Z1309,(R (R Z5218 u15 15) u79 79),Z1309,Z1309⟩,⟨(R u40 Z2048 40),Z6146,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2847,(R (R (R Z6828 u64 64) u68 68) u88 88),Z2847,Z2847⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4239 u15 15) u79 79),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1440,(R (R (R Z5301 u15 15) u79 79) u107 107),Z1440,Z1440⟩,⟨Z2279,Z6384,Z2279,Z2279⟩,⟨(R u60 Z3067 60),Z7138,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4626 u103 103) u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1623 16),Z5608,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2491 49),Z6524,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3385,Z7349,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,(R Z7668 u88 88),(R u1 Z101 1)⟩,⟨Z1149,(R (R Z4932 u15 15) u79 79),Z1149,Z1149⟩,⟨(R u45 Z1879 45),(R Z6010 u68 68),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2749,(R (R Z6747 u64 64) u68 68),Z2749,Z2749⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4033,(R Z7796 u64 64),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1343,(R (R Z5238 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2145,Z6194,Z2145,Z2145⟩,⟨Z2893,(R Z6849 u68 68),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z566 16),Z4350,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1477 29),Z5443,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6416,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7227 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z928,Z4738,Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5658,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6560,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,(R Z7391 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3794,(R (R Z7686 u64 64) u88 88),(R Z167 u20 20)⟩,⟨Z1194,(R Z4983 u103 103),Z1194,Z1194⟩,⟨Z1968,(R Z6054 u88 88),Z1968,Z1968⟩,⟨Z2776,(R Z6766 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R Z4199 u15 15) u79 79),Z7844,(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1369,(R (R Z5258 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2176,Z6242,Z2176,Z2176⟩,⟨(R u60 Z2962 60),(R Z6874 u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4422,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1498 93),Z5489,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6452 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3306,Z7255,Z3306,Z3306⟩⟩,⟨⟨Z988,(R (R (R Z4778 u15 15) u79 79) u107 107),Z988,Z988⟩,⟨Z1759,(R Z5732 u107 107),Z1759,Z1759⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3547,Z7520,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,Z7535,(R u1 Z8 1)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z4803,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1765,Z5743,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6634,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,Z7694,(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R Z4994 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1974 u104 104),Z6066,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2782,(R Z6772 u68 68),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4206 u15 15) u79 79),Z7849,(R u65 Z440 65)⟩,⟨Z1382,(R (R Z5263 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2184,Z6256,Z2184,Z2184⟩,⟨Z2989,(R Z6879 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z595,(R Z4446 u107 107),Z595,Z595⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5522,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6466 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3314 u127 127),Z7263,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R Z7576 u88 88),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),Z4840,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1824 40),Z5848,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2613 113),(R Z6670 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3861,(R Z7740 u64 64),(R Z295 u78 78)⟩,⟨(R u29 Z1260 29),Z5049,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 Z2037 40),Z6114,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2820,(R Z6811 u68 68),Z2820,Z2820⟩⟩,⟨⟨Z489,(R (R Z4226 u15 15) u79 79),Z489,Z489⟩,⟨Z1412,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1412,Z1412⟩,⟨Z2243,(R Z6356 u88 88),Z2243,Z2243⟩,⟨(R (R Z3047 u124 124) u127 127),Z7017,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4556,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u29 Z1555 29),Z5567,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u40 (R u16 Z2450 16) 40),Z6498,(R u40 (R u16 Z2450 16) 40),(R u40 (R u16 Z2450 16) 40)⟩,⟨Z3355,Z7323,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,(R (R Z7642 u64 64) u88 88),(R u65 Z69 65)⟩,⟨Z1131,Z4899,Z1131,Z1131⟩,⟨Z1847,(R (R Z5984 u68 68) u88 88),Z1847,Z1847⟩,⟨Z2681,Z6704,Z2681,Z2681⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3885,Z7778,(R (R Z350 u79 79) u103 103)⟩,⟨Z1321,(R (R Z5225 u15 15) u79 79),Z1321,Z1321⟩,⟨(R u40 Z2054 40),Z6158,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u40 Z2859 40),(R Z6835 u68 68),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R Z533 u15 15),Z4314,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u84 Z1447 84),Z5419,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R Z2291 u107 107) u124 124),Z6394,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7172 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4652 u107 107),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1654 u88 88),(R Z5627 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2508 113),Z6534,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,Z7363,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R Z7674 u88 88),(R u65 Z126 65)⟩,⟨Z1160,Z4956,Z1160,Z1160⟩,⟨Z1924,(R Z6020 u68 68),Z1924,Z1924⟩,⟨Z2757,(R Z6753 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z367 16),Z4062,Z7825,(R u16 Z367 16)⟩,⟨Z1349,(R (R Z5243 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2156,Z6210,Z2156,Z2156⟩,⟨(R u113 Z2933 113),(R Z6854 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z571 16),Z4370,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1487 93),Z5460,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6430,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,(R Z7234 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R Z957 u20 20),Z4747,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1735,Z5688,Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6574,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3503,Z7499,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z7555,(R u65 Z19 65)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z4809,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1788,(R Z5792 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2578 49),Z6644,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3818,(R Z7704 u64 64),(R u14 Z261 14)⟩,⟨Z1209,(R Z5006 u107 107),Z1209,Z1209⟩,⟨(R u40 Z1982 40),Z6080,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2786,(R Z6776 u68 68),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4211 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,(R (R (R Z5269 u15 15) u79 79) u103 103),Z1392,Z1392⟩,⟨Z2188,Z6272,Z2188,Z2188⟩,⟨(R Z2994 u124 124),Z6930,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4462,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u29 Z1507 29),Z5528,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),(R Z6474 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,Z7283,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7598,(R u1 Z36 1)⟩,⟨Z1106,Z4864,Z1106,Z1106⟩,⟨Z1828,(R Z5956 u68 68),Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6678,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3873,Z7752,(R Z299 u78 78)⟩,⟨(R u93 Z1286 93),(R (R Z5211 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2041 40),(R Z6124 u88 88),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6820 u68 68) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z501,(R (R (R Z4231 u15 15) u79 79) u107 107),Z501,Z501⟩,⟨(R u60 Z1417 60),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2250 60),Z6366,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3051 u107 107) u127 127),Z7066,(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4590 u103 103),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5579,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2482 u104 104),Z6510,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3365,(R Z7337 u88 88),Z3365,Z3365⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R (R Z7651 u64 64) u88 88),Z88⟩,⟨Z1141,(R (R Z4925 u15 15) u79 79),Z1141,Z1141⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5992 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2713 113),(R Z6712 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,(R (R Z3984 u15 15) u79 79),Z7784,Z354⟩,⟨Z1329,(R (R (R Z5229 u15 15) u79 79) u107 107),Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z6170,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2871,(R Z6841 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R Z559 u79 79),Z4322,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u84 Z1456 84),Z5427,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2297 45),(R Z6402 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7183,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4686 u107 107),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5636,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6546,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,Z7379,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R Z7679 u88 88),(R u65 Z130 65)⟩,⟨Z1170,Z4962,Z1170,Z1170⟩,⟨(R u40 Z1940 40),(R (R Z6028 u64 64) u68 68),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2768,(R Z6758 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z4094,(R Z7832 u64 64),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1356,(R (R Z5249 u15 15) u79 79),Z1356,Z1356⟩,⟨Z2162,Z6218,Z2162,Z2162⟩,⟨Z2946,(R Z6865 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z575,Z4382,Z575,Z575⟩,⟨(R u93 Z1491 93),Z5469,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z6438,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7241,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4771 u15 15) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1750,(R Z5717 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z6582,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3528,(R Z7505 u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7560 u64 64),(R u65 Z23 65)⟩,⟨(R u29 Z1050 29),Z4817,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1814 u103 103),(R Z5821 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),Z6654,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z270,Z3826,Z7728,Z270⟩,⟨Z1216,(R Z5023 u107 107),Z1216,Z1216⟩,⟨Z1996,Z6088,Z1996,Z1996⟩,⟨(R u63 Z2795 63),(R Z6796 u68 68),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4215 u15 15) u79 79),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1400,(R (R Z5273 u15 15) u79 79),Z1400,Z1400⟩,⟨Z2199,Z6280,Z2199,Z2199⟩,⟨Z2999,(R Z6973 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4486,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z5538,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,(R Z6482 u88 88),Z2382,Z2382⟩,⟨Z3328,Z7288,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R Z7626 u64 64),(R u1 Z41 1)⟩,⟨Z1114,Z4874,Z1114,Z1114⟩,⟨Z1832,(R Z5964 u68 68),Z1832,Z1832⟩,⟨(R Z2651 u20 20),(R Z6688 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z321 u15 15),Z3877,(R Z7758 u64 64),(R Z321 u15 15)⟩,⟨(R u93 Z1299 93),(R (R Z5215 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2045 40),Z6132,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u40 Z2843 40),(R (R Z6825 u68 68) u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4235 u15 15) u79 79),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1429 60),(R (R Z5296 u15 15) u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2258 60),Z6378,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3061 60),(R Z7115 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4608,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5602 u107 107),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6518,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3373,(R (R Z7342 u64 64) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R Z7656 u88 88),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z4929 u15 15) u79 79) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z6004 u68 68),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2731,(R (R Z6736 u68 68) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z359,Z4016,Z7789,Z359⟩,⟨Z1336,(R (R Z5235 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u109 Z2128 109),Z6184,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6845 u68 68),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R Z4338 u103 103),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,⟨(R u29 Z1470 29),Z5438,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z6410,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7203 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z924 84),Z4716,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5648,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6554,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,Z7386,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3773,(R Z7683 u88 88),(R Z164 u20 20)⟩,⟨Z1190,Z4974,Z1190,Z1190⟩,⟨Z1957,Z6046,Z1957,Z1957⟩,⟨Z2773,(R Z6762 u68 68),Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z4194 u15 15) u79 79),Z7838,(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1360,(R (R Z5253 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2170,(R Z6232 u64 64),Z2170,Z2170⟩,⟨(R u60 Z2958 60),(R Z6871 u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z579,(R Z4392 u103 103),Z579,Z579⟩,⟨(R u93 Z1495 93),Z5479,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),(R Z6446 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7248,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4775 u15 15) u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1754,(R (R Z5726 u103 103) u107 107),Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z6590,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3540,(R Z7509 u88 88),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7565 u64 64),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R Z4830 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,(R Z5830 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2603 113),Z6662,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z285,Z3854,Z7736,Z285⟩,⟨(R Z1226 u20 20),(R Z5032 u103 103),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2033 40),Z6096,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z2805 63),(R (R Z6805 u64 64) u68 68),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4220 u15 15) u79 79),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1408,(R (R (R Z5279 u15 15) u79 79) u107 107),Z1408,Z1408⟩,⟨Z2212,Z6288,Z2212,Z2212⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6981 u64 64) u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4498,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u93 Z1533 93),Z5555,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6490 u64 64) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3339,(R Z7292 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R Z7638 u88 88),(R u1 Z45 1)⟩,⟨Z1119,Z4887,Z1119,Z1119⟩,⟨(R u40 Z1836 40),(R Z5976 u68 68),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u84 Z2667 84),Z6696,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z332,Z3881,Z7763,Z332⟩,⟨Z1310,(R (R Z5220 u15 15) u79 79),Z1310,Z1310⟩,⟨(R u40 Z2049 40),Z6148,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u40 Z2850 40),(R Z6829 u68 68),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z512,(R (R Z4240 u15 15) u79 79),Z512,Z512⟩,⟨(R u84 Z1441 84),(R (R Z5303 u15 15) u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2281,Z6386,Z2281,Z2281⟩,⟨(R u60 Z3068 60),Z7154,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4627 u103 103) u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1628 u64 64),Z5612,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2494 49),Z6526,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3413,(R Z7352 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3725,(R Z7669 u88 88),(R u1 Z102 1)⟩,⟨Z1153,(R (R Z4933 u15 15) u79 79),Z1153,Z1153⟩,⟨(R u45 Z1886 45),(R Z6012 u68 68),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2750,(R Z6748 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R u40 Z363 40),Z4044,Z7818,(R u40 Z363 40)⟩,⟨Z1344,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1344,Z1344⟩,⟨Z2150,Z6196,Z2150,Z2150⟩,⟨(R u49 Z2895 49),(R Z6850 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z567,Z4354,Z567,Z567⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5445,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2317 109),Z6422,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3183 u61 61),(R Z7228 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z934,Z4740,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5666 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6562,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3496,Z7393,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3795,(R (R Z7687 u64 64) u88 88),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),Z4984,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,Z6058,Z1969,Z1969⟩,⟨Z2777,(R (R Z6767 u68 68) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R Z4200 u15 15) u79 79),(R Z7845 u64 64),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1374,(R (R Z5259 u15 15) u79 79),Z1374,Z1374⟩,⟨Z2177,Z6244,Z2177,Z2177⟩,⟨Z2965,(R Z6875 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z583 16),Z4434,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1499 93),(R Z5494 u107 107),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),(R Z6454 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3310,(R Z7256 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4779 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1760,Z5733,Z1760,Z1760⟩,⟨(R u113 Z2554 113),(R Z6598 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3550,Z7522,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,Z7547,(R u1 Z9 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4804,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1770,Z5754,Z1770,Z1770⟩,⟨Z2575,Z6636,Z2575,Z2575⟩⟩,⟨⟨Z244,Z3813,(R Z7696 u64 64),Z244⟩,⟨Z1203,(R Z4996 u107 107),Z1203,Z1203⟩,⟨Z1975,Z6068,Z1975,Z1975⟩,⟨Z2783,(R Z6773 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4207 u15 15) u79 79),(R Z7851 u64 64),(R u65 Z441 65)⟩,⟨Z1383,(R (R Z5264 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2185,Z6258,Z2185,Z2185⟩,⟨Z2990,(R (R Z6880 u64 64) u68 68),Z2990,Z2990⟩⟩,⟨⟨Z601,(R Z4448 u107 107),Z601,Z601⟩,⟨(R u29 Z1504 29),(R Z5524 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6468 u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7264 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7584,(R u65 Z32 65)⟩,⟨Z1095,(R Z4851 u103 103),Z1095,Z1095⟩,⟨(R u40 Z1825 40),(R Z5853 u107 107),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2614 113),(R Z6672 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z296,Z3864,Z7748,Z296⟩,⟨(R u29 Z1261 29),(R (R Z5208 u15 15) u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u40 Z2038 40),Z6116,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6814 u68 68),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z495,(R (R Z4227 u15 15) u79 79),Z495,Z495⟩,⟨Z1413,(R (R (R (R Z5286 u15 15) u79 79) u103 103) u107 107),Z1413,Z1413⟩,⟨(R u60 Z2245 60),Z6358,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7029,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4558 u103 103),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5572 u107 107),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6500,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3357,(R Z7331 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R Z7643 u88 88),(R u65 Z70 65)⟩,⟨Z1138,(R (R Z4922 u15 15) u79 79),Z1138,Z1138⟩,⟨Z1852,(R Z5986 u68 68),Z1852,Z1852⟩,⟨(R u49 Z2682 49),(R Z6706 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3886,Z7780,(R (R Z351 u79 79) u103 103)⟩,⟨Z1322,(R (R Z5226 u15 15) u79 79),Z1322,Z1322⟩,⟨(R u40 Z2055 40),Z6162,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z2862 u64 64),(R Z6836 u68 68),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z536,Z4316,Z536,Z536⟩,⟨(R u84 Z1450 84),Z5421,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R Z2292 u107 107) u124 124),Z6396,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨(R u60 Z3076 60),(R Z7176 u88 88),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R Z906 u20 20),Z4654,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1655 u80 80),(R Z5630 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2509 113),Z6536,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,Z7364,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R Z7676 u88 88),(R u65 Z127 65)⟩,⟨Z1161,Z4957,Z1161,Z1161⟩,⟨(R u40 Z1925 40),(R Z6022 u68 68),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2762,(R Z6754 u68 68),Z2762,Z2762⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z4066,(R Z7826 u64 64),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1353,(R (R Z5245 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2157,Z6212,Z2157,Z2157⟩,⟨(R u113 Z2934 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z572 16),Z4374,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1488 93),Z5464,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6432,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,(R Z7235 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z959 u20 20),Z4749,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1736,(R Z5693 u107 107),Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6576,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,(R Z7501 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7556 u64 64),(R u65 Z20 65)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z4811,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1789,(R Z5802 u107 107),Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6646,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3821,Z7714,(R u14 Z262 14)⟩,⟨Z1210,Z5008,Z1210,Z1210⟩,⟨(R u40 Z1983 40),Z6082,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2787,(R Z6777 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z455,(R (R Z4212 u15 15) u79 79),Z455,Z455⟩,⟨Z1394,(R (R Z5270 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2193,Z6274,Z2193,Z2193⟩,⟨(R Z2995 u124 124),(R Z6947 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z615 u68 68),Z4464,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5533,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2360 109),(R Z6476 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,Z7284,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R Z7604 u64 64),(R u1 Z37 1)⟩,⟨Z1107,(R Z4868 u103 103),Z1107,Z1107⟩,⟨(R u40 Z1829 40),(R Z5958 u68 68),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2628,Z6680,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3874,(R Z7753 u64 64),Z300⟩,⟨(R u93 Z1287 93),(R (R Z5212 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2042 40),Z6126,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6822 u68 68) u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z505,(R (R (R Z4232 u15 15) u79 79) u107 107),Z505,Z505⟩,⟨(R u60 Z1420 60),(R (R (R Z5292 u15 15) u79 79) u107 107),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2252 60),Z6368,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3054 60),(R Z7067 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R Z4592 u103 103),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u93 Z1580 93),Z5587,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6512,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3366,(R Z7338 u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R Z7653 u88 88),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),(R (R Z4926 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5994 u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2714 113),(R (R Z6719 u68 68) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z356,Z3990,Z7785,Z356⟩,⟨Z1330,(R (R Z5230 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u45 Z2096 45),Z6172,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2877,(R Z6842 u68 68),Z2877,Z2877⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4330,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨(R Z1462 u124 124),Z5433,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2298 45),(R Z6404 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7184,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4688 u107 107),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5638 u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6548,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,Z7381,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3765,(R Z7680 u88 88),(R Z139 u68 68)⟩,⟨Z1172,Z4968,Z1172,Z1172⟩,⟨Z1943,Z6030,Z1943,Z1943⟩,⟨Z2769,(R Z6759 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u40 Z372 40),Z4096,Z7833,(R u40 Z372 40)⟩,⟨Z1357,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1357,Z1357⟩,⟨Z2164,Z6220,Z2164,Z2164⟩,⟨(R u60 Z2949 60),(R Z6867 u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4384,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1492 93),(R Z5473 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z6440,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7243,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4772 u15 15) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1751,Z5718,Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z6584,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3531,(R Z7506 u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,Z7561,(R u65 Z24 65)⟩,⟨(R u29 Z1051 29),(R Z4818 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5823 u103 103) u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u49 Z2590 49),Z6656,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z276,Z3829,(R Z7732 u64 64),Z276⟩,⟨Z1217,Z5025,Z1217,Z1217⟩,⟨Z2003,Z6090,Z2003,Z2003⟩,⟨(R u63 Z2796 63),(R Z6797 u68 68),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4216 u15 15) u79 79),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1403,(R (R Z5275 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2204,Z6282,Z2204,Z2204⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6975 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4490 u107 107),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z5542,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),(R Z6484 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,(R Z7289 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,Z7628,(R u1 Z42 1)⟩,⟨Z1116,(R Z4876 u103 103),Z1116,Z1116⟩,⟨Z1833,(R Z5966 u68 68),Z1833,Z1833⟩,⟨Z2660,Z6690,Z2660,Z2660⟩⟩,⟨⟨(R Z322 u15 15),Z3878,Z7759,(R Z322 u15 15)⟩,⟨Z1304,(R (R (R Z5216 u15 15) u79 79) u107 107),Z1304,Z1304⟩,⟨(R u40 Z2046 40),Z6134,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2844,(R (R Z6826 u68 68) u88 88),Z2844,Z2844⟩⟩,⟨⟨Z509,(R (R Z4236 u15 15) u79 79),Z509,Z509⟩,⟨(R u60 Z1432 60),(R (R (R Z5298 u15 15) u79 79) u107 107),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2262 60),Z6380,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3062 60),(R Z7116 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4614,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5603,Z1606,Z1606⟩,⟨(R (R Z2487 u80 80) u104 104),Z6520,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3375,Z7344,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R Z7658 u88 88),(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),(R (R Z4930 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1871,(R Z6006 u68 68),Z1871,Z1871⟩,⟨Z2734,(R Z6745 u68 68),Z2734,Z2734⟩⟩,⟨⟨(R u40 Z360 40),(R Z4020 u103 103),(R Z7790 u64 64),(R u40 Z360 40)⟩,⟨Z1337,(R (R Z5236 u15 15) u79 79),Z1337,Z1337⟩,⟨(R Z2133 u107 107),(R Z6186 u88 88),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6846 u68 68),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z4340 u103 103),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R u29 Z1473 29),Z5439,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6412,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7212,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4734 u15 15) u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z6556,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R Z7387 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3774,(R (R Z7684 u64 64) u88 88),(R Z165 u20 20)⟩,⟨Z1191,Z4979,Z1191,Z1191⟩,⟨Z1960,Z6048,Z1960,Z1960⟩,⟨Z2774,(R (R Z6763 u64 64) u68 68),Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z4196 u15 15) u79 79),(R Z7839 u64 64),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1362,(R (R Z5254 u15 15) u79 79),Z1362,Z1362⟩,⟨Z2174,Z6238,Z2174,Z2174⟩,⟨(R u60 Z2959 60),(R Z6872 u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z580,Z4394,Z580,Z580⟩,⟨(R u93 Z1496 93),(R Z5483 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R Z6448 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3304,Z7251,Z3304,Z3304⟩⟩,⟨⟨Z979,(R (R (R Z4776 u15 15) u79 79) u103 103),Z979,Z979⟩,⟨Z1755,(R Z5727 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6592,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3545,(R Z7510 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7566 u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z4831,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,(R Z5839 u107 107),Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z6664,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z286,Z3858,Z7737,Z286⟩,⟨(R Z1227 u20 20),Z5037,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2034 40),(R Z6098 u64 64),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z2807 63),(R (R Z6806 u68 68) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u14 Z478 14),(R (R (R Z4222 u15 15) u79 79) u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1409,(R (R Z5280 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2213,Z6350,Z2213,Z2213⟩,⟨(R u60 Z3009 60),Z6990,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4506,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u93 Z1535 93),(R (R Z5560 u103 103) u107 107),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6492 u64 64) u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3351,(R Z7308 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R Z7639 u88 88),(R u65 Z66 65)⟩,⟨Z1120,(R Z4890 u107 107),Z1120,Z1120⟩,⟨(R u40 Z1837 40),(R Z5978 u68 68),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u84 Z2670 84),(R Z6698 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z347 u79 79),Z3882,(R Z7765 u64 64),(R Z347 u79 79)⟩,⟨Z1311,(R (R Z5222 u15 15) u79 79),Z1311,Z1311⟩,⟨(R u40 Z2050 40),Z6150,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2852 40),(R Z6830 u68 68),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z522,(R (R Z4246 u15 15) u79 79),Z522,Z522⟩,⟨Z1442,(R (R Z5305 u15 15) u79 79),Z1442,Z1442⟩,⟨Z2283,Z6388,Z2283,Z2283⟩,⟨(R u60 Z3072 60),Z7158,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z883,(R Z4636 u103 103),Z883,Z883⟩,⟨Z1639,Z5620,Z1639,Z1639⟩,⟨(R u49 Z2505 49),Z6528,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,Z7353,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R Z7671 u88 88),(R u1 Z103 1)⟩,⟨Z1154,(R (R Z4935 u15 15) u79 79),Z1154,Z1154⟩,⟨(R u109 Z1905 109),(R Z6014 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2753,(R Z6750 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4054 u15 15) u79 79),Z7819,(R u16 Z364 16)⟩,⟨Z1345,(R (R Z5240 u15 15) u79 79),Z1345,Z1345⟩,⟨Z2151,Z6198,Z2151,Z2151⟩,⟨(R Z2916 u61 61),(R Z6851 u68 68),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z568,Z4356,Z568,Z568⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6424,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3195,(R Z7229 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z936,Z4741,Z936,Z936⟩,⟨Z1712,Z5675,Z1712,Z1712⟩,⟨Z2522,Z6564,Z2522,Z2522⟩,⟨Z3498,(R Z7394 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z218 u13 13),Z3799,Z7688,(R Z218 u13 13)⟩,⟨(R Z1196 u88 88),Z4986,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1971 u104 104),Z6060,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2778,(R Z6768 u68 68),Z2778,Z2778⟩⟩,⟨⟨Z406,(R (R Z4202 u15 15) u79 79),Z7846,Z406⟩,⟨Z1375,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1375,Z1375⟩,⟨Z2178,(R Z6246 u88 88),Z2178,Z2178⟩,⟨Z2978,(R Z6876 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z584 16),Z4436,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1500,Z5499,Z1500,Z1500⟩,⟨(R u45 Z2335 45),(R Z6456 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7259,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4780 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1761,Z5734,Z1761,Z1761⟩,⟨(R u113 Z2555 113),(R Z6600 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3551,Z7527,Z3551,Z3551⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39000 ok39000)
