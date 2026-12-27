import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s24767 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 548880) (lf 155653) (lf 155653)) (node (lf 11142328850567594819598) (lf 9371864819434403758126) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 794697) (lf 8707836055084459556872) (lf 794697) (lf 794697)) (lf 16175194349)) (node (node (lf 110512261111941) (lf 1008918479804039244) (lf 110512261111941) (lf 110512261111941)) (node (lf 11437512784544503480342) (lf 139650862661696) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1117015867454570696) (lf 130851279847436) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 66528440393833)) (node (node (lf 1237015) (lf 1144013269854748688) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 1130481580922486792) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 9076545764274534137878) (lf 1925283) (lf 1925283)) (lf 3326217)) (node (node (lf 30239724216359) (lf 138548935098396) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 16846094424) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803273) (lf 1062957276547874884) (lf 136905372803273) (lf 136905372803273)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 1008913529384468508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16107552936) (lf 8265042163909842763828) (lf 16107552936) (lf 16107552936)) (node (lf 1089988771729391762) (lf 6124985642184786214924) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 13724936103172250681396)) (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (node (lf 101717107974313) (lf 136352864600136) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 9002749776382260445198) (lf 2056395) (lf 2056395)) (lf 1121531563521933496)) (node (node (lf 1261056275651919880) (lf 1008918473160097808) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 175926223028284) (lf 1130494775330652172) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 127553416003606) (lf 15638241477) (lf 15638241477)) (lf 3490077)) (node (node (lf 8486322024707295297670) (lf 7379517376979811090472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906183) (lf 7969624018563054534664) (lf 128107668906183) (lf 128107668906183)) (node (lf 15772246187) (lf 15973417070) (lf 15772246187) (lf 15772246187)) (lf 3162467))) (node (node (node (lf 11074117765) (lf 900815587817930787) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412517) (lf 7896107283534492270646) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415315) (lf 9076473701182937939980) (lf 135804250415315) (lf 135804250415315)) (lf 2023543)) (node (node (lf 3154255887) (lf 819740897712504848) (lf 3154255887) (lf 3154255887)) (node (lf 417835) (lf 9371909871923351961676) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 135249460641806) (lf 6510338135) (lf 6510338135)) (lf 114852565098911132447113276)) (node (node (lf 14832345229) (lf 1144050653250650128) (lf 14832345229) (lf 14832345229)) (node (lf 11953940561512800755778) (lf 1130538755930636302) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449927719) (lf 7969876235535350530084) (lf 7449927719) (lf 7449927719)) (lf 3359023)) (node (node (lf 12416524453) (lf 8265060171711282511912) (lf 12416524453) (lf 12416524453)) (node (lf 5167996997) (lf 828744803935240200) (lf 5167996997) (lf 5167996997)) (node (lf 9298240007368016167116) (lf 8707908146763358076998) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309941))) (node (node (node (lf 10134560903) (lf 12886237248) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025301) (lf 9150593966940080570422) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 1071957875780075532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775440087)) (node (node (lf 10134659219) (lf 1144006672784883728) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 139654083887216) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095064) (lf 7305793440084505690132) (lf 123709958095064) (lf 123709958095064)) (lf 1148555360443547838)) (node (node (lf 417827) (lf 9150404801462079504412) (lf 417827) (lf 417827)) (node (lf 118210990497927) (lf 134152767569947) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487820872) (lf 135250937036836) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375425)) (node (node (lf 7315218445) (lf 8264952088618760306734) (lf 7315218445) (lf 7315218445)) (node (lf 1062962225558880396) (lf 1044936277747367944) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140203907735783) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 138549404860432) (lf 1138821) (lf 1138821)) (node (lf 12819226791) (lf 8265105211006091182126) (lf 12819226791) (lf 12819226791)) (node (lf 794641) (lf 127552476479496) (lf 794641) (lf 794641)) (lf 7986913395)) (node (node (lf 900812293645844612) (lf 1144026468625399884) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101717107859607) (lf 8855446067257749012544) (lf 101717107859607) (lf 101717107859607)) (node (lf 778323) (lf 828743704826249230) (lf 778323) (lf 778323)) (lf 1693419988264583256)) (node (node (lf 10256777044238822162438) (lf 1080963973643681808) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341871) (lf 1130494775062216712) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1044936278686892054) (lf 1876069) (lf 1876069)) (lf 3375377)) (node (node (lf 88859811120682653817520134) (lf 9150548916650155622428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028805) (lf 1130534364192292972) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579048063176) (lf 1062958376059502662) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162451))) (node (node (node (lf 2483101701) (lf 1135014318951071772) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 131953475846196) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 7969660049559096819724) (lf 65426915254343) (lf 65426915254343)) (lf 136905641320629)) (node (node (lf 42333143965709) (lf 1080987068958376032) (lf 42333143965709) (lf 42333143965709)) (node (lf 136902151184565) (lf 9371909869724328706120) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389402717) (lf 8781397854696597929998) (lf 8389402717) (lf 8389402717)) (lf 1121530463204868280)) (node (node (lf 237595) (lf 1144026463994478608) (lf 237595) (lf 237595)) (node (lf 21475369020) (lf 1130511268005314572) (lf 21475369020) (lf 21475369020)) (node (lf 15906676901) (lf 135249997512726) (lf 15906676901) (lf 15906676901)) (lf 3309861)) (node (node (lf 57727112241161) (lf 105564391079976) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 5534662808028219293704) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930637) (lf 8560181070686570725444) (lf 68727060930637) (lf 68727060930637)) (lf 3342691))) (node (node (node (lf 13221798021) (lf 1080959579020197934) (lf 13221798021) (lf 13221798021)) (node (lf 11363716799950764785700) (lf 7896125297933001785398) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804250415303) (lf 7305649320498383061004) (lf 135804250415303) (lf 135804250415303)) (lf 69827109511223)) (node (node (lf 11745222791) (lf 10469212176) (lf 11745222791) (lf 11745222791)) (node (lf 1548459) (lf 9372062994310682837068) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 7231862348601457147924) (lf 8523604055) (lf 8523604055)) (lf 1139548160517701820)) (node (node (lf 1826967) (lf 8264898035527627112476) (lf 1826967) (lf 1826967)) (node (lf 125907840344261) (lf 16845553686) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 8781541981979301953572) (lf 16040927463) (lf 16040927463)) (lf 3391797)) (node (node (lf 12416524425) (lf 123156577386536) (lf 12416524425) (lf 12416524425)) (node (lf 5167947789) (lf 82472499068936) (lf 5167947789) (lf 5167947789)) (node (lf 1135037413930598604) (lf 8707908156658962727000) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3277175))) (node (node (node (lf 11208351879) (lf 1008911880586788928) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759972) (lf 9372080996614564446262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901719) (lf 7969876222341210996748) (lf 8120901719) (lf 8120901719)) (lf 140204310421687)) (node (node (lf 14161207443) (lf 900815587817930768) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 8855446079352376918102) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 7969885233938512265236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3187075)) (node (node (lf 1466531) (lf 9150449837458353291292) (lf 1466531) (lf 1466531)) (node (lf 963880284776317062) (lf 2056376) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751488355205487591464) (lf 1107986674543935526) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3506497)) (node (node (lf 1351139264657915916) (lf 8264961095818015064110) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 614471) (lf 12349145096) (lf 614471) (lf 614471)) (lf 140203773452463) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 864780749122306076) (lf 1138823) (lf 1138823)) (node (lf 131403384971407) (lf 9298167915131978907694) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510190609) (lf 130851011411976) (lf 6510190609) (lf 6510190609)) (lf 16577880275)) (node (node (lf 80396297311661228071944203) (lf 16107724912) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 135801968320663) (lf 9372062987713613070400) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 82472901722126) (lf 1810643) (lf 1810643)) (lf 136905775456473)) (node (node (lf 14429642887) (lf 12885426192) (lf 14429642887) (lf 14429642887)) (node (lf 12819292335) (lf 1130531058946473992) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 12349259798) (lf 7047258149) (lf 7047258149)) (lf 3375385)) (node (node (lf 127005338443943) (lf 9298167905236374257692) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 1130538762373087342) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579047833768) (lf 1044953873154637912) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391835))) (node (node (node (lf 2483200005) (lf 900812295390167080) (lf 2483200005) (lf 2483200005)) (node (lf 12282405043) (lf 9298167918430513791028) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003799) (lf 9076464693983683182604) (lf 65426781003799) (lf 65426781003799)) (lf 136905641205941)) (node (node (lf 112710479093899) (lf 1144037461594194016) (lf 112710479093899) (lf 112710479093899)) (node (lf 1116994424628740264) (lf 9372081006510169096264) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8389369885) (lf 1098979473678565390) (lf 8389369885) (lf 8389369885)) (lf 2072827)) (node (node (lf 51129237020685) (lf 16643981328) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 1130493675953225742) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 8707610890496253411364) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260711)) (node (node (lf 101716168335525) (lf 109962437656616) (lf 101716168335525) (lf 101716168335525)) (node (lf 972888033719779464) (lf 8559928836122088685576) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016824881924623630630988) (lf 8707836088069808390212) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3260777))) (node (node (node (lf 2617319431) (lf 1008905283517022260) (lf 2617319431) (lf 2617319431)) (node (lf 134702591025331) (lf 123157516910646) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 828753600296828940) (lf 118211661586583) (lf 118211661586583)) (lf 69826975031351)) (node (node (lf 1140973577) (lf 1134992876326060048) (lf 1140973577) (lf 1140973577)) (node (lf 2056383) (lf 138552827412566) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 828753600833699860) (lf 1843423) (lf 1843423)) (lf 14093884496544902529118)) (node (node (lf 122058542596238) (lf 8264925057125391384604) (lf 122058542596238) (lf 122058542596238)) (node (lf 918844288368394372) (lf 16845668388) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577847527) (lf 8560262117887677497380) (lf 16577847527) (lf 16577847527)) (lf 3424567)) (node (node (lf 8560118005452542083208) (lf 139649252048936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 112713566560397) (lf 90169080578056) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 135254426697816) (lf 69826572574767) (lf 69826572574767)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 1135012670153392192) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424645268) (lf 8265060184905422045248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691900407449987498056) (lf 108861046964236) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 140204310192311)) (node (node (lf 3557007381) (lf 1116988373152940048) (lf 3557007381) (lf 3557007381)) (node (lf 12953559221) (lf 9372026971011221946454) (lf 12953559221) (lf 12953559221)) (node (lf 1876163) (lf 118757188632596) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 99517145063557) (lf 112160655638556) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 1130537660042870852) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 118758396592166) (lf 136904835915977) (lf 136904835915977)) (lf 3195205)) (node (node (lf 25841409253391) (lf 9371810776238875213870) (lf 25841409253391) (lf 25841409253391)) (node (lf 581647) (lf 8707745983091911983112) (lf 581647) (lf 581647)) (lf 1144046262788341934) (lf 92369915805712)))) (node (node (node (node (lf 1204363) (lf 10940022812) (lf 1204363) (lf 1204363)) (node (lf 16174669993) (lf 8264961099116549947444) (lf 16174669993) (lf 16174669993)) (node (lf 12396716473472743178256) (lf 828740406157099020) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 2007157)) (node (node (lf 11476787339) (lf 16912449603) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 9298077857433082495048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 7305649321597894688782) (lf 1827019) (lf 1827019)) (lf 136905641238713)) (node (node (lf 5972877333) (lf 1008916274136809488) (lf 5972877333) (lf 5972877333)) (node (lf 17114325167) (lf 1130538755527983112) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 8560181045397803286550) (lf 7852564517) (lf 7852564517)) (lf 3375389)) (node (node (lf 127005338427527) (lf 9372062967922403770396) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745161) (lf 5460866824533992112136) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 1108013064030961768) (lf 15906726091) (lf 15906726091)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 1008913530189774888) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 8265006136212335362102) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151126) (lf 828744804203675660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1135043461982863540)) (node (node (lf 112159649513604) (lf 1144052856904466556) (lf 112159649513604) (lf 112159649513604)) (node (lf 499763) (lf 136353133035596) (lf 499763) (lf 499763)) (node (lf 16980353229) (lf 8560181040999756775438) (lf 16980353229) (lf 16980353229)) (lf 2072701)) (node (node (lf 10537312397) (lf 1117024657037197328) (lf 10537312397) (lf 10537312397)) (node (lf 1630403) (lf 1130531059349127182) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1071957877390688292) (lf 7047274567) (lf 7047274567)) (lf 3375405)) (node (node (lf 15637749927) (lf 9298059825442386935848) (lf 15637749927) (lf 15637749927)) (node (lf 15772262603) (lf 7231790284410349322248) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091621) (lf 129755526299716) (lf 139104396091621) (lf 139104396091621)) (lf 3285391))) (node (node (node (lf 2617434119) (lf 963870386754863158) (lf 2617434119) (lf 2617434119)) (node (lf 103916265447573) (lf 8265105215404137693238) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 891813890684928012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905775538359)) (node (node (lf 1543675923) (lf 918826688060915728) (lf 1543675923) (lf 1543675923)) (node (lf 1126004373065187498) (lf 138553498501216) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843297) (lf 1044936278552674324) (lf 1843297) (lf 1843297)) (lf 140204310388959)) (node (node (lf 15101075613) (lf 7527091322972686172188) (lf 15101075613) (lf 15101075613)) (node (lf 1630279) (lf 138001864130628) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 8781695104366632828964) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 15772016811) (lf 9298167911833444024360) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 91268592222216) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 135255500439656) (lf 8523735143) (lf 8523735143)) (lf 3441021))) (node (node (node (lf 4899086345) (lf 1135017070347386952) (lf 4899086345) (lf 4899086345)) (node (lf 65424633159703) (lf 123158187999296) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 118756651761676) (lf 136904298930377) (lf 136904298930377)) (lf 9150697582724241866934)) (node (node (lf 85771907383428) (lf 12080021520) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980091037) (lf 9372081019704308629600) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 135249863294996) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 1026919682362613922) (lf 117658213859356) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 40136939708425) (lf 1130533263338471512) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388457) (lf 135251071254566) (lf 132506789388457) (lf 132506789388457)) (lf 3162439)) (node (node (lf 11142112669538808283150) (lf 8855337970971087274030) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 630857) (lf 8707754990291166740488) (lf 630857) (lf 630857)) (lf 7584211053) (lf 109955994902544))))) (node (node (node (node (node (lf 155659) (lf 1597456) (lf 155659) (lf 155659)) (node (lf 11745452199) (lf 123156980039726) (lf 11745452199) (lf 11745452199)) (node (lf 925769) (lf 9002983960264349253640) (lf 925769) (lf 925769)) (lf 16175194345)) (node (node (lf 92368171745412) (lf 1080976071694614604) (lf 92368171745412) (lf 92368171745412)) (node (lf 101717107957927) (lf 8265105220901695832128) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354476007624) (lf 134149814779916) (lf 136354476007624) (lf 136354476007624)) (lf 66528440393817)) (node (node (lf 5838659603) (lf 864791188308672528) (lf 5838659603) (lf 5838659603)) (node (lf 8523358271) (lf 1130484879457419272) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 91269531746326) (lf 1990851) (lf 1990851)) (lf 3358987)) (node (node (lf 30239724199943) (lf 139648446742556) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964745) (lf 1130533264412213352) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803241) (lf 13154844740) (lf 136905372803241) (lf 136905372803241)) (lf 3244369))) (node (node (node (lf 1089541) (lf 1080953531236483100) (lf 1089541) (lf 1089541)) (node (lf 16107700398) (lf 112162266251316) (lf 16107700398) (lf 16107700398)) (node (lf 1761367) (lf 828743704692031500) (lf 1761367) (lf 1761367)) (lf 13724918087124272316468)) (node (node (lf 1140957195) (lf 1008923975214694486) (lf 1140957195) (lf 1140957195)) (node (lf 136901614297269) (lf 138551887888456) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126021967398977738) (lf 9076536752677232869390) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 1121531563521802424)) (node (node (lf 153937533648916) (lf 1080976068271767568) (lf 153937533648916) (lf 153937533648916)) (node (lf 175926223028284) (lf 101164465217548) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241445) (lf 129752439291926) (lf 15638241445) (lf 15638241445)) (lf 3522845)) (node (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 8707493781512778776584) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 16376070260) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195235))) (node (node (node (lf 13221601413) (lf 918829992434565166) (lf 13221601413) (lf 13221601413)) (node (lf 33538661720085) (lf 9298059833138968330294) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 82472767504396) (lf 119311441748119) (lf 119311441748119)) (lf 66528440377431)) (node (node (lf 3154239499) (lf 864776894657298448) (lf 3154239499) (lf 3154239499)) (node (lf 94905178124558540946620442) (lf 8855446073854818779212) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 794719) (lf 828744804740546580) (lf 794719) (lf 794719)) (lf 1139548161054703836)) (node (node (lf 990895282651824268) (lf 1144052852273938448) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11953832472922519257092) (lf 16845488142) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7986798663) (lf 8781532974780047196196) (lf 7986798663) (lf 7986798663)) (lf 3408175)) (node (node (lf 11342749833) (lf 9150503887250951602216) (lf 11342749833) (lf 11342749833)) (node (lf 5167996941) (lf 8707538817509052563464) (lf 5167996941) (lf 5167996941)) (node (lf 1135039063399416036) (lf 9076843028238220197958) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162487))) (node (node (node (lf 11208302727) (lf 12885450816) (lf 11208302727) (lf 11208302727)) (node (lf 134702859460773) (lf 9298167919530025418806) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777753) (lf 1098979473544347660) (lf 1777753) (lf 1777753)) (lf 136905775440055)) (node (node (lf 12013707411) (lf 810743593928343568) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 138555109113976) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 7969876226739257507860) (lf 843877) (lf 843877)) (lf 1148555359906676926)) (node (node (lf 1351843) (lf 9371765730346996776988) (lf 1351843) (lf 1351843)) (node (lf 127007083520135) (lf 138005085356148) (lf 127007083520135) (lf 127007083520135)) (node (lf 108807751488355205487820840) (lf 882806693175001126) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408193)) (node (node (lf 7315169293) (lf 7084369475098456277038) (lf 7315169293) (lf 7315169293)) (node (lf 1062970472097464460) (lf 1071957875511640072) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507192058031) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 138551552344080) (lf 1204357) (lf 1204357)) (node (lf 11745419407) (lf 8855401021365870575662) (lf 11745419407) (lf 11745419407)) (node (lf 925713) (lf 9003074032256896827400) (lf 925713) (lf 925713)) (lf 16577896691)) (node (node (lf 109962438189190) (lf 14362001475) (lf 109962438189190) (lf 109962438189190)) (node (lf 135802102669479) (lf 9298167925027583557696) (lf 135802102669479) (lf 135802102669479)) (node (lf 778267) (lf 6051207674188580175886) (lf 778267) (lf 778267)) (lf 136905775554793)) (node (node (lf 12282159251) (lf 1116992771199516688) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 138001058430984) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 1062950677196406806) (lf 7315726437) (lf 7315726437)) (lf 3408145)) (node (node (lf 88859811120685952352403462) (lf 9371909845535072895004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899512329) (lf 1130537662727225452) (lf 4899512329) (lf 4899512329)) (node (lf 9150666052579048063144) (lf 1071965575314260038) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 1144003926019784732) (lf 4630585349) (lf 4630585349)) (node (lf 3691405331) (lf 138550545711156) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 8559955859918876213260) (lf 48934106488855) (lf 48934106488855)) (lf 139104664576181)) (node (node (lf 5167521805) (lf 1117015863829921888) (lf 5167521805) (lf 5167521805)) (node (lf 136901614280873) (lf 8855446071655795523656) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510321693) (lf 891813890819145742) (lf 6510321693) (lf 6510321693)) (lf 2056315)) (node (node (lf 221195) (lf 14362001424) (lf 221195) (lf 221195)) (node (lf 1581247) (lf 1130531059214909452) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 828753601907441700) (lf 16443547845) (lf 16443547845)) (lf 3326245)) (node (node (lf 57727112224777) (lf 8265006128515753967656) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 6051171642093026263048) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389533805) (lf 9076689904751377694788) (lf 8389533805) (lf 8389533805)) (lf 3178857))) (node (node (node (lf 7231862348606289805445) (lf 918833290969448500) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11363716799950764785684) (lf 8265060179407863906358) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 119311441649815) (lf 7969732107153134878732) (lf 119311441649815) (lf 119311441649815)) (lf 66528440148023)) (node (node (lf 95667109314694) (lf 1008892084880637968) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056381) (lf 123159664394326) (lf 2056381) (lf 2056381)) (node (lf 1040479) (lf 7305649324896429572116) (lf 1040479) (lf 1040479)) (lf 9335178535360133824700)) (node (node (lf 1564815) (lf 9297915703657241051164) (lf 1564815) (lf 1564815)) (node (lf 112713432342661) (lf 891802890870751259) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 9002902910864219226148) (lf 16577798375) (lf 16577798375)) (lf 3424565)) (node (node (lf 15637881001) (lf 131952670539816) (lf 15637881001) (lf 15637881001)) (node (lf 6241755149) (lf 828752500516749320) (lf 6241755149) (lf 6241755149)) (node (lf 1135039063399366860) (lf 127557845188696) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3342711))) (node (node (node (lf 13355835527) (lf 1008911876090257472) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759956) (lf 109964048269376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 107761535320076) (lf 6510288969) (lf 6510288969)) (lf 135805995245751)) (node (node (lf 945853788350218387) (lf 11677319184) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 499741) (lf 9150593984532266614870) (lf 499741) (lf 499741)) (node (lf 1892581) (lf 8560181044298291658772) (lf 1892581) (lf 1892581)) (lf 3195139)) (node (node (lf 1351717) (lf 9298023790048298139676) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 1130522266879852612) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751488355205353373736) (lf 12349390886) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522881)) (node (node (lf 1351139265865924620) (lf 9371765740242601426990) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 909387) (lf 7305793433487435923464) (lf 909387) (lf 909387)) (lf 1144046262788374758) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 900827138327379996) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 9371954891426951331886) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583932433) (lf 134149546344456) (lf 7583932433) (lf 7583932433)) (lf 16577880243)) (node (node (lf 9597722763) (lf 16643981379) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 112163608428616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 6125057700878335901710) (lf 1810635) (lf 1810635)) (lf 136905775456441)) (node (node (lf 14429905047) (lf 1135012667535654928) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 1130533257969762312) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 7305793441184017317910) (lf 7852630117) (lf 7852630117)) (lf 3408153)) (node (node (lf 127005875314855) (lf 9371954881531346681884) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047159881) (lf 16846274670) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052578913616040) (lf 1098997068683182168) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 918826693899681832) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 9371954894725486215220) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 81373255860236) (lf 65426780905495) (lf 65426780905495)) (lf 139104664461493)) (node (node (lf 112710479093893) (lf 1144037463741677664) (lf 112710479093893) (lf 112710479093893)) (node (lf 1116998273120780456) (lf 117661435084876) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15101305037) (lf 12349194254) (lf 15101305037) (lf 15101305037)) (lf 2089211)) (node (node (lf 10478020865789331144716) (lf 16912449552) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 581699) (lf 1130494775464869902) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 91270471270436) (lf 1892455) (lf 1892455)) (lf 3309863)) (node (node (lf 92919941079177) (lf 7896107275837910876200) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044945627757707400) (lf 9076437670186895654920) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091627) (lf 118760409858116) (lf 139104396091627) (lf 139104396091627)) (lf 3309929))) (node (node (node (lf 4764803079) (lf 1080962877555081268) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573477) (lf 131953610063926) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 7969741114352389636108) (lf 135804116164759) (lf 135804116164759)) (lf 113038991888536552793096246)) (node (node (lf 1140957193) (lf 1144000075715018768) (lf 1140957193) (lf 1140957193)) (node (lf 1466539) (lf 139652339056726) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 91269397528596) (lf 17114587351) (lf 17114587351)) (lf 14093884496544902529086)) (node (node (lf 1581213) (lf 9371729701549977747484) (lf 1581213) (lf 1581213)) (node (lf 8412634141899923931268) (lf 1130511269750145062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 8781623046772594769956) (lf 16040911047) (lf 16040911047)) (lf 3473719)) (node (node (lf 1400875) (lf 8265105207707556298792) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 828753600028393480) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584210991) (lf 129757942218856) (lf 7584210991) (lf 7584210991)) (lf 3219847))) (node (node (node (lf 1122313) (lf 13423108168) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 9150503900445091135552) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 8560262104693537964044) (lf 123709622509769) (lf 123709622509769)) (lf 9372063017957968363734)) (node (node (lf 99516339626131) (lf 1135002771930857488) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980123837) (lf 9150666047623862812768) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 8707908119275567382548) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 125906229469349) (lf 8265060165114212745244) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 1130538759554515012) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915945) (lf 8707908129171172032550) (lf 136904835915945) (lf 136904835915945)) (lf 3227973)) (node (node (lf 61026049810471) (lf 7527172397661583638574) (lf 61026049810471) (lf 61026049810471)) (node (lf 778255) (lf 107761266884616) (lf 778255) (lf 778255)) (lf 1144045712696983726) (lf 98966985670672)))) (node (node (node (node (lf 1335435) (lf 10469531676) (lf 1335435) (lf 1335435)) (node (lf 16174817455) (lf 105565196386356) (lf 16174817455) (lf 16174817455)) (node (lf 12470512451469747699730) (lf 78074720927756) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 68727597867123)) (node (node (lf 13624270987) (lf 16913031292) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 9371864833728054919240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 7969732108252646506510) (lf 2056415) (lf 2056415)) (lf 136905641107641)) (node (node (lf 5972877321) (lf 1080973869248479248) (lf 5972877321) (lf 5972877321)) (node (lf 2089151) (lf 16845438984) (lf 2089151) (lf 2089151)) (node (lf 6778560549) (lf 108861718052886) (lf 6778560549) (lf 6778560549)) (lf 3391773)) (node (node (lf 127005875298439) (lf 8264925063722461151272) (lf 127005875298439) (lf 127005875298439)) (node (lf 119310502125765) (lf 5534653800828964536328) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726059) (lf 15570763880) (lf 15906726059) (lf 15906726059)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 1080956280485314600) (lf 11074084997) (lf 11074084997)) (node (lf 16308920467) (lf 9150449851752004452406) (lf 16308920467) (lf 16308920467)) (node (lf 103367511405016791359471638) (lf 7305586270103599759372) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1117027414004498612)) (node (node (lf 112160656171146) (lf 756690501989793808) (lf 112160656171146) (lf 112160656171146)) (node (lf 499755) (lf 138552156323916) (lf 499755) (lf 499755)) (node (lf 14832738461) (lf 8560262105793049591822) (lf 14832738461) (lf 14832738461)) (lf 14020088513050675347516)) (node (node (lf 12684861589) (lf 1135039055815114768) (lf 12684861589) (lf 12684861589)) (node (lf 1663171) (lf 1130533258372415502) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1107986674409717796) (lf 7047274535) (lf 7047274535)) (lf 3391789)) (node (node (lf 101716168335497) (lf 9371846801737359360040) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758980235) (lf 7305577260705321746440) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823949) (lf 130855037943876) (lf 132507057823949) (lf 132507057823949)) (lf 3482023))) (node (node (node (lf 4764917767) (lf 1008906383028650038) (lf 4764917767) (lf 4764917767)) (node (lf 134702859493557) (lf 8855401025763917086774) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571222) (lf 972878683977744396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204444672231)) (node (node (lf 3422724115) (lf 11274616848) (lf 3422724115) (lf 3422724115)) (node (lf 1548349) (lf 139653010145376) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 1062950677062189076) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204310388927)) (node (node (lf 15033958556) (lf 100066027552796) (lf 15033958556) (lf 15033958556)) (node (lf 5839069255) (lf 138001998348358) (lf 5839069255) (lf 5839069255)) (node (lf 15503777959) (lf 127554355527716) (lf 15503777959) (lf 15503777959)) (lf 3473723)) (node (node (lf 15771984011) (lf 9371954888128416448552) (lf 15771984011) (lf 15771984011)) (node (lf 130306960629901) (lf 882806691161735176) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735087) (lf 130857722298476) (lf 8523735087) (lf 8523735087)) (lf 3473789))) (node (node (node (lf 4899282953) (lf 13691543628) (lf 4899282953) (lf 4899282953)) (node (lf 11437512784544503578662) (lf 131954281152576) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123159866687688) (lf 8707908114877520871436) (lf 123159866687688) (lf 123159866687688)) (lf 9372063017957162926262)) (node (node (lf 98966516703378) (lf 1080962874132037648) (lf 98966516703378) (lf 98966516703378)) (node (lf 1135012671898681500) (lf 9372081032898448162936) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1892515) (lf 828752501456273430) (lf 1892515) (lf 1892515)) (lf 3178761)) (node (node (lf 1026913085091496068) (lf 123155772080156) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286983) (lf 1130537661385048152) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899593) (lf 891820490707484740) (lf 136904835899593) (lf 136904835899593)) (lf 3211591)) (node (node (lf 11142328850567594852390) (lf 9371846805035894243374) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 794701) (lf 9076689871766028861448) (lf 794701) (lf 794701)) (lf 7584211049) (lf 112163272884240))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123156241842192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452175) (lf 136351119769646) (lf 11745452175) (lf 11745452175)) (node (lf 598033) (lf 118756383326216) (lf 598033) (lf 598033)) (lf 16175177961)) (node (node (lf 109960357789828) (lf 1135019269370642508) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669491) (lf 9150548936441364922432) (lf 135802102669491) (lf 135802102669491)) (node (lf 778333) (lf 135249326424076) (lf 778333) (lf 778333)) (lf 66528440295513)) (node (node (lf 5838659591) (lf 918834384642424848) (lf 5838659591) (lf 5838659591)) (node (lf 4228309039) (lf 1130485978969063432) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 882806692101259286) (lf 1990819) (lf 1990819)) (lf 3244301)) (node (node (lf 88858040197222780681601030) (lf 8265105201110486532124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 1130534363923857512) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789159081) (lf 972886383511928902) (lf 132506789159081) (lf 132506789159081)) (lf 3293521))) (node (node (node (lf 872488965) (lf 1080971123422527516) (lf 872488965) (lf 872488965)) (node (lf 16107700392) (lf 117659824472116) (lf 16107700392) (lf 16107700392)) (node (lf 48934106587159) (lf 7231790286609372577804) (lf 48934106587159) (lf 48934106587159)) (lf 13724936103172250566708)) (node (node (lf 1140957189) (lf 1008923977362178134) (lf 1140957189) (lf 1140957189)) (node (lf 136902151184567) (lf 139651399532616) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 90169483231246) (lf 1810525) (lf 1810525)) (lf 9187586568371679461560)) (node (node (lf 153937533648904) (lf 1117004865827602448) (lf 153937533648904) (lf 153937533648904)) (node (lf 175926223028284) (lf 101164466003980) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443613413) (lf 130851950936086) (lf 16443613413) (lf 16443613413)) (lf 3178789)) (node (node (lf 22542605918217) (lf 7896026211044618059816) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 9076428662987640897544) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 16510287990) (lf 1941613) (lf 1941613)) (lf 3260771))) (node (node (node (lf 11074183301) (lf 1008901984982138926) (lf 11074183301) (lf 11074183301)) (node (lf 64324987297813) (lf 9371846809433940754486) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 6125057699778824273932) (lf 122610110881991) (lf 122610110881991)) (lf 66528440377399)) (node (node (lf 9961448974183116652550) (lf 900805692213133328) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564861) (lf 9150593979034708475980) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 82473304375316) (lf 8523620447) (lf 8523620447)) (lf 1139548161054703804)) (node (node (lf 1237135) (lf 7527028272577902870556) (lf 1237135) (lf 1237135)) (node (lf 97926681079912863791333380) (lf 1130533258775068692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 7969885242734605287460) (lf 7986798631) (lf 7986798631)) (lf 3457327)) (node (node (lf 15637749925) (lf 9371864816135868874792) (lf 15637749925) (lf 15637749925)) (node (lf 6241755205) (lf 8781325793804024987656) (lf 6241755205) (lf 6241755205)) (node (lf 1080994218402152652) (lf 127556637229126) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3211639))) (node (node (node (lf 13355786375) (lf 13087801408) (lf 13355786375) (lf 13355786375)) (node (lf 134702322458773) (lf 9371954895824997842998) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 1107986672799105036) (lf 6510288983) (lf 6510288983)) (lf 136905775308983)) (node (node (lf 14161191059) (lf 819750793317302288) (lf 14161191059) (lf 14161191059)) (node (lf 499765) (lf 139654620758136) (lf 499765) (lf 499765)) (node (lf 942181) (lf 8560172037099036901396) (lf 942181) (lf 942181)) (lf 9408965512754617893054)) (node (node (lf 1368227) (lf 105563585773596) (lf 1368227) (lf 1368227)) (node (lf 127008023044231) (lf 1507355) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807456308923179341512744) (lf 891813892429758502) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440961)) (node (node (lf 1351112876378849292) (lf 7379517380278345973806) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 8707854107422429315212) (lf 1098979473275912200) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735727) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 756694358065217564) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 8855446057362144362542) (lf 16040452263) (lf 16040452263)) (node (lf 7583932489) (lf 129751499767816) (lf 7583932489) (lf 7583932489)) (lf 16443662547)) (node (node (lf 109962438189188) (lf 15033172035) (lf 109962438189188) (lf 109962438189188)) (node (lf 135802102669463) (lf 9371954901322555981888) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 828744804337893390) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775554777)) (node (node (lf 14429642899) (lf 1135007169977434128) (lf 14429642899) (lf 14429642899)) (node (lf 1581247) (lf 1130511267736879112) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 1071957876451164182) (lf 7852597349) (lf 7852597349)) (lf 3457297)) (node (node (lf 100617059377319) (lf 8855446047466539712540) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 16846258284) (lf 57730333745221) (lf 57730333745221)) (node (lf 8855486620552901755048) (lf 1107994372333289542) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490135))) (node (node (node (lf 2483134469) (lf 1144021518205829148) (lf 2483134469) (lf 2483134469)) (node (lf 7717969971) (lf 8855401024664405458996) (lf 7717969971) (lf 7717969971)) (node (lf 65426915254295) (lf 8707529812508821061644) (lf 65426915254295) (lf 65426915254295)) (lf 139104933028069)) (node (node (lf 5167620109) (lf 1117015865977405536) (lf 5167620109) (lf 5167620109)) (node (lf 864792845495992488) (lf 9298167929425630068808) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369933) (lf 972878684111962126) (lf 8389369933) (lf 8389369933)) (lf 1024123)) (node (node (lf 1286173) (lf 15033171984) (lf 1286173) (lf 1286173)) (node (lf 1581245) (lf 1130533258238197772) (lf 1581245) (lf 1581245)) (node (lf 16443547813) (lf 7305658340891777351716) (lf 16443547813) (lf 16443547813)) (lf 3162407)) (node (node (lf 1333088032240467976) (lf 9371810772940340330536) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 128107668906121) (lf 6124958618387998687240) (lf 128107668906121) (lf 128107668906121)) (node (lf 8389501029) (lf 108864805060676) (lf 8389501029) (lf 8389501029)) (lf 3211625))) (node (node (node (lf 1105927) (lf 12080930868) (lf 1105927) (lf 1105927)) (node (lf 101716973740197) (lf 9150503894947532996662) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 8781388846397831544844) (lf 135804250415255) (lf 135804250415255)) (lf 69826975260727)) (node (node (lf 9346855575561) (lf 1080949679992307728) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564851) (lf 131955757547606) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 8781388850795878055956) (lf 15101321431) (lf 15101321431)) (lf 2089087)) (node (node (lf 1826959) (lf 7527055294175667142684) (lf 1826959) (lf 1826959)) (node (lf 125907571875973) (lf 891802894427799588) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257863) (lf 9076689887159191650340) (lf 15638257863) (lf 15638257863)) (lf 3506485)) (node (node (lf 15637749897) (lf 136350717116456) (lf 15637749897) (lf 15637749897)) (node (lf 7315496973) (lf 7969732104954111623176) (lf 7315496973) (lf 7315496973)) (node (lf 1957999) (lf 130856380121176) (lf 1957999) (lf 1957999)) (lf 3424633))) (node (node (node (lf 11208417415) (lf 1008913531800387648) (lf 11208417415) (lf 11208417415)) (node (lf 9002839869819446395028) (lf 8265042170506912530496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967257) (lf 7969885229540465754124) (lf 8120967257) (lf 8120967257)) (lf 140204310323415)) (node (node (lf 1220629) (lf 1008901980485435408) (lf 1220629) (lf 1220629)) (node (lf 1024061) (lf 9371954913417183887446) (lf 1024061) (lf 1024061)) (node (lf 1925349) (lf 108861583835156) (lf 1925349) (lf 1925349)) (lf 3219847)) (node (node (lf 3557105701) (lf 7527172387765978988572) (lf 3557105701) (lf 3557105701)) (node (lf 8486466154191170060422) (lf 1130533261996294212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 108862791794726) (lf 136905372803303) (lf 136905372803303)) (lf 3547567)) (node (node (lf 1351139265865875468) (lf 105564793733166) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 614415) (lf 7969876220142187741192) (lf 614415) (lf 614415)) (lf 1080995317913796782) (lf 89620666875920)))) (node (node (node (node (lf 1335431) (lf 918823944650850332) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 7084369478396991160372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583899665) (lf 135249057988616) (lf 7583899665) (lf 7583899665)) (lf 16309182643)) (node (node (lf 11476770955) (lf 16644595832) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 8265060189303468556360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 828752500919402510) (lf 2056413) (lf 2056413)) (lf 136905775325369)) (node (node (lf 963870385950048390) (lf 918844280247222288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325175) (lf 1130534357481406472) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 8560172038198548529174) (lf 7315693605) (lf 7315693605)) (lf 3424537)) (node (node (lf 100617059360903) (lf 9372026939125384740892) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973286921) (lf 16846323828) (lf 5973286921) (lf 5973286921)) (node (lf 7449976939) (lf 14497022040) (lf 7449976939) (lf 7449976939)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (node (lf 16308936883) (lf 105565330604086) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151174) (lf 6051207673089068548108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1135043461982863588)) (node (node (lf 85771370446980) (lf 1135039060579942512) (lf 85771370446980) (lf 85771370446980)) (node (lf 1116998273120764072) (lf 123158993305676) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 16980386013) (lf 107761669537806) (lf 16980386013) (lf 16980386013)) (lf 2056435)) (node (node (lf 10478164998020038606868) (lf 17046683664) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 680003) (lf 101164599435278) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 891813892295540772) (lf 7449944167) (lf 7449944167)) (lf 3326247)) (node (node (lf 12416524455) (lf 8265042157312772997160) (lf 12416524455) (lf 12416524455)) (node (lf 1044953874296258696) (lf 78074452492296) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057873101) (lf 9076843027138708570180) (lf 132507057873101) (lf 132507057873101)) (lf 3342697))) (node (node (node (lf 2617368583) (lf 1144013272338382900) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573461) (lf 136351656640566) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 91268860657676) (lf 135804116066455) (lf 135804116066455)) (lf 140204444672243)) (node (node (lf 1224988445433233416) (lf 819747494782369808) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2056371) (lf 131956428636256) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 882806691967041556) (lf 1827031) (lf 1827031)) (lf 14093884496544902398014)) (node (node (lf 1843357) (lf 6715425576528734748700) (lf 1843357) (lf 1843357)) (node (lf 1026930679425286276) (lf 1130533259983028262) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 118758262374436) (lf 16040911015) (lf 16040911015)) (lf 3506487)) (node (node (lf 385067) (lf 8855401018067335692328) (lf 385067) (lf 385067)) (node (lf 130306960629957) (lf 7969741112153366380552) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735147) (lf 130857453863016) (lf 8523735147) (lf 8523735147)) (lf 3391869))) (node (node (node (lf 1140924421) (lf 13422362691) (lf 1140924421) (lf 1140924421)) (node (lf 30239992635415) (lf 9371864829330008408128) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930391) (lf 8707836057283482812428) (lf 136904298930391) (lf 136904298930391)) (lf 9372063017957968363702)) (node (node (lf 99516339626117) (lf 1144009971319816208) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058205) (lf 9298240000213807661152) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 127553281785876) (lf 1925351) (lf 1925351)) (lf 3449251)) (node (node (lf 125906229436549) (lf 9150503880653881835548) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 16845930564) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803301) (lf 127554489745446) (lf 136905372803301) (lf 136905372803301)) (lf 3293509)) (node (node (lf 34637770711055) (lf 109962840309806) (lf 34637770711055) (lf 34637770711055)) (node (lf 909327) (lf 7969885227341442498568) (lf 909327) (lf 909327)) (lf 1974385) (lf 105564055535632)))) (node (node (node (node (lf 1597579) (lf 13087506460) (lf 1597579) (lf 1597579)) (node (lf 16174817449) (lf 9298023803242437673012) (lf 16174817449) (lf 16174817449)) (node (lf 16309215443) (lf 5534689831825006821388) (lf 16309215443) (lf 16309215443)) (lf 68727329415221)) (node (node (lf 13624500363) (lf 17046986878) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 123158724870216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 8560027918612425900046) (lf 1728715) (lf 1728715)) (lf 136904835801273)) (node (node (lf 5972860937) (lf 1135017065582231568) (lf 5972860937) (lf 5972860937)) (node (lf 1581121) (lf 1130481581190922252) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 118757322850326) (lf 15906709733) (lf 15906709733)) (lf 3440925)) (node (node (lf 8486285992611741450374) (lf 98967321215016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147973) (lf 6124949611188743929864) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 15839199340) (lf 16040943819) (lf 16040943819)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 1134999476013858856) (lf 13221568645) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 9371810780636921724982) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215052822) (lf 7969669056758351577100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1135041812513980596)) (node (node (lf 112160656171140) (lf 783712100156669968) (lf 112160656171140) (lf 112160656171140)) (node (lf 516147) (lf 139651667968076) (lf 516147) (lf 516147)) (node (lf 16980353181) (lf 118756785979406) (lf 16980353181) (lf 16980353181)) (lf 14020088513050675216444)) (node (node (lf 14832345237) (lf 1144046255204073488) (lf 14832345237) (lf 14832345237)) (node (lf 1728707) (lf 1130534357884059662) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 12349374500) (lf 7986864231) (lf 7986864231)) (lf 3457325)) (node (node (lf 128105521160359) (lf 112161460944936) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053954476615417994) (lf 8559955857719852957704) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091597) (lf 8560262136579375169606) (lf 139104396091597) (lf 139104396091597)) (lf 3178869))) (node (node (node (lf 4765048839) (lf 1008913531129298998) (lf 4765048839) (lf 4765048839)) (node (lf 101716973625493) (lf 9150548930943806783542) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 1044936278015803404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204444672215)) (node (node (lf 5570207763) (lf 1116985074618007568) (lf 5570207763) (lf 5570207763)) (node (lf 4362575925) (lf 136355548954736) (lf 4362575925) (lf 4362575925)) (node (lf 15101321433) (lf 1098979474081218580) (lf 15101321433) (lf 15101321433)) (lf 1148555360443678942)) (node (node (lf 303139) (lf 7896026204447548293148) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 138003206307928) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 9076870031144286797860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506491)) (node (node (lf 1053937981793255562) (lf 6715425586424339398702) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1062970472097464516) (lf 891813890416492552) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735787) (lf 135255768875116) (lf 140203907735787) (lf 140203907735787)) (lf 3506557))) (node (node (node (lf 79791760605864921497911300) (lf 13691805772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11437512784544503578646) (lf 136352327729216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354476007638) (lf 127552744914956) (lf 136354476007638) (lf 136354476007638)) (lf 9372058511608756486326)) (node (node (lf 98966046916740) (lf 1116991671687872528) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564735) (lf 2056219) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 7305649325995941199894) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 8412526037914533249156) (lf 131951865233436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 1130538760896692312) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899561) (lf 972885284000301124) (lf 136904835899561) (lf 136904835899561)) (lf 3260743)) (node (node (lf 11142328842320922066958) (lf 8265060175009817395246) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 925773) (lf 108860778528776) (lf 925773) (lf 925773)) (lf 7584194665) (lf 286736))))) (node (node (node (node (node (lf 1106053) (lf 131952334995472) (lf 1106053) (lf 1106053)) (node (lf 16040452267) (lf 138550143057966) (lf 16040452267) (lf 16040452267)) (node (lf 925793) (lf 8707908112678497615880) (lf 925793) (lf 925793)) (lf 132507124990184)) (node (node (lf 900812293645844612) (lf 1144026466477916236) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135802505339063) (lf 9371909865326282195008) (lf 135802505339063) (lf 135802505339063)) (node (lf 761939) (lf 6051198666989325418510) (lf 761939) (lf 761939)) (lf 66528306077785)) (node (node (lf 5838921751) (lf 12214255632) (lf 5838921751) (lf 5838921751)) (node (lf 8523341879) (lf 1130493675550572552) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 891813891356016662) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162383)) (node (node (lf 88859811084653856798556166) (lf 8855401011470265925660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 16846225512) (lf 5973286981) (lf 5973286981)) (node (lf 136904835670185) (lf 1044943977549987910) (lf 136904835670185) (lf 136904835670185)) (lf 3342673))) (node (node (node (lf 1409359877) (lf 1134996726765027356) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 123157382692916) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 7305577262904345001996) (lf 52232775720983) (lf 52232775720983)) (lf 139104933028083)) (node (node (lf 1946296333) (lf 1080987066810892384) (lf 1946296333) (lf 1946296333)) (node (lf 136901614297257) (lf 9150548940839411433544) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321741) (lf 8560036925811680657422) (lf 6510321741) (lf 6510321741)) (lf 1121531562716496056)) (node (node (lf 153937533632520) (lf 1135019264605519888) (lf 153937533632520) (lf 153937533632520)) (node (lf 21475369022) (lf 138001058463756) (lf 21475369022) (lf 21475369022)) (node (lf 15906676933) (lf 134150485868566) (lf 15906676933) (lf 15906676933)) (lf 3195173)) (node (node (lf 57727112241189) (lf 8264961092519480180776) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 76974940848136) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389501035) (lf 7969885260326791331908) (lf 8389501035) (lf 8389501035)) (lf 3309923))) (node (node (node (lf 13221666949) (lf 1008913530592428078) (lf 13221666949) (lf 13221666949)) (node (lf 11363464594523139899412) (lf 112162400469046) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 122610110881943) (lf 828752500785184780) (lf 122610110881943) (lf 122610110881943)) (lf 69827109511255)) (node (node (lf 11745222795) (lf 918820090991050768) (lf 11745222795) (lf 11745222795)) (node (lf 1548467) (lf 9371954907919625748556) (lf 1548467) (lf 1548467)) (node (lf 778327) (lf 828752501322055700) (lf 778327) (lf 778327)) (lf 1139548161054572732)) (node (node (lf 1564823) (lf 92369446043676) (lf 1564823) (lf 1564823)) (node (lf 11953940559313576148996) (lf 16845537300) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 8560181053094384680996) (lf 6912794663) (lf 6912794663)) (lf 3277107)) (node (node (lf 128104447385737) (lf 117659019165736) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315497029) (lf 9076473698983914684424) (lf 7315497029) (lf 7315497029)) (node (lf 1135039063399416012) (lf 135253218738246) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3252619))) (node (node (node (lf 10134610055) (lf 1008911876090232867) (lf 10134610055) (lf 10134610055)) (node (lf 6936804533563976614036) (lf 9298276005921082507318) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 12349177868) (lf 5973401673) (lf 5973401673)) (lf 140204310421719)) (node (node (lf 12013723795) (lf 864786790262095888) (lf 12013723795) (lf 12013723795)) (node (lf 4094074909) (lf 139654889193596) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 107762072190996) (lf 942183) (lf 942183)) (lf 3162371)) (node (node (lf 1400995) (lf 8265006121918684200988) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789314) (lf 1507451) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 108807751456828358694338600) (lf 1071957877524906022) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473729)) (node (node (lf 1351139265865924644) (lf 100067235512366) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 1062970472097415308) (lf 1107986672530669576) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 140203773485231) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 783715955829489692) (lf 1597573) (lf 1597573)) (node (lf 16040452239) (lf 9150593962542034059310) (lf 16040452239) (lf 16040452239)) (node (lf 5167980561) (lf 9076870015751124008968) (lf 5167980561) (lf 5167980561)) (lf 16443662515)) (node (node (lf 1006739467) (lf 15033983072) (lf 1006739467) (lf 1006739467)) (node (lf 135801968418967) (lf 9372026958916594040896) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 8559964868217642598414) (lf 1827037) (lf 1827037)) (lf 136905775554745)) (node (node (lf 12282159239) (lf 1144014369366392848) (lf 12282159239) (lf 12282159239)) (node (lf 17114341567) (lf 1130522262853320712) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 1098979474215436310) (lf 7047258181) (lf 7047258181)) (lf 3277079)) (node (node (lf 96218610196615) (lf 9150593952646429409308) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166948361) (lf 1130537662861443182) (lf 48933166948361) (lf 48933166948361)) (node (lf 9150634525732254580904) (lf 13289062470) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277145))) (node (node (node (lf 4630618117) (lf 864783498371137576) (lf 4630618117) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 9150593965840568942644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 47834326425623) (lf 8781316788803793485836) (lf 47834326425623) (lf 47834326425623)) (lf 139104933028021)) (node (node (lf 81000833945388945089052676) (lf 1135030262339436640) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1116998273120780468) (lf 9298239987019668127816) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6241755165) (lf 1071957875914293262) (lf 6241755165) (lf 6241755165)) (lf 1040507)) (node (node (lf 33537050976269) (lf 16107044880) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581241) (lf 16845471756) (lf 1581241) (lf 1581241)) (node (lf 15369543845) (lf 7969741127546529169444) (lf 15369543845) (lf 15369543845)) (lf 3211559)) (node (node (lf 1333122667058069512) (lf 7527172394363048755240) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1044953874296258756) (lf 828740405888663560) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8389501005) (lf 8560262135479863541828) (lf 8389501005) (lf 8389501005)) (lf 3228009))) (node (node (node (lf 1006706695) (lf 12080144436) (lf 1006706695) (lf 1006706695)) (node (lf 101716973740181) (lf 9371864823832450269238) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 90169349013516) (lf 135804116164807) (lf 135804116164807)) (lf 69826975162423)) (node (node (lf 1140973581) (lf 1116978477548142608) (lf 1140973581) (lf 1140973581)) (node (lf 1564843) (lf 136353804124246) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 90169885884436) (lf 17114603743) (lf 17114603743)) (lf 69826975227999)) (node (node (lf 1827007) (lf 95667980976156) (lf 1827007) (lf 1827007)) (node (lf 1026932878649893058) (lf 1130512369127571492) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257831) (lf 108862657576996) (lf 15638257831) (lf 15638257831)) (lf 3359031)) (node (node (lf 128105521160329) (lf 138549740404776) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871749) (lf 8707601867903835865096) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523751535) (lf 134154915053656) (lf 8523751535) (lf 8523751535)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 1080969474624847936) (lf 13355901063) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 112163071557696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901705) (lf 9076689873965052117004) (lf 8120901705) (lf 8120901705)) (lf 140204310323383)) (node (node (lf 1946329107) (lf 1080959575597105168) (lf 1946329107) (lf 1946329107)) (node (lf 8389107741) (lf 9150666042126304673878) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 8560262109091584475156) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 88255274414891845003001860) (lf 109961632350236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 1130534361507938372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404873) (lf 8560262118987189125158) (lf 132506789404873) (lf 132506789404873)) (lf 3178821)) (node (node (lf 1433647) (lf 8265006131814288850990) (lf 1433647) (lf 1433647)) (node (lf 909383) (lf 8560172030501967134728) (lf 909383) (lf 909383)) (lf 1144046262788374702) (lf 107212852920336)))) (node (node (node (node (lf 1597575) (lf 918841536836894748) (lf 1597575) (lf 1597575)) (node (lf 12953444521) (lf 7527091336166825705524) (lf 12953444521) (lf 12953444521)) (node (lf 7584096273) (lf 6051171644292049518604) (lf 7584096273) (lf 7584096273)) (lf 9224480056519836713138)) (node (node (lf 13624254603) (lf 16912769148) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 8855355999663247949896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 7231862345302922264590) (lf 1827027) (lf 1827027)) (lf 136905641238745)) (node (node (lf 1543675913) (lf 13422362640) (lf 1543675913) (lf 1543675913)) (node (lf 1564847) (lf 1130537656016338952) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 107762206408726) (lf 7852564549) (lf 7852564549)) (lf 3490073)) (node (node (lf 127005875364007) (lf 9298275991627431346204) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028745) (lf 16846340214) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 1071984267011932264) (lf 16040960235) (lf 16040960235)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 1008898686447255592) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 7896071254737473241142) (lf 12282388627) (lf 12282388627)) (node (lf 103366625961301253300994070) (lf 6124994649384040972300) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9298276040563618513076)) (node (node (lf 918820095354028164) (lf 1144046259834699888) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 516157) (lf 131955086458956) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 7969885230639977381902) (lf 15101304989) (lf 15101304989)) (lf 2056427)) (node (node (lf 10478164998020038606860) (lf 1135030259721961488) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1614019) (lf 1130511268139532302) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 972878685588357156) (lf 7986815079) (lf 7986815079)) (lf 3457321)) (node (node (lf 11342766217) (lf 9150485872852442087464) (lf 11342766217) (lf 11342766217)) (node (lf 1044953874296242312) (lf 828743704423596040) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127639757) (lf 127556503011396) (lf 139104127639757) (lf 139104127639757)) (lf 3244397))) (node (node (node (lf 4764852231) (lf 918834390481076278) (lf 4764852231) (lf 4764852231)) (node (lf 103916265447589) (lf 139650191573046) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 882806691430170636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905775538391)) (node (node (lf 1204243) (lf 864783491727163408) (lf 1204243) (lf 1204243)) (node (lf 2056363) (lf 136354475212896) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 891813891221798932) (lf 2089183) (lf 2089183)) (lf 14093884496544365527102)) (node (node (lf 1843393) (lf 98966515908636) (lf 1843393) (lf 1843393)) (node (lf 1026932878448541828) (lf 16845684774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 8707908128071660404772) (lf 16577781959) (lf 16577781959)) (lf 3359035)) (node (node (lf 11745452171) (lf 9150593959243499175976) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 8707610875103090622472) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960495) (lf 134155988795496) (lf 7449960495) (lf 7449960495)) (lf 3416479))) (node (node (node (lf 2751602697) (lf 13423370312) (lf 2751602697) (lf 2751602697)) (node (lf 65424633258007) (lf 117660629778496) (lf 65424633258007) (lf 65424633258007)) (node (lf 136903762043081) (lf 9076770938758344933388) (lf 136903762043081) (lf 136903762043081)) (lf 9372063017957968232630)) (node (node (lf 810733704834072708) (lf 819754091852234768) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091061) (lf 9372063005305799114848) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 134150351650836) (lf 1990887) (lf 1990887)) (lf 3514795)) (node (node (lf 810740302977712260) (lf 9371864809538799108124) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 57729259987013) (lf 16845946950) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 130853024677926) (lf 132506789388489) (lf 132506789388489)) (lf 3342661)) (node (node (lf 61026049777679) (lf 8265042160611307880494) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449665551) (lf 8560181037701221892104) (lf 7449665551) (lf 7449665551)) (lf 62129856946281) (lf 107215269134352)))) (node (node (node (node (lf 1335443) (lf 1008895937198424092) (lf 1335443) (lf 1335443)) (node (lf 12886327464) (lf 109963242962996) (lf 12886327464) (lf 12886327464)) (node (lf 14430134419) (lf 6051198665889813790732) (lf 14430134419) (lf 14430134419)) (lf 68727597867061)) (node (node (lf 909820592747806859) (lf 17046683715) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 106115288719541) (lf 131954818023496) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 8781388847497343172622) (lf 2056403) (lf 2056403)) (lf 1121531563521933528)) (node (node (lf 153933104447496) (lf 13690830864) (lf 153933104447496) (lf 153933104447496)) (node (lf 175926223028284) (lf 1130484879725854732) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 8707908120375079010326) (lf 16443580645) (lf 16443580645)) (lf 3473693)) (node (node (lf 8486322021408760414342) (lf 7084369471799921393704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514274869385) (lf 828739306377019400) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 1108016362565845102) (lf 16040943787) (lf 16040943787)) (lf 3539297))) (node (node (node (lf 10000375941) (lf 864786796906020910) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 8559964867118130970636) (lf 119311441748167) (lf 119311441748167)) (lf 1135043461982748852)) (node (node (lf 1171471) (lf 810733698323546128) (lf 1171471) (lf 1171471)) (node (lf 516139) (lf 9150548943038434689100) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 127552879132686) (lf 1826911) (lf 1826911)) (lf 14020088513050138345532)) (node (node (lf 12684861581) (lf 1135043453861691408) (lf 12684861581) (lf 12684861581)) (node (lf 1613893) (lf 1130537656418992142) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 7305793448880598712356) (lf 7449927751) (lf 7449927751)) (lf 3506477)) (node (node (lf 128104447402121) (lf 7896125290236420390952) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 81372987424776) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 118760544075846) (lf 139104127590605) (lf 139104127590605)) (lf 3277173))) (node (node (node (lf 9597689991) (lf 918839888039215168) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025317) (lf 8855446061760190873654) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 1062950676525318156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204444672183)) (node (node (lf 5570224147) (lf 1134999473395925008) (lf 5570224147) (lf 5570224147)) (node (lf 532541) (lf 138554572243056) (lf 532541) (lf 532541)) (node (lf 15101305049) (lf 12349243412) (lf 15101305049) (lf 15101305049)) (lf 1148555360443678910)) (node (node (lf 319523) (lf 8264961085922410414108) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 138004548485228) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 130852890460196) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 7315218469) (lf 7379508373079091216430) (lf 7315218469) (lf 7315218469)) (node (lf 990904631520952460) (lf 972878683709308936) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192090799) (lf 135256305746036) (lf 132507192090799) (lf 132507192090799)) (lf 3539325))) (node (node (node (lf 110512261111943) (lf 1008918477656555596) (lf 110512261111943) (lf 110512261111943)) (node (lf 11437512780695877238806) (lf 138551351017536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354006221000) (lf 129751768203276) (lf 136354006221000) (lf 136354006221000)) (lf 2039929)) (node (node (lf 98966516703364) (lf 1135006070465789968) (lf 98966516703364) (lf 98966516703364)) (node (lf 4362592311) (lf 1130480481410842632) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 90170020102166) (lf 1925315) (lf 1925315)) (lf 3293449)) (node (node (lf 1026919682161262724) (lf 136349911810076) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4899528713) (lf 14496235547) (lf 4899528713) (lf 4899528713)) (node (lf 128108474212521) (lf 1044942878038360132) (lf 128108474212521) (lf 128108474212521)) (lf 3293511)) (node (node (lf 11142328850567594852366) (lf 9150503890549486485550) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 630801) (lf 8560262102494514708488) (lf 630801) (lf 630801)) (lf 132507192107241) (lf 1335312))))))
set_option maxRecDepth 524288 in
private def p24767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1e3e887069e6300e40444ef38a423bca797c03d01091d5e3f1875705853cb610382d89e570bd416c4f298c1619ca793c4fd0bd93c9601c808486d70ce42a683a506d53c8e0b28e248f97194c3e587349e43199414c4f1f839e022a1aac33706a93c7601c80829e3713b42f64f19893a126422b4f17806e020a78ac03701093c4e14682b29e130cbc78482b505660c4c127c259049e0b62764c54d06720e847644e5f8416397a767c33304f23b3c77a87338e661dfa788c3d707a2128a787c1ef01951f4e102809903b9195632a85068f971d7c3e547a38fa61e8c274477582ca067a378c6f10ee91f0e3e887c29e1b15341ce8f0b8a42163a049c09301953c2601f8139012a02d2783c13901f13c162cb85c49e070a2c0cf4f018b2e17b277fc5ff0a9217b277ec4231df709cc08a4e458bfe3912779c3371de53a2e0ec82d88ee33a2c3b84ef98056117a77bc15f0a8a09e40c44ef3808e3bca77ac15f0a8e0622732c54f1cc93bce1d383549de304e401f8e7c8a870ccc2a1842906b93bbe0e4808a9ddb18243294df1800e005c6f84eeb82723ba60038ee7802603e2772c26101f91cce3ca87329dc712641ee4ee1840e181a223c4fd0be5110e223844309453b7e2b38edd9d0a1eaa76dc4fd0c69117e1988517068d117622e849708bd39060388e409db3182c29585069daf14ac3ec4ed5866e37c2769c03f02723a6a768c2791d8d3b3e2a1843306b91bfe3ca86fe85370184044429985320b3414d4ecd8a3e1a5c2c74ecb8a3e1a642c74ec782be3b1a764c44b06d93b1e29d805903113b16305868f0cf10d9e19c83668e1f1ee43874ec3839e3b061d6808a84e301ac1b5426d84e20b1c1364e2580e2389275fc44906cd287616f82ed14393af624a848f062a1b8275dc0370106004405c4e618cbe398275cc163008205da31fc0e101ed18e630f897e8b9718fc27786388b8f172c27685c69d6f0b2c16286e29d6b1ab425680ab1cea16bc0f587db8fb61cf63dd873c9d67187c53f4eb18a72159a757c1d503fd3ab6297817e9d57024c05a4ea98a5618da0d0c313062e0682753c3110525318e62d8c5d0d0e318a6f5c1ff0d5e37aa3dac75f0f69095612a80f69d4b038407e467b812602e233bc67709ee19ea751c55903413a8619b84b306ad3a7e26a84568ea31f3c3a84e9d8cea19cc14884589d37024c05b4e99802a141a74bc33300ba0d723dfc7b90f7d3a5611882d89d27011c07c4e9182ca155428346fb8f421bea747c0e908861082746c8f90c3e24ca745c7d30df93a263d087aa8f0b1e543c247d9866e0ea401e83548f9b141c35a861109451bd618083208d131f6434486f50f990d1619883449d0f00b401a8c249d0b1f443bc46bb8d5a1aea741c0610109183635a860c9d030cc428783890689183630684a29cff143c1c685669cfb038407c40bd89ae0c6c37140bb8176002405e4e7b9ce6136a338c6b309a619c43704e79861e1acc32a86e09caf0c0472b4e778d5e191c3684e7585da16bc35f4e73864a39c63cd879d0ed11b26359830f099e1b842a882f3096a1b242cb808c9cdf133c07fc6b3061e1b8a07dc4b90d91023635886c70d92182c2928506800703ec00580fe8003000c00083c9015d022e046800701151bb602383508dd7001437686ea9cdb006404b811508a6128a1b7c06f06dd39ae35986550dc2125c30b4e698fc21e5a38ac7cf0e290dbe19c84550aae0dba733c521069d39960b28289037a067a731c165036a0a240cf4e61862a1b7a72fc1650a9e06e40ce4e5d84720b6272dc2310529396602380fc9caf0b8c1924e558fa21eaa4bac327015625d2729c0e10229394616f8de88dcb1acc37247c18a4e0f541ab46f18de21f02727c7270f593936297804906a5392e3ca87748e4f1f4c3934e498a9a391a395c0e305b11bce379872a8413082410182d88f1f1ee43c7436986720da2723c33906d5390619c8e408c1f094c296860f0c7939162cb85ea9c871acc0d085550ab21b92720c55b06d538fe2ac819e9c7b05940d04e3b825a056a71cc4fd0c6d38de2ab8e3586720dba719c3390ab60dba718c1650ab60682382c7c70e091ede3e387b69c5f12cc1ef4e2d896a38ae17b8e298d621b22713c7d30ee138962ad819e8f171f8c3c54e238e361e6239dc7d70e751e363ce878c9c431dd43ca87289c3f1d2c3e7871c8dbf1acc36f4e1d8ee21f4c3d64e1b8c3e0ba435e4e198b2e170a2c9c4eb0ce916462c884eb0b25385e27b84fd0bd5385627584ed0bd5384e37b87dc9c23154433a4dfb85d637ea704c2e71c110ae615c827c9c1f0a7416982149c1b059c0b482d89bd31abc2e78de89c170eec2514df38d5a37ca704c6ad0962187c35e4e0785fe37d2702c7630e371f5c38d4e039bee0c82700c7630e931f5c3a44dff86760cf42514dfd8b5607aa6fdc4b10b561afa6fcc129096204d26fbc7d50ec5279618082ff13c937d6114827c9be712c435e4df18a560d526f7c7250f431f4439645f19bca0ada2f7c5ef09ea17c23b5c3210df31be43b546e98dd21e842744deb9bd61b5a6f6c1ff1bd71f9c3a2c7bb0e891d063f187408fab1f5c3ea47e18fc61f826f4c30309961b5c6f3c3251bcb1f843f187608def1bdc39043298e361f5c3854327814e02b449242b786520adc1934de387720f726f0c2ff064d) (q (ReplayFast.packedGroup 6 0x35343408d4a844331346a240c5818a0e8c7c040c59a8a0e7c6a0405787ea356471a86850aae154c6ae40019efe3da41b88001075a0e941d580c51662324c64d8c99192e015c2a38221191610ac1ae877b0efa389c3c18119190e00e40418013192a0d0c60b8f0919461a646504343805e117c7728ca08443151c0308ef51eca305c00580230792045413983430ede1e840c581ef1c36180c11040c59ed200041d28f0707e23da400083a5075a35147bf80c5006e3bd467e8f17002604646a143f389a21382062cf6900020e941d58d3f1efe0dc462483c9005e023c067805506861dbc1f987070c0603140f782209f0f0c5416c4f8584e609e415986951a993e0e0478e6f0ede1c1c06281ef043d3d8e1df8eba96970cc402a815f169500060008ca49e93385c33e4f0787e234b2000c0011e91354e25a86c29a873c1c6654c9f8a1617f42b040019a663da41cf806506e2000464e8c970a76143c64a87a7182e39bc71387ad0ac217ec64f8ccd8aa638d2000cf6900ca0e8c69e8001189b0fd471a85531aa500066a180651ec601943d3833100aa057c1fa8d591c6a154c6668c4d00660d1c067808f0001350e7b4839f00ca350a7b3c50f1ecd3e061d48d3e9eff072469e4f7d8746353a776c4b307b935661fa8e350aa63562000c76f0ee6001438280ef0001350e1fa8e350aa6350a5a5c08f005e2d2a737c02f1cdd328e33f8693194609e47764f69994a022c1f681c907e234d27b0c2c505390d4e01e852106a53d261f88d4e9e7b07340454ed9807a3b3e03280849c1f00cc22f4d49846603aa5a6c23701d52d2e7678e6e8ad706dc0318dfc8ad31d743b944e38ad6138c2b447e38f5615821f9c3f507e235221f6c06506d107d603287e283e319e433983130263135c0a8412f8776027a06ec3111c1d036e1f883ed07e6351c5a58b4d189234fc6658d2d011e0cc4737815f00aa1dbc3b980050e0e1c1406e80db00020314098812f03e207d47b04ecf800a1dba75ace1d1ce93a7673a850f00661eb47138f449cef1e143d94e758a1e1592399c7331d5939be1e48e809cdb1aa430586a69c87386c64c83f51a91386e1f883ef193d37f61068555033937ee2ad836c8fc715341b647d7802239b23e8cdff1e911f3e2ac8e9c833f06d40cf47c9807e3da23e3c2ed1d691eee0b28e428f731adc25147a985da37f23d3c0371eb51e9602f8f5a8f3b0e0479e479b866e3b623cac05d1d9d095607182548f271ab473a46c98d9239ba3c8c4c91ced04d609481348d831ab4360416f82ba05ba09bc129026d04ce094813286830cc41a0434386620d0a0c5c15f031506160af818486bb0ccc1ae418782be061a369c6af0da51b5635786d48da31abc36847898d5a37ea3b6c6ad1c351af635686bc8d7f1ab435f46d78d5e1b5a1a3c38d068d1c8e3b68722891b1e74246475f8f3a1e6a38bc79d0e2d1c063af87008ddf1e54377477f8f2a1dfa39bc7bb0e6d1c363dd870c8e971f3c3a547478fae1d1a373c7d70dcd02463f180908e9f1f8c3a7422f8f7208ba3c1c7b90f911d763e3878288371f4420d40058fa20012274c7a909d11d6e3d384e88eb31e94274448d8f2612323a3c7910919106e3c4841a85871d7416147038eb60b0a373c759058508be3a3822e81231c0c04840058dce0012377c6ef00093dee27e85c29ef3154c1b34ef580c23c5a756c05d1de909c619c8270834305940d04e8f82c63ab219ec33d1d1d3ade2678eb69d0f00c474340fb8d6203ea376c3370dd91f0619b87c09ccf0cdc7334e6380da398a30bc6b50c2d07760b381dc8dbb1acc36e46e18d661b82371c6b30dc506760b2819c877b0cec1de417f82c605fa0bec16302f905e60b1817882f7058c0bd4351866e0d421abc33706ad168e35b85a28d8f1ac436346c58d621b12361c6b10d850db619c836c847b05a411e4421867a10820bbc16302ed1b2e35886ca9be70bbc6f94353866e0d4a1a7c337069d0a0e036828288ab155c22a4e6580da39923e9c1670fa5397e0348e5e8ce30c5433840bd8d6602f2718c0711c61393619b8e4c80af015c02e8c929eef0b4c16782949c7f17d42f54291871a38fa0c4c53b02be0a440c44f7580c605940db820b03393dce33286a49ee317dc2b04f61891a0b0c7b087929edf1a047764f6d807a0e7c0444f6b80ca391a1a3c033068d3da609c80f7003202d27b3c53705223b427aec0631eb93956041803d075d1cb629c872d1caa3ac27b2c06101053d8e0e48f1c8e431c841618f618f3a1d7277ec23f01f91de603181bb1e051cd63af87348e5b057c199872d0ef2062477e835c9ebf0eec1f14f5d836e020a7adc1c901053d6602f80849eaf020c7aac00901953d4e74485649ea300f41d4829a9e9f045400580829e9b15442cb85069c7f00cc73f8e1d068d0a467448566850705941488e3e833f05940cf819d05060822781c1651e053afe2ab8ebe868f0cc428783469e97381418f4f3b86663cea7a4c60d094603a42104f4785ea056a7a2c331068d3d0e34d847e9e83057c0c4465384e6194a3e9c59b0fa53cfe17b82d89d4701b40b282911d453cf628686871d6138960b28e249e7710ac1ae4e258512389279cc06b1c693c0e2ac8f029e6f01c471947b58e021ed42b24f358f6a1c02764c06f1d91115619c806f08aa0db2799c5170c45) (ReplayFast.packedGroup 6 0x413a826c2ef2099350e01a8d42a04306e48104f6380ba3d8a804c52d20113be61c78ef88d830bb43604efb808e3bea75fc3391d7d0af629482bca0cf14ac8234fd585e63f527f0c4bd1fc10d4e1d583529bf701c46fd4e8f80923a3a7a6c30f01fe3d343705007895e401a832c4ab05ce11b426d8e231fe9418e0c68ea69f1b13247c650618cb2198c801505f89920c0c323905d9fae0ada82dc4cf062a1b8282cc4b309c1415e16f831ea09712bc8255055898a136a829c4c10956136a828c5e5017939a626d8e690da93cee26b8f3aa09f18bc362504d896204da825c0a9026d195632d8654a0930c6c26b80bd0dc2178432a4131863604c21eac03b03863f2215ec04102fd0a061e783d5094509fe14082bd04fd0f9e02883e68187143c77c8687018531263938c48a08f011c1ab4f718a163dc2729c0611ca541162248676a08714dc3408566848b09140b7504188ee1a9a81fc0071c8d40f6122899ca07707041354f539ea6061a64dc51b006a117c1228c9a9d33005c74c50398a1e0d1281bc0411f9140d60228fc8a06718048194f338de23cca819c555041a3c02810c6050a9e4082818c6050a3a1712696c6050a3a34b2817c5510bd940b601c80f8a05715042fd8389034e2d3a814c50b03521592813c4b105de1afa69fc0711a7d40963b1831ea0471cf43b34f039e06116a193c327119d408628e858c9c4338841a24eff8b2e3bfa80fc915015a231246cc8bb015a236280ec6270c2d38e671c85c2a03713f42e447b580a61ed280cc05306b9405e2cb8e90a02b14dc3428566a02713d42e45011814e23aa807c3a70d3a163a806ca2301e225c2805c3450ee201f2804c25f02f1401e0568136a00b178c72350038b6a16ec283500189523e8a7ffc4d50cca044c22d4ffd85f212f47f08e290c4e3fba7fdc5810cc20d7c2f181910ab93fe619187518ea21d927fbc6b70b3a128a7fac4ab1f213fce086811100413fc619b833b07b93fbe2dc85b30a0d3fb631586330a0d37ae0ea80c11bd53fae27b84eb0c753fa61db83b10a9a38d26f5c3090bb637aa7f3c0b100410f962de83e49fcb12ac7f142bb8ade0d7c1d741ed8166050a0f4c1ed057607a27f1c2eb014e04da7d3c6ad1f4d3f8617c86c69f6b12f47da4fdf85be3eda698cbcf1aae06a46984fdd8a5a05fa32ec65d09a61b827edc5bd07b93f662f28fd89f4f3e9c35f4fd986321b8a190c3211faf379436a4fd5896a38a27e9c1d50f8d3f4620f80ea9f9f0bcc7144fcd8922116a7e5c0ad03d53f26294817a9f8f19f43534fc5895a1afa7e1c61108413f0629481789f7f197c3704fbd8ba21b4a7ddc74103fd3ee629685290d953ede0ea81ea8d8316bc25686c09f6b0be47144793895a1e4a7d9c62f0d8d3c162928f048eb7065475346ef8dde1d6a7cdc4c91f353ec618186d49f3b132c7ce44398f1a10e27d7c5d10dad3eb6118826a9f5712641f14fa98b96364a7d3c48d0fb93e9670186bc9f470c846fb86be9f4312741f14f9f8fc21b5a7cec5cf0dad3e6e32386d49f33060413d47538e8a1d4a7a4c5511e913e5e2a886729f2b155c1b34f938bb61b5a7c8c0f102693e3e2658f8a9f1b194436a427d820e09f27c5c3070c921b527c4ce150a9216327c0cf81023d1e363c687e89f0b14b40bc4f83877a128a7c0c71b0e253dfe29181789efb01bc1b44f69807605ea0fac3a503e93d8e2a381869e7f18ec31a82311e7d3d5671e82d8842701a4109470383fe1d143814f3b86361b82793c4cf0dc13c3e11f816e9e1313dc7934f07808205ea70dc52f1c35312628d8c489dfb14bc024817a9df70e6c1aa4ee58a5e01241ab47b58a720e1401485110f693ad60ee82d89c7b167c0ee4e3389fa13b431d4e258362389270dc04906a91ed63da807c9abb00241de4445888a10fc2514d59865e056a6a6c1f707cd352e0238ed49a8f04e4755417d84ba05f26a2c06f1c91350e28d83449a830ee42d14d2d8a9a163237dc54100a203440fb807d0df6061a0cfcd2d033e13ac0bd4d3f8ab60672696c25702ed33f67aa808499f70d1470e8564999708c41888296994b123c22d4ca389d6391a650c03b0111326e3bb86f302dd3266291817a86d701941b5408780ca0e940434c978076020a645c03d0756021a643c20f019531361078092989300d477e816e87cf14ec0d4818687c30f8424983e6982f1e8460b8ead00323bea60bc54700ba1e8478781868427084c2aa8e3c969f3ad47374b4b86260a5a598c7ad1c4e0ffc7404783847e000a2cdc05b1e75015e3138506800332941f8805700010d0e2158cfa80030fc400041bb8b36025206bc3af007a3d72000cf691efa000406b81bb00c63da41a1808281af035c69a477d83b2141a383c7ad0ac10d0e01e8e33075d035e00080631c6503162cf8095812a0772061ce1d0ac10006652800107e2015e7b483a51a9d00061f88d331ed200047bf805701ae030c6a383a31aa1030e06280550cfe0d0c1d18b4f19fa34d41978f850186332c7848c49019e3e0a061c53b066201540af80d900662d2c6248f631d021dbc3d080050186062a1a1cd4500ca313206bcef501ae033c62583a31891015e6a7806500ad0886032808281b70f1c74040d781ae34b41d18d2e81af031419f806104420e8c6a38c49005e2d2c06b80db022a34d401c828d1dca))) (q (ReplayFast.packedGroup 6 0x175e3208f3a87d741c44a8427b844e1d5a0f9c2c103e609ea116c4b105de3f9c09a41f981923caa048c6d90882289c56d809120a227bc7e98a71062a08c435980c103f217342ee85e102b60bd425d82d9217616ec7dd41f993de3f4c538907f062a08c4434886d0d66422c33786692006056c17a84bb05b2432487940918db22b6c513844120a202420f6c0f503d902464f78fd314e228e418281d506360bb443588670d5a1acc060809112ce0bd425d81f9017a17342ee81ff0e862cd43738601044e42f2115c5bb0a6107e618d84d7043e02f410985e10bba17342c289ef01823f4c53886011f7643d4298852b03a20f8403f809283073bd40a8409181820c140ea82ed0d5a04a405390710e321c7c3a087570e1a1cf40fc81ff045608b406a81eb03ca15040c185d707d616b401480910ddd3f9e7098df294133f7c3ebc73d0e3d1b660ad8adb144e110436c90ed21e21f5c05e427d941209f44f447d79fce0bd418d84d70d6617743eb82d903ba004400c8099013a054408a84a308a63cea7f3c4bb21651f5e11a831b09ae084c2f085dd0d663cec3eb8fe70c0242cc87bc34907c13f9e17a8e0d219a141c3b588808faf08cc11a82f51c1a05046ff85070aee43d410f81d1010201fc7f387d6a1eb05cc10f419d80da0672878d0f1017943ce1f183dd02720d2431a826aa1e343c40ad47b983aa1ee483850f189ae17842ee907f062a08c435982f51c1a0b640ee801d01320544089847d1e76420c2bb821f02e6425429590d6a1df03cc07a80209e270d2478950ed8db2414456d47bb8b46141a36cc6d9044501a675187bb00d204c278dc4eb1e35084e10987bb00da0542875c1ff21d31d143b390568db31b6405e8adaa1cf0d2484a50e385a60b243be50db831e01fc0e850d785a60b241344f2b818e0082729c61921c51b6656d8a2708820c642f490d71ca63cec36c90db09de13c42798f2b21ce19e487585290a3a09b4112820f041a074404086b302b6054409e90e8a1d708940b9857f0a61439e11883190d66439a795c4f309e213bc36c85e906321acc296851f044a083c106820703a20204795867902b6054425d90e99fe6114c7054f2b8d6608c479550db8bce17a418c86b321b608d4873c2071e55439611a8616a1c716ac35d4e5395b6289c2208e529e673ccc70750e184d209ac86ec04502f5433e17f83249ca7179c86e85c30a4a14a428e86a904da433c23b865f044a083c10681d11ca604c286fc1230e2e1da286ec3191cd6435c2f385e921b615ec318853102e6089286dc40b21b3229c4548506a1af102c86ac76b158539ae11a86291cd5434e85c8356a1a308cc01050cf8c621a82789c47d212911065138adb1e26110482880bd13de1734060831b0bc217747e98a7110da1acc7dd85bb0aee0d241f0821f018a0704862825b0a613eee4f781d510d221b435984d706363cec866908312ce28e483883050f733eec38c444195b6289c789844120a21ee405e85bb0b6a1acc2f084d706363cec0ad90cd85ea12ec7068dff0a0e08d430882d92192128a3dcc2b70ec61f543dc50cb8142050a863c7150249420e3379082a187075c01050b9a12a001c01e8e3507691ee63c98ab488830b8c56d8a271e26414410f82a1215a0c7c3b1871b218642cc10f82a103920aac2c290c7063612ec7f882f50d66383426b86e50f7242e416c90c907c6110405881dca1930ee41dd81dca1730b4c6a090b88f73155c336844f88fa0ed2220c4f509fa1b943dc86790882113c1da50c7a16612ec7f882f5043e161435985dd0bc242ec18d90c59c1a42e416c47d7817219ec3eb8150a18741c44bd50c183ae085285fc043076d1df6706877d05b142f616c90bb818a077404e83e2a173094412682350a62141a85bc041193142d606089e8a15b0c0485650b38ed62ad2858c76b138142be30080bca15b0bfc4f450ab9d32141c00e80caa15308d416c50a7866e0ce41d750a592f6412c55a50a389de13ac33c50a187fe2b1284fc0c1108d427603b89d6a137010c1ab5099803204526f7cdef02dd425e3088506a12b0edc1d780651c69424e01b8f650106421e02f81309e2742341118f1305421acc18c81c90396135c79d80bd040e083c0a88f4706de154416c82350cf211341da4f13a10e1acc159815b04620c5417a84d71e7602f416c8f130b3e0544848c09903b9421e18c86b30566056c11882f509ae3cec05e82d91e26421a847c24d05b142361558224a117135c36e50898b522ad2843c21102a142162f48506a10719a4283500f8b5e403a840c2ff1c0541fe32f8f3aa0fb41c483bc71b20ed1dae17187930f8e1f7c15f876aa0f70c4c16c50798202049283bc763056d41d606081fe9f8b12741ee45a98b523f12839d0690d7d41c62588fe28a630d24298506f8f1212c47098fe2a0db141c8218197052941ae2d58d9ca0d31f7c37c82b6a08719643318506a053041c092500f815607aa795cf2b02b52d2e1188b4a8363177c2f18506833f06c40cf40c38732030a0d9c1b31df9400629d90289f5f0b8c8004b4f87122d3a7c8c3091f5d3dc629a8f708a33143482142458a3209126f5c4cb1bd50f9625c83e49a9b148480747b585ce3e4220dc1ab0f6908be0288d4c82570cd420d4091825602420b0c161045d401e17590069f1b0c1c7c6504f85ee) (q (ReplayFast.packedGroup 6 0x5cc0e8908703da02124fbc40513ed297e8568fba941b02f42f085dd05ea1acc18d8e0d1e76135c11886710cd20b640ee8019003a02742108507094604f44fec2670a5a09aa4c9c99303aa0c042e690e920e9264e1ff89fc931b1ea411187a915162084366823f012226162028a6c92cf0c0c88482b692bf408c0f5484782921f42410cadb1bd6280a3ddc23120f51ea60a980c48da709a416c816b03a6079a100c2690a5243820d7d0c905b103160ad87a9035e031417b86c7097225cc36980c5035e0bdc363848f0d8a1eec0d780c505ee1b142dc87a90d8e12e44b980ab017625444c9821d0c0a2524870823112be060410086a1131e192463242018612190410047d7897216f436547a9940606bc17b80c50d8a1b1c2d284b90f511eee30080fe8f530bac05381d5214a1d563eb81ea835f06bc4bd470986060c920d7c1af02b5049e03b81268cdf1c643f0827b86122cd20f9c3050fc21d3c0f98756835f06bc17880c504f608c4134826b02d603b4384914105d619ba384c2ef227637e21f5c0a703aa079213dc1af07d60bc40628ad903aa029c17581290d5a41c438c871f0e7a07943d4816b14be09a4182827a87d706bc17880c507d608c4134826b02d603b417580a70cdf07548a4813287d70bc40d7821d018a2b6409486ad05de029c0ea90710e321c7c39e81e502d609a41138757060a42d44d3427d80be020a0d7ca1107d61c643f081af0e12283c18680a7043a266c03b912104fa284c7c78c6717d227a401b8ef51eba44b213ec0bf1e7604c41b783f11b1d06be3378a1107d61c7438a871f0e7a1c643a780a705da211c42280c50eaa089c16682d3046a08c410e899b00ee448405f87bb01da09b40b581e5035e0afc32e8f3b0c8209f23ddc1271f02118c08086a902a215d424c87ba835f28441f5871f0e6e44f40d785a50abe181c35486a10aa219f422687db89aa05423aac2f1018a09a4135816b14220fac38f873d05da0c3410e913f03ca3bf481a81d305b2125425083dc8e1328448378a0c8cdf28443378a0c8d83160435440c5818a056a2e8cdf71be5031617880c50d6218ac31985d1061e02f479d84d71c1a154436088211e9a3fb407d85dd12e61b4e209898c8d83174406280bd1e761734178830f0d6218cc315862f14061b040ea914b0e82030481781ff0b3e0c1479f8a508d8302f479d85510d620bc41878e0d0c6618ac7e985dd01763fb4855909f014e30622e8c0c50c5e0c342e889511326263c0ea83090d821c243aa898d03fe1d143f38fbd22221b4c4af89850c8208c4886470985e23f4c05d89730156319a360c0c112a1174606282f1140603040ea86c10e123f8c56a8adb090a17441848ded1f211c260ea87190e822b5456d83090ba207fa360c0a71fa6429410e871f0e1a035403b89c8818b0314360840b13191b060628fe703fb102c57a40c585e20c343ed86b31c1a135c8a2861901fe3cec10e85cd0bba178430086030f3607f44c8894903aa030403b86c112e60f8405080c501aa0b6438482310e82257c18281fe83fb2b6405382eb03aa3cec30c90710d821c6438f87410e7a0794060912103fe07f418281a5134e270441c89670ce241fc78990829fcf18647f347dba28a45346f589928d830bb436087db201d453e26a811302a145368a286191fce37ac57c514b8e721c6417580a7214a07ac2d280faa14b0bac8524fe79fce41c28a4c7d703c9451630c9144a28f029c8905145942225447f383eaa287149428f8606a283029c4c847bb8c0a180c2b687ba8dbf178436f50f38bba43ca89fca11227a16bc4fe513d942225441f580a70e3e1cf40f4513b8e3e029c0ea873d03c944e626b8dfea26f3d9478b8063053944d60cc821483373fb4010819b021e44b2825c6b11e7602f426b855120953ef61828fbca26709840a14ee789f213fc2f54d019e3a00e47734755931a17444a8427f85de37e208fc651020e09fc68087550d1e1c5c13780ed023d44c620e86570c5243925e3c651020e2f1a897c49b02a12b1e1ff8ac694b329843238a58a25b08c4149508780c2421a85ac077216a4482433c2ef0962219a895c119177d440e8818bd8a2530b64250809ea24f03e413351258a9619d2891c42109454486826832901a93e061778f811bf1447e88089a68403176c1004f5780be3d5a100c6d30fce1d14100511da1fe446e0308114a233018402f81509e9f01847a7511780c61dd288ac3710acd444e7b287a502a144462648f90a21f03b423181268403176c10046658cca4436089829688df11bc56b510b85c60c0c19291098ec21f8459a47e3895a0f3435f464d8c9a193c37487e2a20f022c5f4510580ee01e44da510397a2069c604420181820802880c07717d109fe083865104fd01a626b831b00d143fe11980e104cd43f617186bc8917122c36a50fb814204ca87ccf4b02653ef63248fbc83e707cc36950f589961b52879c5b51a8143c62a8867ca1db03345f44f2b8e8202f42e68f2aa17b18c40b9826ca09302f42ee9048a1773f7c812c2df0e764092825cdff011905c60b8826684273d2c825406980d2084c8454fd38b7a03ea7ddd0e91e553e4e170904a9e5728440ea90749c2737a452f4b3589963e4a4b3c405136921ae0b490d090cf1afc709904c8e87123c7d546ef89762ad2337d06f12a1) (ReplayFast.packedGroup 6 0x58c0b98f2b027a141c6ff85ab17190296151831104620a5432c8e531f7e18c483580a482eb031418882a304621d6c1ad8175001e20e4041910086b700347068837010601dc58541fd841644bc1044175818a08c4151875b0622394c0ad8e8b21c205d413580f30272403a0d6cf1d1635047e3598f2d0179029618888a9114e41b2048cad903fa056c062811f014a024453c82e3056e1d843b187e10faa0d6c0d68adb0882384a0d6c1ed077e0c5c17a86b309ae3cec05e8e0d104206b410385e902621b546fc8ff30cf111060fe811f014a29e404882b70ec21f8456d82e31bd23e3c579435b85c608fc2e390d50b52292c56285ab00f21afc6ce8a95090a3e2c2204091818a08fc10c8985213a2a2c15b87610fc23e3c0489104814b03140fe811f062e056c17a823f0caa086405286cd0d663cec05e8e0d041e081c2f481311bf20dbc33c835b0db21dac3778a0f0d772ed41f88bfc86b7031443686bb03da0d6a052ca51018a07f40ad8655043229e40d181ef047e21744e98737036a072c0e481c1176a2f646048bd100aa14ec28881870e5e1c9c0b780a500622e9c09c8bbe93a707f406286550432056c53c82b710ba0bfc3b087e1062e0bd45f48b69036e070c7068d6b13a6283456d49d383da0efc17a81450292274a506cd1104f243d24e9c6d500c243fc410802090bb171c42e90d5039216ac6064655818a07f408f815b14f20acc5f490b303da020c06480651b1e0fc4659411f94a207f40ad811f0556031410c82f51472274c17182ff064a1d8c3ea8a0d14da0efc18b823f15062b6c36c86b309ae197479d80bd1c1a20842f3865508f615f43544a8385c60bfc19287610fc23e3403c8a83028a03446594a839a22046c6f48d9515d211dc5554a6d85c6422486a4a3994a207f451c811e835b0c5c17a8205035928e6062821913a60b8c17f83250ec61d943ea8715141a0aac5f481cd03861aa4887826c93a7031410c89ab88162a2242ec5c70d7641ac86a46bb9512104c538423387ea03520d6c23305b1047e06281fd044a414408f8073130a2a2c56d82ed0e120bfc3b087e11f1a06b426586d70b9a441403b8581159620dc41c8607226211dc80185df86be0ed20d6c0772161047e52881fd02b608940d680c520a2047c15b82ff0ec21f8435d8adb018a1cdc0f685df1eca2ed426583f50dad177e7c683170bbd1cde0f6831705ea08140a682330f4a2c6c16c45df82a21354565435b8daa3fca08fc86913560ffc062822520a20c5c0ad82f510da2a3453881ed023e05147b286d51fe62a0c32885df14da3df4233835b17ea1a545fd45df8b02217458c85df0e6d21761b7869507691cde60783f517651b560eb80b1025d047e0ad83ff14e207b4062822520a22a34436831705ea40bc7e881070daa047c102814d0f4a08cc58282d8823f0c5c0a8849b023d1b560458a6d178e119c1ad8f950d2a2fd208fc1070b02177c08f8ba907ea2f1208fc1071eb63d74032811f0da9177e30082070bbe178c862411f8c0e08541ea82d30002069c08f46d59a320fc464746bba16629e20d6c0c503fa0894828815b15b606b451c885b10ba0adc3b5830309961d843b38a4b0fc21c3425d81ed0dae40d41fa8cb2835b03140ad81ad135620dc41c8f4d056e07b45f487611eca1f847e88f8d13a506b6062831702b60bd45f48b69011638342c08c8d056e1dac3b087630ece1f5439b81ad1eca09de0f68ab4835b1f845b2830705da1ab468884cb0daa190413c82770d4206b43ab861903bf077c35d4c8d82b603141ff8a7103da3d9404180c9205e041c5e08c8d20ea07b4041806507e2341a83aca711d7602ac61c41fd818a086c0fe904b82a6031410d8ad520de25ea81ac2f5017e07e406a80f3219540be062886d15063f441ff8a709fa30c5c26a81510192031c0f68233004203cc7e8500f804207e40eb91288eb7043c3ad4fe7880a2aaa7dfc5250b8508ce11982d502d20efc0f6882103f105d607a817504d93ef618184cb1f77379c36b4f4d87fe27024fec26713fa05ea795c5290b853c4e729826902e64362745c2310c6218a48364e538d6e3a2a71ec4f50b853886087810b004137e635a90a89be70bdc7d94d599c4205ba59ac0991c792a2e03b89aa931b3c5c01b80110169261603b89a6818b261435882f7166a263406249e99c1a284a062c985166a0bdc35880c513d208c418982d9097a0bdc7da8fe1037644ca509c4bd1f6a412c2cb80bc93ef12e407d85b72095261659a8153018a2614150821e930b2cd40a989e9130a2a2c16f90ad063e3cac3b04985818a2cd40a989e90d9a08fc22089f703aa0bb44c290ad063e1d843a080bd0b9a41d2507c2f513de03d401b8142930b2cd40a989e90d9a031411f8441130927be843808483db12ec17a81ec93d32b6c59a81531ab237ac50989ef141e27a46f6c2b70ec21f847c74d59966a054c06282ab043d2cd66ac80c48f1b1e3421a4af5883e128a0b8c2f501ea05c252fc715024528367298ad48ccb0c4c332488190fe220401048219bfe12ec44047a993fa3c1c13340c5818a0bd441086b30f52263625e8fb5063602f4706859720951ea63d4898d0445264e18a8fbe931b1ea44c688210d661b3406282f5047e135c18d80bd1e7617342ee85e1141a01a452f86d9132612ec866821f0af2)))) (q (q (ReplayFast.packedGroup 6 0x3e7e7cf8796a13313147d85097859a0b14134508f9ce20ada844c0e501f1421625e86caa0f70ecc19b83490a0d41d603c8124a0db010c1aa506385c61c22825c5290b9140e673a8e1d207140ee2ad9002a06b39341a786ed0a5609b276dc5251db61722817c51f0a4609a280dc52106a92a16324865115093d361818f4c92bb19244ae5013894e21f2734c4c51cd1403e277901a9ff316e42de83569fcf0bd4435826b04d2058c8774fd189760f727b4c5291ed13eee275901294e712a4255898092d329cc80389689f4b149c1a74f9d8a4e426a7c3c2cd058a09ba6b7c03904dd354618a8669142532860328ca09a5f095c8474d2b8d6608c47c34bd5828a03aa5e9cd9b17aa069c0d58bd297ab2f2c0d48d2a979b35445e681a703562f525e6cbcd035234ba6a8cd5117fe06946b74f998a5618d2550c46d08d62a827c7c4d902b53e1617a8f779c1a434416c4f5589ee13ac31a4f4d85c63e927a3c7d50f2532b61828f98959f11942368ace819b32b45ef80cd18b53cfe00890989e5b02948034f138606379e6f38f9a93ef0c6c4fb4f05865e331a147c28f02a13a6e7f08f051f6907ee0ea81fa9c733bf47e08eb907c1387e28e8e189c2714b431b4e0995b2187c5134d9d98ce034c5f44d5982720f82647c52d0c790a3e14782d8991b006411b8f54981f0aac85e470383aa1c0a4f4c31b0d660be44f44bfb863641fc32e8114960b297c5824b35851a0aba147c28f16692bb65768cb28e1f0bfc3874bc7806e3a6a452c00911492f166ff909709452ea67c28fc10d8527de3598e0d13ed2cd60738b058c2608f257bc5250c792bce6f38f8c95db033c6334aeb81e225ea574c15304492b560018c32958f3e147e086c489173c7401c801301f9092e16e824a83e71f84357848b03e52b1620e84a295870d6c78a4aab883e03ac16a84a28f9b155c3e64a8d83aa0b943734a8b89ee111a544c60d0c792a0e153829494db14a42e04a6581360ef252fc0190026032a52cce1f0f6928e601f80f6942708e414a424984520922507c3031f7508ee35a823b05b1283600c800b016d274e00c80b693570b7438449859e961ed24afc5bd0d8522ce17f830314c90f9619b833b03160f922dbc4b90b6d22b62d286190d9522a630586748b7f0bcc36345b78b7e03ee31686c280af12e407d86c70b6e16fc02b48a78a9a141a452c0070195228e189914e90db182c7f586748e431c84099485d94be1c7241cc1310e9b083c111421184222cd2398c7310ddd1c5e38b874c9043149471c47c781e2092a3d4c2031eed1dae03b80f11f011cde1f5873f0dee03c409947318e461f7c70443eb82da0faa387cff91c0d1bbe25887b48db3180c05e4655807203da312c1ab1b3518860b68d3c8ba30b8c2e8831e8bd3002c00980828bcf12641ef44f9808200fc13344e589ca296453244e589ca2bdc3258aec89cb19243288aea88831894272862083370c0c7ce417585be079a0b8d03b04dd03162f390848123031404881750bd2066c10c82f70d620c5c7068fe11f6a12f44d581a3056e1d8c39d844103da05c40a1826101e6319c27c80cf196511be288816e82e30efc2d2823f014204e41ec81e903d6074c16c825119be05c46c1803106e2146c6ac419b82ea066c11241eb85be07aa0cdc0910d6217a4062831705ee38345098fd3158e02442f48fb50b4a3f8431782f7097a066c1308143014219543588633018a0c5c31586d91e7e074c181905705be257a0cdc0c501221ac42f48fe10c660c5c315862f0db23cfc0eb82f70462394c7068a13097a11bc32a814301ea03cc27c819b229e22cc456905f11491b660ba8225018a02442f481751fc218bc159865505ee3f4c35883171c1a284c36c90a1158e37b463380ab14951b662f4809105ee1ac40628175062e38347f0862f056619547e98a131d76447c8508ded158d19560ba8a788bd305d40ad45419cfa27f2281c26b008a09a227cc14d1bfe07e2237c1390f51110620583ff15850d6e0088007017105d60ba827788162b520fec6771b4906b663390ed1965062e00e800f016905d610d80c482e3102c7f3414984320aca09ec9fd0076099a08fc3711a8504262378a9c814b381482b409195b2031404883110462412c08f82a102b6089417a8109014a1acc26b85e505b2422c102828d02a10426188828903f90296052904b0122047c0ad82a1018a05c453c82b70ec21d9c3f0870d021205140a4811302161dac0ba86ef13922ad403b81ed0daa020c0108b1b1bfd04260ad82f5018a0c44118829d0c8204243b586ef027a05441028df90ce6272427c8ab500ee07b427d9034827b12fc09e410985ea0c44118827303de108c8a78205041e0b645a48b9316ae272402c854103161cc4387810901b201dc0d68b4682eb22c4455905f114505c68258091018a0c4411880c9021e054414e84bf0c8229e415b87610fc204f67d88ada823f412c7a380c5012208c43ad80a520960c440ad813d031a418c0b88295028a044c085811f02ea141427d867282eb05d43398503218637e20bac4f90aa24304010413da0960244062823102b60c443ad835b16d2082416c912d03a6075c0a4810b0f8e208413b8020814b412c7a380910546412c062823102b605d4831821902920a8c1888231031a0a5432c86631ca60294134826b1e26) (q (ReplayFast.packedGroup 6 0x443c78b44e789ce2c7a2d8cb03161a16c459586b71712154c3e6850f1c261acc1e48e6f1c4e1eb471f81630d6a1adc19c85530a0e14b45c5806516e2158429d87b716a92c3619c86b70d6a058c5b68b6f0a52154c2834b039c262c0c585c83516d92c0e5b885350bf6143c2d887cd0ac21eb47138e6f00ca384c887883522891f36709867f21d21f34343883517151f3619c86b70942126c24a816316f22dec29486810f9a2df22d8c0650076443c2d84b018662384c57fc83517050cc68878331044300ec11047b782c6427c296910f1e46156c71a87b716ba1a1c7b98ab88f6f443c24d849f1c4a3c0a2d8c3a301110cc6198833916e2443c35b86b502c62c4458a8b0d0aa6141c2968b170b622c0457f87b7193e1eb47138e0f16063ae412e8b0a8f6f1edc5884b018bfa142c7378e270f5a15843dbc53b1612186e0388dfc8b631a043438b19161e447c585433196e2443c2ca85f916422c44586850b0a6a0f1c5938aff1cde1dbc3b98e270f6e1eb42d88c9f07ea2c041988b09041634fa198cb0d0662057c3748b0b0c36097c58b4b279c2644041fa8b009643019489f4b1d835201447394a978b822dda22fc45f1c3a323a383ce0f168a09745af44e78a1e383c7998e2709ce1c1a536c06301051e9635b85490d6617aa2e0c6b70d6639d42e085490c0617aa2e0cb750b820f1c1e48e13106a2cb488083f11675170673a85c10f4a1acc536820f0bdd29b61f88b388f4b1704709835916e2443c3d28a97076600ec13e85c10f4a39d488786b31c2a3c1c1f8913316391e962e08e1314da17f45c645c1a29639d42e08e130d6e1acc8a08b8707e22ccc8808b2103522bfc3d28b269667443c5998b1d03523aec580514b8bea2e1c899c6b30d6e39d48a08b7507e239bc71387ad22654506106913b8aaa17ca899cb6916ea143c29c8b7116861e948994e9d87e22d0a73ac3ef172529b635b86b114d92cae70988358d6e1ac482547a580761e922e0cb750b82384c887883481b7036c70e8e74906b0f1c4de45c19c262dc48878e9d227626c441a85c1229a2e0a2e0d10f0d6e1ad43588163206e14a459585070ade170289dd10f079226f274ed13b1c2614e45b8910f137a3a7420988da9ceb14e42fe8e74a2772d1c8a083c70792452c89d514d8a46443c7838b2ca297011488785231e0e443c7e48b2ca2770f241e3913b164e443c81b8b5ea28b3c5c596513ba21e0d645b8913b13614506709910f137944ee89d83b2963f443c1e383c9168a40dc58f50a78b02429a874c52d21d144fe01d910f010544f635a86b30ab20a2c33a5133a266159289dc03b04ba17a407e5133963644be0d48b5682fb01140be5111970e1a045ca50e98d6a1ac431a4b7196e244bc1b88e1b21d1384e88784a1092a0f7c81b83dc96e30dc4887808a96d7443c77e4b598cfe1ad43598b6b16b244445b94b598cfe1a045ac8e1316e144be89783711c362dd2897c389170e44b60b18523114d43fe35a86b30aae43fa894c02b01b5427e35b86b50672427a890c6b50d661564339511f8d6a1acc34a91109c271ad43588e12a223155c2248672991f1a1c73f425f8d6a1ac412f8c8ea21f07045b44e1384be384a886c6b50d6619cc33a842304e61cca884c647172d1cce3998e96914f1adc35a8339114d4406020867aa1ff112433e50e996ee42de5ba8379163541ae2258f7c9f671adc35985530be53d8e02e8e729ea700f41a84ef98a76159a0e2c1c51f9139ce29d8f529b43415473890ce96cf0c0c2548e7296cb0bdc25a8fb28e070c3c37045178a2e36b41c38dbe8a2f0dec1b98db283731a4c0dc851717d216361d58f3c8a2f1a443498d950a2e06e4349858d1b1e0e7422a458d8d2643a21a0c1c5216d06e634986911b2a0d045f481b90a2f046c68841b98d26360c3488d950d16368c1a08be91df21ddc37987010ede1e8483586f103720dbc1d841b98a9611546c781b90b1a180c120c3ef1b4106e6029802b0a2e2d9c5b281a3038a06e403e8d3d1ad603440b78ead1ec60b9412083ef060a1c0a87ac11d19bd0d06835868b0d261a446ca8d831b460d0421181f51b1e10ac68881f51b1e43a61f8814519650d060e6851706d6363c87483410ede3a1474b8d6b0506018c6888f1d0232337a874c3bf07923aec6334e978a8e3a5a835c6931b061a446ca854b06e243d2220c6910d26365422085210d2643a2378d0ff088315f42bd89b10d26148c69e868b0d26148c290906b02da142433f8da31b0634f401a84410de23d12835c6930a3a41ac8804fd7860613247eb9062a20b018c7985101a1fe15ec2ba8a9ea1ff1a4434985210af6360c2a58d9521eb0dd41c78be91ed6363a876c49709c143a65f4838f1b0543662598ee309c1435617986c49ce70b8c7399054a1a312ac46450cd85e63f4a865c31d1f1d43162a68366a18739c438450bd85ba0c8a122c03104893fd61738ff48e5b01743964c1780ce305a7d3c2e31f4d42d617a90ef10d609ba4f1c30713c53d2e1708f4a9f3f13147cf84da86db112c1b649eb86060c0417f89eaa16711ac4d8503b8672059481d4bed97da0e245ff50b185da1af2855c01901f142a617581369e973d2c09b506d8a4241b2852c52b06ad0db6037836ca143004400380b4a13f156c2834f9d87b23e7284ec46b122d426e5ed837717b9) (ReplayFast.packedGroup 6 0x141c2908b75171a128424a83dd01a20e2c1e3891486772e340618b5103c62cba19cc2d30592099a19bc16d03d109765ee837d17c1062e37e899c816f272423289c6803b00741e683c718d1007663a83c91b61005e17090ce801f02dc19c818b111e1fec00784b709ba09746ff400f894e062c4478867001e0cec19b801d07fe005c05a8e2e894f062c405888e8317062c40184170a2e22420c5c18b10ca21dc40184a70f6e105c41247b78f6e20b45b38829211e2c3c82a44a7912a129c3f787b710f91fbe44a88030fde2212253c895162e12fc84784db094e20d43db8b33111122564018b67211e415444d9013082e2ccc4484885882e22da43ec8b90952423c45084da90ef13640c58e3a8a2f145c44a4817899e1b72384c2e10e11204e18a86e28fdf02dc05e47e3898a3e4227fd103034a06ac6ba418b89fe0cec19b818b07be12ec25c881289ff055c43e888e8317054c0c543e586fa0e5c5f540b787ca223c0aa83e5111e02dc25983370676062c1ef44f1865e2f4a05bc877002e1fbc43b83e5111e1fec27f84f1001e007426f84dd016e17246ff87e3066e2cb41e38b288fdf21dc1f2888f0ff6003c00e84df09ba02dc3f7882909fe13c42e485af01562cb46ff4017902e005c442487787ca219c447480b8fde005c433880a8a2f118c28b90a710ed0f961f2887c967312f407e814287cb2ce419d833707ca18047e843e596720f944094b399672223c59d8ee696733b9c5a284df1671228626288a0968b1fec41a888e8b530b8c2d44b4188ca39ea59dc7b710691fde3488f3a8f6f1edc3fb887c961f12945878b3a8f6f432c3db4b3f8636197259ece231fe91ede3db887d08121fbc3fbc4bb16711ede43e87f7219a100420487b710151fde20487f6824703c40914b3b8956129c40b4b398d6644e259bc5bd1f692cce25c8b0e814b02948384b1986062c62595c6970d362f82593c2f902852c860bd826c963f12e46f94b1da1360e141c88d7a96330b746f34b178d6212f46ff41359c0a04d243ec87d0822200a58ac2e3219d21e6118829f06160a4a40ed0c320a9204e44d801710391fee40987fb10f12c3e19d83371fb5219e25a86b110cd21e643c8b0d896a0fca585c3ef07e232a2581c2e11bd1270e25a88b5899e138243cc8791386145c45a83fd110922d63db8155116921e628b8878938713fc27885c3138522d620587ee90f322d43db81551049204e28b83f3096a12dc43c801710252c0631e86a895ff133422c4a97896a133427049c5886630f24e1c4b31fe1145e19c83370a2d005e3db8339002e0e2c1b989c317f9005e19c83371b5a1edc1b8833706fe005c5f949c386e2005e00b800f010926fe10d815a90cf13446ff47fb8672005c007833707620ebc2c280828fc702a440147b790ee1f8c3db888e8fc70fec3f184b10ff61e6443347fb88120cdc38d904d01421f5481385a507c21fea433c4630986136a3f1c7e30f6f003c096801d0f6e02dc19b880310fa02a43e68c6a8fc71f8c44747b789661eda3f1c3370986219c3cc871b0faa1f8c8269027014216941f0887c912b11b444a47e385de1c6c3ea87e32099219e25884db066e0ce41d7846d112a160441ac40711211f361e483c710cd1f0e30c80ed04591ede19d83371fe20f7c2d280a110cd1dc601b90be8e0f15443008f00809f0e5c287802b068a1dc402746fd81e2251a027c04f01a20e5c03e46fb8a22159230dc2ed0b5612a435f45c1806a3d122dfc4b50b7d16c633084568a5b10ac5a444e785de380c81343318756022a061cb6b0185097e8978b8684bb2e4c0bbc3ef16ed030e5b8910f02c60cc40398a97225a030c0bb8d3f0ab63c8c038909f04e614b46fe820b1c8238d41db84230892097412f8b6f07ea2cda12fd1290ede389c3e187ad04be2e3c1fa8b3e84bf097c1fa8b910a6e3dba12fcb3d16821a047b8425d970a0fd459c4177952e44b40bb8b86845f083c7d9417781860cc47098b71221e1adc35985fd0a1605dc5a9853b035201448008b1d0f5607bc3d08f4104ba0f345948f07220213ac59b822f0be62dba12ec273152e44b419880731c262dc488786b3135e27141db846321fe2d645b989c30ca211dc4df417796e20cc406185fd2252389c3d6900116ad030e54b912d06720cc47098b71221e1adc35a816304be2cac5b68b8300560f24596804101862e242a985070a5a2e2c12e8b55035201448808b3b02ee034403e86fd1c4e1c1a12ecb2b152e030c5c4910f0c35030e5958b6d152e44b45c185fb0a6a0cc40b185b116aa427c2968b8b01862de4038910f1e46156c69f825f07922cb40208b7102ee38d411f844b08923774665868104ba139a2d8cb2b04be2db41e48b2d152e44b45c183310056384c5b881a90df6440459d425f9c262c2c54b912d1c262bfc198802b00e62a5c89685b1076e384c88786b30a1e3a043b78e270f421eb412f89c51656143c12f8a9706622dc42e08b550a76014477c8f4104e6192487f8ddc8b83143c12f8a9716e2058c84f852d171614646ee911f16bd097e54b83311c262dc488781a9106a2d7c5aa825f223e01c46fe8b8b1bba2e2429b86810bf615822d8ca97225a0cc47098b71221e26bc41a8b83035239045aa43318b820cc48968b7686632a5c7098331160216c441a8b128b63019459585b1165a))) (q (q (ReplayFast.packedGroup 6 0x16c0338b8700622ddc5b4849b093e061c22b8461011205dc7a8837f163506f66a6817683132d245cb82d105aa0e0c3db8b1b16ae0a740e782791349061e02d803116ee11fc1bd8b8082ef3b0c85b40df8d6a1acc2a5867280b7019c5c3803116ee2da4359805b084604ac06f8b57037a44844dd9109136d037e5b48067170e072c06f412b8d261a745cb84291701037e0078067170e04ac5c9854900b6108c0188b7701862d4435b86b50d6620c44dd85070a1214845ba80df0e5e3ab413986510cfa2e5a095c03102ed02260338b8703962da202dc067170e00c45bb8b69011204ac5c9853f00b61e0439a818916ae01740c381cb0d66176c4dd41898936127c732846108b21a5489e405b9d2e0d745ab805b1cca2d22095c00f0112019c5c3803116ee2da40618b510d6e1ad424d849f0a92072c4188ecb0a0e2e54284852116ea326c5a380df0ef63a5c5ab8e65220a1184220913c81bf389c2e0408980ce2e1c5b481cb1365019e0188b7706662da40618b5102ba126c359849f0a2207d45c0838101be2e4c0338b9708ae10a43428aa9154e02244d982a70b9e17543268a4080cf2da40618b5100ce069c0d58b570ef22c6a033c0df172600c45bb81f517020e045b486b300ce44f45ab910d09d604ac33b8273051a14b4399412b80622ddc06f8b9303ea2e041c08539084604ac74b4067870214e40618b510a2219fc3478567172a1eb43d587271d0a09142cd83f7168e2d245a180e1051a019c396811516ae108c3bc90191635037e0188b7703ea2e041c0853916d2030c5a886b509361acc24f818916ae155406f87cf05161de4347867d16362e5421181ab20323b743ce41898702030c5a88511034e01740c48b97202a3b742a1418980ba030c5a881a7070214e42888551221a19fc77c81890f5609cc74286fc83eb07d422f8b1a83eb2da406f8695227a2d5c044803116ee0e1488685511ce904ae0618b510d6e1ac43bf87b30df617d42fb85c31719037e044803116ee2da424d849f172e117c58d838501be2d2423084330f2a26cc0da8b5681bf00c45bb845f16360e140618b51172e022429c85110abe0ccc0ae86b10d66037c5ab822f1d6219fc88881f504e604ac7568733171a1cd4323864309d2169c558422f870a014c0618b51005214e43d587b30f423a1437f83e7203201f421180c1182e2d0a0fac03116ee0e1435981f5045e1ccc3238a44845f157c888867f070a030c5a880290a721444199815d0d62192c32290190ef61dfc39387a30f6605bc2d386fb047e2e342fa882083eb1ac43598ab10c92290a095c6b50d62149431a40df81862d44288803116ee2da43598289036a0e1429c89bb134219443248edf203102265b480c316a206ac19d4031894e2da40fa8b8101be00c45c3854d1d923bcc6a68b49168e073c08b8b1a8063037c5b48031072e2c6c032803d03920222018c0c316a2144406f81f51702200c5cb8b69094212540958b49045e00c45a38efb0a4e1bb41f18eeb1e2a04e458d800300523c3a117c7250e4e1e843d68ed10a322d5c5ca81650a56427a018c0c316a200c435a86b102de091411f8b950d363aa2095c1f51702037c4018b9716d2030c5a8836d089613ac7a18efb172a2d1c28c8e4f0489037e1488b7503ea2e044018b9715fa1adc35586b10d6608bc4dc89bb0c7e26bc1e283c707822e347dd85c90b8e34b41b685250c022e1c3c98b49172a2e4c3ee86090a321b3c24687ab01be10c4095463f852208bc0618b5116ea146c01a8803172e1adc25084950d620efc1ee8d431a5a389c5c387ad0a6e33ec28c85f51f7e2e52117c45f16360a440618b5116ea146c01a8803172e2da40da81cb16ae2e1c2a2863f077e013c67d8b430bf608bc5c9463f90062e5c5b481b516ae15140e58b8705222dd40fa8b810d6e1ac431f83c7171a3eec2e4836d0a4a2d248888f668c7f030c5a8851b006a1ac454c8cfb0bea16ac2e38b8c88bf3bbc5b4429196ea2da41488b8707220cee7778b1a85232dd4148838b16350a462a681f517022da40618b5105960b5403281cf1e623b345a3826f207a2e520fac803172e126c16882d5093e118c31f8b7505222d2422d842d1bf62d5c14e827914820e341c78b8703ea2c6a148c63f10062e5c1488d45170d0a460618b5116ea00d45b486b50d6214dc342838d08be0a4473f8b95168e1eb413080e1189200fc57b833a8c7f200c405855b0a9a2e1c3fd863f07322c6c412c03d1d0518fe401880b0ab615343fd8b570c7e20a458d47fb972e2e1c3428b5708c6126c16882d5093e2d2422d829d085a09e452e81190ff61a7a405c46310062e5c0618b510936127c4058b870a22209480a87ab0f4220b45a4845b1da237ec5ab482d9006202c4128b6910522c6c31f8e6316ad18fe0618b51172e2e1c28890150f5a1c9c014816f047e1eac3d0853708c62da4028811d1e822d1c1398d4b008e18fc34f8153055d20a60378f2e904b202c1c98b8690171adc35a85211d32391a401c55710063dac58d480388aa2d245b4911f02362e023fdcd4b168d1fbe35a86b322491ede00781650d6e1ad41c08375170e2dd42a785210a0d1bf62a886b50d66384433e842306ba0e040dc8b868a2f13ac33944a7801e068c0618b510d6e1ad40458b1b035606945c38b571cbe05942a790211686) (ReplayFast.packedGroup 6 0xb2a2b3c4bb0acd1bf62ff8e1e8df7135437e45e58632179216bc00b0df50b3e16782d68a4b0f4c292470f81862c1a36ec0c316a1096612c813b0005197601b913688bf0c4422f463b860242ea30bc2dd0e1d067e061819e8863030c69742d785ae10c207fc2390c2d023604680fe8b4f0c3c32e45018952273a208c15510d10bf618184e684eb146c2d341eb895e3d2a0b1c229049502e60608844810f003400d8087016a04fc41881eb001a006c04380b50ef60cac0b1800d0036021c05a877b05fa18ec0f980b90fd61be482b40b9801a006c04380b5017204fc7e987c283e7102445841eb801a006c04381eb0169021e31d8885010e0c5c4294087910a021c31d822301bf037c7e941638c7610244344087910a021a06fc2f902b5021e06f80870a0205940b181f305f2208413a81d11fc209844064275a0623ed20f9c63b02b5037e06f81f30822217c40a84ab0b2d07ce10f81eb862e1dea06fc63b001a005400f801b110202ac35887fb0c760244428815b10d212f43bd82f910420c4c18b82fd01da415c42d88450ec608a40ea873b0e92092c45681ea810f18ec0b2800d002a007c7ad8795010e1044048885101ee02ac3bd82fd065621a41898147062e30e46288b251646415c42d884504ea037a043c0870dba1dec18b831b108637ac44340878c7621fc043800d002a3d6c441863b02ca087410c815b10be210c3bd82df06260c040a3831b10ae221c61c8c5120ae09e413a81f30ec11e56410863b110a056a043c0150c763c7441086dd010e20dc2088832810f003400a8f5b0d621fec0b2800d02c608946288c47034e3174043860318b20fbc6304735896a138231dc15502ae18ec43046dd8f3a1eda31dc6dd111212d427985050e6a16f47e986c305ee18ea39ac6dd0f2a1cd410c82b70ec61cec38d84b50f760bdc71485a510f63e4c40780ab1fbd1eee3dd8815105a212a3ddc01f001a03dc05587dd18651cd64448795063a059c3e787350f76319a3e7c165001a00540b187cf1ad634f40d2808317d11f3e444831d02ce1eee35882b505660bdc3dd46dd8f2a208c358816702d20adc3b087e10dba20c416c83170f86227236ec2b70ec21f84268831d11120bdc3e786dd055d1f3e18e882b105a1f3a36ec6dd017a0a3441c482398ce029c2058822912b0c4414e4891a0ee3e4a415c81110463944415488f85c20ca2444cb650e11221635887fa9107104420b888290fb05940b184f08d9f1c6c3cc86ce9033206444b84b10b2e1ffa43bcfcd09c121ce83487888e5b0a8439648498be6181a3e1c19b04f62122133c16902c609a43e18266814b0bfc052486b899e4162433c4cf1fb121960d38b0890b30b8c84086bc90ab301468e811719e1214e3bd815a909b12e44af48358d2a3cea418c6b3063638323eec7dd109920b616f80a7065120a60a28ea6904312f4593480d801a007c59c480b871233ea401c8ab10a2187c45747fb861a0bcc70647dd81e2206236ec50109f61b843ee86dc8f9f214c0cd88548e13055c42687090f9e21840aa8b3f112e2064321889c8e13055438447ef8ca237d2384c7cf112e2064426801f001a03dc4308643113a12c43da871b0ec6005400f907f1e762fec3848b1510b11c2607884fb002a337c34a8e350e111f7618c85ec8f9f2c3400f800d01fa11e400a884d10e602143ff807902aa20643ca80f1014e2e623dbc0ab10291e76054887a8f2b003400d80b48f2712d482c85bd1f551e0617389848eff05940b18bd303a220323bec00d003e05a40b191268ef71ac417c8e0c8d931b2415b47478a8e2d3a39ac0a7101919b62d9866d0dc6123c24c8e290592168a336c2c5059e38a424985a28c8b19b432245e58bca1b92399c54d1e711006200840712351cb60c68e5a8e133314678842b19d91bfe23284da811b023437046fd883e043422d46fb8032004c00746d18cda199c0fa46cf88ca414a364ce7109b51aae1818f9b0d27379438443e98d5e0fa41f787470fca1b42347d11b00163a0a326c2e31f4504d617081350e11191626986dc8c870c0c31fc2dd096226122fbc2f70d8d170e26784b50dc2023437145c184ee20122d3c02b071601448054597a0ee3f8a046c5511c52165c046459b8cbe416a194c0f120ee04ca09bc0d5065204da2ccc4790b021a7a2b3c34b01660f7a2a1cdf716290b2e16a86b10596030c133863c84c701041318fdc8a7f19e469586728a5b010c7ce83570a561b2a292c599012e0ef2007c00f1fcd146600790b48a0f003c43544e9801e3dda253c00f1f09127e00790ee891b003c7104057801e015a22fc00f1d15031600780c483f3003c0fc4441801e1df2218c00f21c50f9e0079048878b003c84143c1801e41821b6c00f202d06c600781b08677003c82142d1801e3fca14dc00f1ff90a460078fee8517003c8014245801e3fb2117c00f1d2107de00786c8811b003c04641f5801e141a010c00f004106f61518e5a8313151c2058b310df5061e01f8d4682ef1adc359913a8257130c832405583ee015473940df951a1d8a044cf470ec5019e2588f4a80b714e437d4031894e019c5c3803116ee2da424d849f00b60224349869d0256115c5c0818907060dd458d8b75039e00f414d408980b6019c5c3803116ee2da424d849f02ee152c3f780df051a116404481bc82ef)) (q (ReplayFast.packedGroup 6 0xfbc60842618d3e0984353482b86060c244f1457b8ae215ec0b446d1862e1b4240fcd951a22046c5f447b784163c82149c039104108de11b82928e5b006420f8f828c17004c00380fc8be3045c66f45c38032038c75a43dd959e2b2a119c81b100a08cc2f883dd166e3f4c17b82db125629dc4bc8ad30606207c18f43dd896a134427085bd166e1b0c7e982c9058a3adc37090f30b86178432f860b02d207d423f87b707ba0f841d983bb131a020405a45f192560ffc55945c39e760f0434685b91aa50ca60cb8894831300d40c442338be229dc402881b125620bc57883030996211416f8987014e170c5778ded20ae259c52d87610ece282c18987e10e1a1b5c7d883290466190451680770e5a27522e1cb650b8628b22f8c84514ee20bc2f882e1105520be40d882f108a27dc17b82db14ee24ac4bc82b7103f1d8c38d80a7103e04ca417c84b159917c62f8882e90972acc209892a908b055440248438c2203a4210483f950e2a1451b483d8ab219f241dc4ef1ef518562518615084120e64c4895d131520de5608abf0c92292240dc81b15a120ce0458bd29063160c350481b900a206c4958155056e1d8c38d907112f11efe28986230f7e1d62417c19b131520b635a8e5c905737a4569433386763cea002c33300091e8e19987a28eb30ccc3ac46e986661ba2375c3330dd5206e40d8a76904f428478a48238232372a360c4790d81207e0788a249037055c402481988f222d240bc3af0aae4252402c8051595205611b81f8902312a43ca480f860a37d23adc1ed05ea08c41518fad0eb60b5c20881f90da9203618081d521d520265ea81f8900f08a4656468988da1a2229fcdf90a7d2016204892a90071b5401048018cb6205a3ffc5af010d039e073806d02291fee17187f59f16379486747f386963fa232fc5570cbd1fc6295834e8cbf38d41b7806b026103fe350857501fe05a207dc65f1326125c11c8ebd1cc217842ee824501f605a211cc2392039195e330865702d11a4e3498fb0883b1074872466d8bba19b23f6c49701d51fae26a829102a11f7670081628f9f02c405980208f2b16ac3ca43338666102440046458bc219123ddc41f021a03cc6a4433386662232296c2f9097a14b4410804720ce0d5c29387ba8f871a6c36347a98c4e06c2199c8010666101443a478d86a20d3c0038ca2886b41dc803433389a20ccc39a87cf11310cd60e581c9076d0cce3e787a908c611e423987c31002224c19983030f1a222a199c7a905c20cd41998899113e222c267831b09f61b8417b8641109e029c07881330e321e2c26384348f1b0cd419984c90c8e1e347cd47cf90021f0c83e87a88ccb08c433247c382aa206a3d4c15710c51e6e8508fe88eff0c5427d477d85e23a52384c18d054e0c443d4821483e3228c0f846d183f2054231bc091126d170e07890f88b83382456b430f807e274c07c408d861e0bcc25c808c8a5f10b42148d068a33287c078896e8a0b06dc88b417d8a5e07040be40578386325a006c00d00ad0236006808c89ff003436844fb801a170a279c00d114d127e0068518891b003483d445f801a2f12208c00d093d0f9e006848c878b003422f40c5801a03120fcc00d03f10f0600683e6867700341e242d1801a0f020d8c00d03610a6e006833a85230034168428b801a0a6a122c00d052107fe006828a83ef003412241f5801a1e6a0f9c00d03ed05a600681f480430034010405980b23bda0b3c4cd1c6905962368e7a81ef34c407b8d73034a301a07bc1ab034e2f5a05cc6051f69021e0568a09200d007e6b58d3d034a2fa200dcd9b1ad6069c69e401589fe440c69981a91ab500363ff801b03fe021c3e781f3001a005400f80b90432020c04387cf062e03dc10d816502ce05a4831830309961d843f08fb10dae102432085cd106e024410a8077028a2fa414e82ac84cf133423a90588037007c05c821b043220bc3fa800d002a006c1338811016a029c0418077174d099e00f80b90436104400f80b9043610243fa41ff803e414405c40f7810e225a05cc0b90812101c40340b98b82021c05c81551032204443787f520de21c205cc01f010e13ec279800d002a0cbc196821702b2020c05c858b10fa1dfc3f8883d20de20ea05cc77d0e11007e0068015003602e400f80f70fea20fc4348155102202d405380cb0182306a07bc00d00360cac196815302ae383405a881f01ee201200fc0b9003e021c006801b101221c4195832d02a6383405a80f7104d007e05c801f08121fd40a987ec803f02e400f84d9001a006c09680b502b60cac1968e0d01ef029c597401f825a003400f87f5065e0cac19682671c1a03dc3f980f1168d02e605c84090ffd02e604386370f9e211472b87610e820754180880501220c7400a801b019602e46f588b1063620c409881ff05f61734282908b0f862cd23e7c155103118de40c8155115d141604384f3001a059c00a8505003605540f986b309ae129c06581510f8618dc20480b9100632c23e1c015003e2fea256c4ad06061932043c0870ffd015e17980568d9712e436545c589fa1712161c1d505850e16297817c80b70e1402d476d80be073464546898952187c344876c8f770be484247b78a3e1474361479d8016001c08a479585da41ca367c6cf1fe91dee1708e7a88bf0a8c22f42cb8d6a) (ReplayFast.packedGroup 6 0x167c42b822721a2130c26d87970e9e241c65688da842302f42ee82f10d6608c414f821d06160844374459f86361acc16c82110b3e1ba609881dd00121502369c3fb09b2169c26b8703017a1c1c82781530da61364402840914e61bfc3cc87d5119224bc3c489328da70c6c05e85a709ae1c0c32f865b1cf20aa410e83c110f6177436c8631114e123423d40df81be18ba365c9b7107d1b16325890e8613191c4b041818302037c18446bd882e2652332c1530c5d0c26184862f88122442184c15306110c36323865112150c2620488c884ff233430d88d0835f12840d7427b8c9629a20c0c0df07f606042048407125e433448841818812188c49a85db04f61f943f387e90e8a1d7c18484ab09b21bfc7cf880509aa215c3328911061a0aa410e827f121a060446f427f8faa1c6c17786bd04fe186408e89a48c47102431141f7880e25f20b2cac10c96293a06fc40911d605940fb80df0c5e1024261830108da1dec45f896713d22402317c40911f907de204816501be07dc311c407125d07de0fb851392ce24d2235c0371d55059606f840908d60b7c18084c310960592235c2df060224fc25484c310ae39ea15cd0711305037e1fd82b9097211ac06f8df311c5037e23582b901be144c180831d09b20b7c19287610fc21f8c4ae890088d7105c06f42b981be2044124c4091265037e12482b90626102406f893b11f623bc35882a304620bdc31783fb0d96169416f895f20461b4a06fc3fb063a136406f907f0d8a136447988ff1286199440284651096214a15cc24908120ae449d851311f50ae6235887511e6243426c896712862cfc79d88050c82041c31187970f3e1d3c37c82b88c47212c37f4513963e0fea235c3fb063a136406f424988d6136483f8513081223d436288e3098a199412488048a2711ac83f84a909b2395c3b087690fc21d7c37f827b100a19943d1446b88d6088e18e822288d711ac59f84d9100a0b0625482c088d727ac23582e306461d843f0851304f6279a289c409121d11ae26c8757145a0bfc17184a90cfe2c547d788590ec2169428987e1146e13146d08a0f213211ac2e6853d0b2a182430386230b021ef442086e8946f102447a4a2d962a1d843f0827b081224d23d1c40912011d5e59f880509820bfc124c2e309522d020efc22905ca1d8c0ef87490491077e35687610ec61d5c3ea81de8bb317542ec87a2944b06a46494a1f97c20e245ed4a1d94162fb2509c2c71ec1282e1c38393072a2fba504c1cb056927de85c90a48cf32f9466e81171a1d18ce2e08da281c3038474943dd87ba11a456b41f78c660bdc05e81f70bc219e24f1c59d045d269e7f582c50c571d0c1f081f50dc106360c68168883b18ac20e404585f212f47dc80448c8b05b44d341f78c8a07da4eac30315e513ee17b84fa831b0c440c682a70536284a19dc33b20b5274e23c83f2938f18ac1224337a04a0cda400c5e1100126ee0569149200d1b9619d86e493730ad44d082b290bb0edc2a683b0901f360c1e48c668cf33cec40786788ea71d4c0c047b590ba1ed2334c035101518ce33680bd1e761784334833b048a18ca21cc465098a0c1c3288439090e39a221ccf8d020e10e2482c0a712092176078885c901f02f42ee90511e760c6c359861305b20774848880e906310440a1420185ee18bc82782a3046216e42d98201053620c237fc4c10dfd0ae615c90ce901f3cfc0984551820e203a29fc5510a7d1b260eb89a08583130423286c8848f0b0412344398ca210e24dbca850c8e28ea416c6011f690a5e41681b0833b1a9c14b82950b0615b40ce49b38ec2415a4d7c30305fe293a3dbc8a302260a943db49a5914e2fa23aac4d9137d0afe16f8f2d057e1d524d0c3111d2907ee05588c083030c140c081fa8eab401c056875487f70fec204891e931717c45f445a18b420ef2042c2930109227e197801e88af227c22b4989865e319a431c0ab015a22f23f7c0ab015a234a2d0c5a105b109d60d282748803102420047c785ce1f1a3bec40910c50c2e185877c80b706ac02d4659860e1fba11cc6590471261e1cf8ed892f3017c78b43e989960fa2405c50f10151fbe08387ee81b70dcc06d46c586020c0c47a41f78cda0bdc4bc81f709221b142dc824509fe43923bdc4ab0ef5261616e8e7a92f30bdc0fb86c68c670bdc31986c492bf0b7c37a495d93d2056a491d1310c6205a20bfc2931d9d01160bf804500822082149c0370525220e16f88831439229e88c88a69237172c4988e8d1b4522e61978d94916f00f41ab48b588ee06e435148b19d4a11822f8c5f11a2122be04088ad86960eca223ce110aa2111a455c48f1dc5229e78e8c9704d9164e27785929143182c792489f9d46116244ec57f06ad226e00c800b14be1faa44cc8970d5116c6248848f0b61225e1d783b5112b00f485248939b362fa40d48d6a911b2fa487a8d949117017c67e48899cda2c02443c71520f1221632b86a691070ba4173896a8f8f08a43e34881a1123c4243fc3af007a0ed2269c4d31fb121f62488fc490f718c42ba86a890eb0bfc18088e490e3155c2a583b490df101c47d4869919203c447c4863880e0fec49148618b3a299242fca7d1d66286a332c2a30cc9216e2488ca490af11b449848538bb63e7a428ce8d1261213e118829c909712a4499482f97fa))))) (q (q (q (ReplayFast.packedGroup 6 0x125c2c0869b0d2a0ea487288ab0c0215740ff401f8c46003c151823f01be00cc10d8b1f20a2136400f8031018a0bd43b481ed108a11ec07a8465180a05ec6e585750ada1a641b3827f0f7905ee0d481ab1ae235541268208803f188c00782a3047e037c019821b163e414418b84d90b02007c40d80f502b60bd425d81ed01ce0054105820d1e6e080c36a8607076637e40ff83d9033220c2073c31708623f24770401f84361e8a007c23f01be00cc311821b163e414418b84d91f1e1da40f6884503b2039c36a801f01163d742c0800f0c6205ec00d80b70f2d007e11f80df0c4600cc10d8f8f03da039c36a81d90ed20bd4828831709b20644018847b10f605ec11a801f040637e4274874503323f1a11ac4d908f642cc6ca4191847e037c311803304363e3c0f680e70daa07643b482f520a20c5c2c0800f0c6218a40d88607032207fc4498b69040606642744191847e037c311803320a2086c7c7876903b2211426c80b70321003e17a86a1001e1d7c0bd90e121ae08d40d891350cf9064658f879681eb130426c8501016e136c3cf86f9056e267c21c89ac81e712447d040c5847e037c3aa80338c4600cc79d823f01be0c5c73580bd018a1bc43188b3f09ae13640c882ab042e05cc60786a902b603d4079847b0da2436c5fd419180662ba43118f3b047e037c18b8e6b017a0314378863109ae13640ad82a9114e083437f4033847e037c311803303b21364471862309b208fc06f8317006606440ecc231062e0bd43ad8e5307890646151823102b60bc472983c50a0609a40618878831f1a5c13640338c4600cc154908c827b37646e284331a4101b601d8d6e806701b43118b1f047e037c26c813d05ea1da40f68033031e161c2b9857d08f60d54351867d046a20ec6ac826a831f01b411f80df027a07b401982d703f21b54007818f0c46085c3b4884505ea0c5c3508f49042a0b4c13580ed080e127a019c62300da00cc2c384008067188c318823f01be01b409e8769108a11940f683170066031c064820508220b2c25340338c521da401986a7197a19f487885571b9a0fdc6df40338daa18a431881ed0ed20bd458f84d90d1a11ec0ec81910065076617a8317059e05a435b8e53094e094c86d403389b211ec1df831709ea3efc01988ff07521eea019c53306e2068c18b81d10186183c13282d9040e15741cd88fd006506061d1855c827b08fc06f888500db2ba403640e785ea031c0648411061501b63118b1f047e037c26c815b01ce01b40a2820b040a201409e81b903021f9c40d41818f121a8a09ec623047e037c18b86310d161a5c09e845d1036119442c413d85e213cc1b582d904a6227a036c0e709b2056c1788623163e08fc06f831700da05443ed848f103611944208799027a06040ec82d3042a153c3ba80071dd2326413641d9a05e43820c0c5490dfa3e247a485eb0d460e9c6f1413d8c320602036c0e709b2056c1788623047e037c18b813d03b2140c16982150a9e01b43ba41d981ce188c7c48e1503b222d43ce41d99cfa2c8209ec0e7047e037c26c815b05e2188c58f8697027a076440d84651171076618b811103b208542a7877483b31a5c34586290c620b4c0ec82cf0a8213e47df854d1e3216c41f1413d8c4618a4318823f01be0c5c1788b1f041a152437e87a51f121104129813d1dea0eac1f0413d913e2012073c23f01be039c064820b100a006c02b87e281cf08fc06f831709b2056c178862301ce05443ed848f093212fc14186a11e921d7c870813d046a20f2141c623163e206c539823f01be0c5c30c86310c520a0c09e85590cfa1af22acc619103629cc2ac86bd8d4e118c26d81810f3104f611f80df042a0b4c09e88048507206c70c83e301421af2073c4d902b60bc4311875705061a9c3c4879d01ce15023c4c47708011d5e37f8061192e006c40246ff912620122b8d02d04d9140e28185408a9f15c47c4854f0429127e529810708ca294c21c8757151d09fe06380c9001e127c155817a83031f5437f843903022434497878904fd1bfe3ea8a7321622b9a35eca730dfe1e644298811030210e435e47bb91560542311c23f01be188c10d82190f7620fc26c823f01be188c10d815b0f76108c23e8acf17020bd44d08205040e32f41fa8dcc907f0acc46f47978982140426d87970fc2102441f48ff8386072488e403398122efc6068bf30bfa00ca47eccb31b36013c6c148e3842e056a43cc23105e2082443c47e78ef6102421c87e691bf108c26c847d159e365245cc8b902b5221610b8f8e90b334746df84331ba1214e3ea871b21a242a413f481190221e62420d05303ed20fe46a8f8d11c1204638d8fe48f771eec311823f0436037a402c40713951fa61da887f04f91f9e20389088fcb102442b47e38416224a3deccbd07e236fa3ddc23f01be136411983fb0f471da40ad477b880e102449e4769862e1eec0f681f90daa1faa3afc4ef09d619f23abd0df1bc11d162b686030c0a1c1e6a08168827b224c00d90dd02791c0e0ff8de2806700cc81c44579c62115a374d0cd07f51b4e17b8fd281bf037c20488ea81bf037c2cfc40911f1141e23b88848987007c7bf88928617141c4fe42118aee439a0c0c41714a5037e0c0821101bd0a7e20388cc8423188c05e81530422102479d82f10da619040a9832f043a) (q (ReplayFast.packedGroup 6 0x2fda00fc397072a007a365cd9b072e2fa2362cd97034e359a1f6c3a307d909be1378231056514be2978d8c8c8b0c5437243e58c8a0e241f246bd8a4e411a35bcd1906e6345235acbb907122ef2351cd810792317a34ccf0d00de3fa2322c64507160dcc5fb464597de0dfc6d445f79bb617f46ea432186060c822c3c41f01f9154625a85f687ef0aac35343c587ee0f1454344b98fa60b62193c37f0716363c7868d8283cb079410d82e5832a07ea10bc1530aa1079632282170b0e024419382e502da054c25c80a701e204cc38f871d0e7a1d2c0f24217842e08740ab81950c891a5643180a712991a261fd84a28cfb13ac71e466f9ada340c2198d788c931fbc05389768bb30b7432485d88ccb02440fd465b8ab63dd2006c00d15d5170600685c08ca70034459464b801a42b2322c00d11d918de0068a108c6700344c84631801a248220cc00d083111c600684708c5f003450c4625801a292a311c00d14c118860068a628c3f003454e461d801a2ad230dc00d14a1183e0068a028bb3003456b45d7801a2b622dbc00d14e116c60068a268b57003451745a7801a28c22cfc00d1465161e006899a8afb00344ec457b801a25ca2acc00d12f51546006898e8a9f00344654541801a276a289c00d139113e6006894889cb00344e044db801a26d226cc00d13ad13160068936897300344a844ab801a2ab2254c00d15f1129e0068a9488db003448c4465801a2882220d09506c20eba20bc06f00c20eca1a1cd37068634d2204c0c707cd101e20388c507f2231a203c3ff080a25b2033c30300cd0fee35a86b702d10c360dc8f3a8617029c055894485e70c6479342dd801a2b6a160ca1d14160e5c1c58dae84ef003453c4253801a172c3194249939e187c4ce41fb801a24b20fbc2dd06150656006827682f303445e540df897a3f847da8feb0a4a037a095c00d0c6d0246006809081bf183412240b7861a129a046c00d0c89003e272800d801e037c006821b03f5003600688f9082e28a2006c409011a0034095824901be02dc321821b122102de7fa87230fbe409c2d5892e811b1024220400d83f607dc06f82f3042e02340bc800d032a000c1fd84b90d8e18647fa80f10e3a1d2c3e384f91345003606f82f3042e118c26c82a50f6e02dc56383fb001a13dc27a8663032e1a9c44f857b1e7905e606f81fb03ee085c0ca83fb0b6e05e4203894683ef1f94046c195011a29cc09584c509b61e6438d8ff5032a0234539812b0582037c4b288c90436094a046c08d098a07dc2558b3d09b511060ca88c883ef07ec1fd90cd032a07da046c3fb011a07ec866877a83f73e3c0cac195001e167a0cac44103f6199425484090256131416e8a0f13561d843f08fb10a7a19043b187d506060c7400780df032a212c3fe84651266118c236909d1f5e43f42c085ad0c32187435285d904321f1432982ac83f71994220812b0606131418e840903f5140e18b83e7032e037440a829c89530fec59b844088cb215c0ca4441888219944d587610fc210240cd892e888302343bd4407865e1882161c07702da2f4206fc40901bd0b0616e881c81bf23ac20480de84ff01e488340df8256037c13f88c90cde3fd213fc153011a09fa0fdc3fb08ca2cdc0cac91110962612095c409126a0236046812b20a2037a095c00f011a04ac20488fa8257105c437808d825606544f482c3011a07ec8288b3f20fe3cec11986410582101a0fdc40903f60b0c2548795125d07ee20489e903f5101e204887511e6243485e87510aa10b0e046862e832b023426c819502b50a7e07280fc832b27a40ca84091261065612485d70d1104ae7c7808d8812003c046812b10dd023620484d702560654046877c832b04ac0ca85a702a641fc40d8407088106560a981fb032a0a7c7fa87230fbe186a0fdc407127506564668731127104ae0a986e90256414483f80bd0b9a3cec32085a71036087406f86cf032a102445e4195881223040fd88ba82571ba482880df1e76190409581950812233a0cac68908122342095d05101be04a417386cf103619c47fa86f702560654114840911e224fc18286ad058504ae09580de8a0307fc1f144f985e608fc563816d1e0913061328838897f07548a444a78d8a2502147cb05051d11064668441121107ee3a98806833306640fd444189561194220449f893e286a1e2c3c51522192c51e449f81e22592220c1070f6910e632f8f3a8823196c36f426584ca26643258962880320ac4f88305147905ee014817a87ef1b3436543dd85d626ea1e2c423136d0d6e56783dc82132a84084432781be2782123c0a7026d07ee0fd895883cb091c0f2430b8fba433a184c975064d0bc60e8821e85af1fbc49442cb91a622fc4618b19119d0aa62ab8f388507176c2e788ee842313ac108427f8a262442135c3010606254a134c2cf0b450996328830884a7105c4be423597d2189469e42038c0608520eccfbb0c0d06660548904832b1024485419186b620820c2c311032a213a0bdc051034a37bc0c240f5805205ba073cbfd08663052062c20b032a200a019c3d30c0d003e00783fa803f0dfc6de400f806608fc06f8219047e037c019862304362c7c82884d9001e0a8c00f808b0bd216044df876903da211488d827d1eba020c07380f508ca1b440008065018a372c0d38d70818b) (ReplayFast.packedGroup 6 0x11423c80750246160c30385a50dfa0874119821916ca055400181a10d1e048428c80db020e34141c48d0881b7036c078895a8243335466c8cc307120482091c1910d7217d4043804516ca048c23c808b02aa06540ce81a1800607dc434851900f2287a0cec1230c0a1ae42fa8087008a01d43248d52832301d42de8190832b1ae42fa8087008a11e403a834f1f4a450c6a941238d7217d40438b0d008903ee0cb821e810f06742d985bd206206540ab8087054e087c043819d04020a9c7e081950b7a055405d80030626134425a85b90b660a6c03a84e108f21f0c7778fa5009603ec144820b02a103ee16483131426102410a4087832a06742de815501760804001831302ae16e42d9829b0b4a03ec2fa86a70d42118c23c84750c32189c7d282450a6606840d1821903262a0c14c82270202021c4348c2319b22d3c66a4087810e25bc83a87150eca25941359056810f08a404380f102461c5c12540879446103c04389de845329ac2078a6e83433e9435086a700063f0404581a110d22efc48b807b11b507de05d8c23176e336466a83910ead068604580bb000606840c58c23176e01e43ab41a1817601dc3a58b2b173e37ec58e8756832b06742de82010342054c0ca41a183f6067410085a50b7a09dc16f80fb0c3a068418182dc834302ac2d890bd0ec61cec7db83370c1e086428941918322181a0cec0750c0e06847da80750aea15b42c18169033a087c0ad82cf096a354c2d18697093213820cec5750ada06840b480751f9e435410d832b054a124c34b868b033a0b4c2d141a18c4e08e424886c2832315b42ba8075109a3f4c31382c90e0d01d603a86011f6a064435c85f5008a08047da8195801a000c05d854f18650646866815a801b00342d8417f93ee425203ac4b507e601d42ff86971aa501d603a86011aa5048651f81070465036e4ee8955142e021c50a407588f21bf45b284b50c5a189c0bf868d0d363de4416860100063f5471482c7058a01d406d8233024206dc3ec82950eaa1a3c0c8882707c1064620386310866041c3a280f119d60e24670412187ca3a3c76a834f03a2010c4f183e281b705fc300819080eb12d4300846300ea3a3c76b8ed5069e010c1f1859d045e2f4c0e889b080eb12d43008e2905b63f544168f7900ea378c1f0822f04c6087c8508f1503a101d628c896f1faa000c0c881a304661d5c05d8133185a30c46138c2b184a1c7421983c701b61c540908075122906467ea821e83033ed486a8d5302b505fe31687a881130c0c0444163832a11b2095c083011601941d7410983f615640428731008a17d40ca40cd8176319a05cc6090b2a193c3df408d80d6333202ac08d0c5d01160fd85d70256011402a8277010a1adc4f480b90c36033406fc3ff0c39033632990bd0ece1c343b0874f05f21f5c30c81f701da208405080d5022e176470340b98c363f8430c8fb50b4a2cdc1458653217a1d8c3a4873b0ec21d3c0b180ed1042187416e80a1066e103c32c8fdf0a26187c1198ffb0c1d021604885b080ab04ac0ad40458bae04ac0ad86b7097a0be405c8fe1012220b402a828b166e064429680df0a5a024402280cd0c821a9c042904102120ecc79b8bd303a2144a084c2931eba0602042c61f00f2021450f40df855a1f0c19a81c90582187a066c52d019a1a342ab86ff112e187a066c6a7019e03446328be705263d740c08ac280ab1adc4168091008a27a405c82af019a003c33b8d3b1b3214440688be705263d746b481a71b3e01541f7837102fe3632066c6b70122033441084d501be1ada066c0911fc202e40668463021213544f481a10526161c11482bb11523a9422d42298b0e261c75284588343177c1db88a90df63962066cfe101221f2426a82af13d2011405c84bd017e08a4320860b1c663fac0668483060e0c8c02381a10fb6112c1d941a1862e068417843238d62161c75280fd08c21cb41cd85bd07c10c1e14983a30b0e22c2066c0cd0df60a4c07e409d813a0b62114c86d019e31920c8cb370c160642095c6b70d9e18840a986330256169c262822920a202f42e68306851f0a3c16c43078c4218dc18280c105ce03c405381330e321d0475742298256169c26281e509520c1c191822902a618cc17380f10252029c0ea87208d9f199436746d594b21f1a367c6cf0d6e07ec866815307fe15ea367c5b10d6e4334096854f017603c456a423787ce08dc01046b7832a24ba324c6970c0d007e367801f0daa2fd213dc64704f518c635b838906fa344a28bc4ef0a2d092612489cc8a9f192431880ad0a9d192605580a70af50b5e32482d68eaf1d5c80f80a712d91df61e48e6f0ad210623bdc77b023a04645cd477b983a046c5cc475b945203c44be45f98bf23384675838d19d11d5e055901e8bf317e4677837519c917e61c087568bef17dc2fc85fb1ba51d5e1bb8ce28eab1d541be83731b691d566d583891b851d4e2e5800310d2214466e47519b0a341c08d8bdc8e97068c41946ad90d202ac80643238d5e1ab4254408985be0224191474591ee103c50b472394de02a44b246ff8dfe35f41c98d7e8dff0e1c1c48d908dfb133423a87348df33484604811719e91ba623c83b48dcb1b945d88ca7034a3272372c6e5175a069c5d546e58356289236fc59d07c51b56367837d17fd1b3e00f839306f6))) (q (q (ReplayFast.packedGroup 6 0xedc052411188d22aca084c40d014902e67da80b8816f11a453e4091816e24aa03dcf4f04fa0542007c0910222003c26884d70265003e088810907b201ec0528317001e05240aa90a103d63fa423581508293044482880910265003e088809102120f642dd85bd00f60294007847d062e055485081eb1c6a054423586050329003e18b84f70ade003c7aa8155214207ac0a882191e0e3c5c1058205030e3aac159826d00162f4c17d823d04922d8c16c400fa0a20524007411182120f4c1ed807b014a1354088856f06be086410941118b7607f40ff4091821216f42fa815702a60242084c21b0222042418b81d709a208040f58151011a1ccc303420182aa075e088810903ae04ce0fd8133001d042610c8200812301140fd80910212085c31185ab0962170436a420180f6029408883611e2e08041118227043617d402286b90566056c3b48252844f0d7c26a84b308e61bec3b883b70da20d241e884510d11088e100807b014a04441b084d507420e7437d887d0f9e116c08085f50446055c0fd80450122042410b84d90ed616aa111c4d520b2056a100c11109a6135482290590bea07ec02280910d720ac412941d789ae197c2f241118222086403d80a503ae219c36c9093089d075e10c821b056604440eb8155001d075e33b82b304660c5c4c681eb02b613440a88187041e075c100820397ba341c08b8cd6840310cc1f78d0c83af36341f78d9e82230864109807b014a08042fa8111069602cc01f83b108e607ec02280910d720ac42e585c1001a3372088c0a50ade17d418b8223028a0444148877503ae080a111c0a504021354368841f08b211cc0fd804501221ae415887c90b96170433c421380f6029410084d50bea007c0ca88ad08e60f441eb81fb008a1ae404882b10b9617045b1844315ea1b42100c4d5062e00dc7b2897902a107f61fd8ac483d73cfc3ce80b482670244157407b82660dc403d80c91c92086410d82b301161b2a099c21904360acc1b8808b02660c9c5f441338266097203dc21b00f608cc1b883170432022c15981eb06e2119c03c8baf17be1204268815502a23cfc3ce80b503f907ae03d8371062e07ec43384d10cee02dc0a88be71efa0dfc6c6407b8436086415981eb03f6219c03d88d511ae23746f688e080f70c5c1b8821901161f6c088807b175e0fc41fa8bdd200a2f8a0f5c21904360acc0f541fd81a2033c5cf41eb86e2086413f401f876a007c052406f80de3332007c00f03f9078635183c718ad026e251809b02a106561d983e50149058e2a185a882c310f4244843a826b0bd44184133872e0dfc6c340b99c56000a052c0b9014a29aa05cc1570cca058c100896f08ca0b9c05c86ef0e3e1cf40f2821d08da0fac26d40b9840225bc23280f10956433410e846d094e136c04580a900ee2e9c5df8a0d1471029605281330bea088a052c61f02aa02945518195060225bc2588f4b014e245a052c1610172187c09a80a508fe21aa0cac13313e9058609a8671026627944b782e1063e1d8c38d8a9f026a25bc17080b9014a3f4c36985bd109a19b416285191fd643ec31540b98c3e065409980b911d20c0479689148173029405c81e1147e07ac10981611535084e0f581e1147e0b847c9871b0ec61bd40528133017205844fd41eb9122078451f80b90c3e2a6c26783150dc617340f589c3153107ae09989f301820c043dc41e185c20bfc1098a92814b080409a8a9f12de187c2cd8a3f00ea245c0528aa282c319c423f4133826a187c0ca81330c3e219c0b0892f20fa2aba0b0c13302c241bc551416190e62472099c61f0632055427d82b70ec61c6c48b896f05be029c28c8132826b2a9405cc3030172132c82e40b98c3e089c0aa81eb09961fe416f83030d5e25bc09484b113661f8436b80b90c8614f42ea83250c9a3d343b18067026a16b430481e101de1d640b086e6844f187c0f5830320ae1d8c38d9071032907ae551861f02aa0c0c4b782270eae07ac5494227844e08a42de8a9e8453187c2688229045e01d423f9058845f089c54f4229844e187c37e8229153e0c7436985190006337c10c82b48453187c37e86cd063a08a4369884d1fd638cc2f985190006181c5048cde8453089c4b389f8844f0804581896e8403055430f40b986060b8c31f84e70ba21fec19080b9141d07de1008dd703ee377a100c2010d021a1c6e842019bb21a0c6e541f78d0a373a0d0ccf719f21a0467a419582aa25ba090c49121d9021e266887680eb1ae42fa8087008a055c03a86b90bea021c02284b513a501d635c85f5010e01145b28121032a213403a80dba01a21a4207851880eb1ae42fa8087008a2d940908003032a354c2dc884d01b60ab42c1807508f20d3c0d081c90d6a0e2c1cb8ce4834302ec3ab8c3280eb1ae42fa8087008a06546a985b30b7221345b280db055a160c34f865700ea0d3c7fc88b7033b21c485c4075833a1ae42fa8087008a06546a985b90b662d9406d82ad0b061a7c32b8121000601d425a86c71d6e21340d183350bea02ec7ca85f90eae30946178c2b1842309c552850f0bb63d8a0cec6b90bea021c0228b6501b606d415641958d7217d4043804501b612d434d83f2832302ac053897082471dec61441218d7217d404381550089036e35c85f5010e011425a83f30322065435c85f5010e) (ReplayFast.packedGroup 6 0x8cc0fd80b31d8a20d406480dda17208440e48406819301e41678c03018b222c4f7879d026102ce00686650bea011435c809d01623cec1e086f109da414421c831b082208cc6d181f50d1a04cc40b888b059e0e541f88d8481630abc23e835b0b823ea204ec5f5008a1ae4332800d167e0abc2e085cb16c202740068276813b17d402286b90b82186c2d882ff03be2c52042c4691261015604e821280970554332845302a6089410f8155009602c405981391c72116425d80e30b0203ac042805512f2083c10580c9032a38d42ab8503055a2f4c2894055810a054c0aa845303f6089425d8459009604e405980b1043e038c2c080eb108a09dc82883171c7201541f38151092e22ac5a682d10c02031406e408582aa054c22981fb044a2cdc25d8459009604e405980b1043e038c2c080eb108a09dc16f9051062e04fc71c834907b20f4407e80550c0e081c14b405585be0ab4042816d13aa015207ec34920a2160418b814d040a083c10581f9151208ec6a0816905ba132c19086410aba140c1cd82ad0d4903ae18b84d508ee1fac14886d112f22aac1e8813281c7054c2298155044a2cdc129404b8096054c0aa81fb01c60ad457640e388a612ec0718143058a012c0a9821f0592055422c8821058e049c1128601042a16d42dd8605025e03ac4518f37027622b407e80c507ce1fb209dc15302aa114c0718821044a116402584bb02860b1416381270c0a16ec2da80eb114609dc10f82c90c0208540cb90af05b638e4039800114da05b42b390b906061264231831f02a2221c3b240eb83f60ab40d688890a0e17a488d87d90bce0542025c15308a612ec0aa845901c620840a182c7058a049c16d8e39028a03ac1a5804b0ace01cc7ab83b9044a42bc302820b0b76094c14d82ad1112141c231884504ee194c18f87650e2a0494083861a81d7051422984bb01c6050c163815302760f7c24e80eb03f2087a09dc45302aa09f40a2815309761164071882102860b1c1628127069207ec112821f0b6a082c129829b055a3672093cf5f0e8603cc1f0834b043e202407ec1fb02a20f9c7b2846481c70554172845302aa1164093834b1d4a03f409d84bb02a62cdc071874307c612840a7c21f062e1cac102815081c70d2c07e80e501c6122c752834903f616d412982c3093605340a785c304120a6c232c2ad03590a6e14d829c858707ec1408b1b01a62cba093c0ed08a60f84574848b215e054c0aa84531c7207ec302813308c609dc093859f05861502093c2df06060c7c3b28715024e144a129c2b504a5117e35984d7094511660aa832303f5114e0aa861d02aa0ffc0fd416d8a8205b42cf44519206243c88588e4889f143c39487271c961eb4740841306f10e662598f5e864b0c041928ab685830e6416080a51b590a2e1458dbe84f3151413c4443956e0c9449743198afe15e418c8323125d10f61788c0c82cb191c0b243198afe0c62137c26f0569105620a8be9054a098c6c78f0d1b3510ee7c3884e883f2ef414a8bba8833106417882e717c110665ed82631afd10565f482f11b05063e34e818e881f4134503440d8da63f4c42685bd0cda269a204c40904fe0a945f9440997fa0bc46d644078762227400f409d813a128a202c49f0006217c66e4403854209b2200cbe7054a36320f0c6a3079a07821fccbe3054a362a1f9c2a10b950df61be86e087d70e6c1a840f1930203c451543e584c6372a1edc3db1b660bc460243db842e0b4c5f9428f85f60a3a1ebc3a307422f4a1dbc3ef07e232ba1dac3ff0b6d0ece1ff8624861b0c343744183862e13440c1439997e60a0c5fe439798120c9c5f94395872a09741498cb8872b32dc14a8cba8727271c11c433b86761774409439180ca3c5a1c7c7ab06f10e360908afe871701f479a837884f3016413c87ca8713001c1aa42e9885614ba10ec2e121f104ae095813283cb262c8338132801b00340bcc15703f500360ab800c812b432404a83e2810b00040bc8c94801b054c10e8513001a05b4042400d87160214174823f03ca0e2410e8e39071e0e342f48655001a3c121c7c0d300ee13e425f9070871b0cbc5e5438b8712433410e857d03ca054c31980a707150e261c48153017602ac4c4438982a608741c4815709c90e261c481570a9e15ec1c5c2eb0e6e02121c4c15703c90e1e49285af127d0e0e23c9058870311cc54b437f85d63f2a1bec53f0dc50dc62168c3a80fb0dc403e437b86e215821bcc3710ac90dde1b88418868b0dc41a2437586e211c21aec37106b90dce1b884e2814b0e3c052433787220292193c38d01490c9620780a486471014052431988060292183c3f901490c0620a80a485e30e2c05242e787120292169c39501490b3e23380a485830e0c05242b187020292152c37f01490a561be80a485270dec052428b86f20292144c37701490a0e1ba80a484ff0dcc052426b87320292131c397014909761c980a4846f0c4c11b418986fa0622125c3890ef909164f58400847b114c42142398aa21992117c4fb0cc908a65b28664844f001c3f942238346130a0c4c1a70311086e1fd845e83e708cc0f9881a842f0e1c05241d783ae24ba109c5a1094508062e7893480f301e405241678ab601c40b34141828202ea0fec4331781075e14185d311e9061e3628d3882933fac72341338582)) (q (ReplayFast.packedGroup 6 0x46468440c5824603145d042f58dca2f3421680d1019e2e6a145c2e105c6265a13bc6a70cc605fa101c723015a247a0fec26720ce0dea0e3c30b11b1063e0b78e4f06f1047608e80cf01a62eca08ecba51862047463b418d87260f0202cc5370ac63a2402c40e384a6054206dc0db0d3a09dc14580e303fa06341b380ea831b0bc41738c0881d72fcc1318db681c7036c34e82771dde112a06ec8d30ca2230206dc28b04ee063486280db0406022c2c180dd1142038c0a9830081bb06341018277011615cc18c81c70d2e03ac10880db031e435c84b80dd05ea37e40b483b902720f7a101c28b04ee063486280db0811063606d827708320a2c1f6818c81d709dc075828b01b643141f6841883fb0a2c1f641d785ce3482075c27701b610240c682770116160c075418d84ee036c1c440e399aa09fc66b40db84ee11dc0718f531cce40d4376841f02a6036a071c0e304ee11dc07fcd9b052a363a071c58d1de6262c07f87f702ae0514112828b04ee406c3ce80430a421634348822f040e11dc2b980e30bde0fe40d681d681c71c240c680e31fed03fe2b6828b04ee406c02186910d2e08bc0fe879d0c0a0f8c07983b901fd07f60ab828b04663bcc13b858d0d2211dc238840103fa080a23dc5491c8911e62108f1088ef0a2c13b836688a7114c68d43018eb60c04434436587720eec0b48365004111d6148827d047511c61528202883f107c23882a519d511c6131841e87130e2413f82e71b89119e1468676882b0acc20a444b88e2112c1528c0888970a54238443d811610521c4cdad052a36da13dc27b04fe0b9c6c3427b9afe0a546bd41df84f6077a1b4c6b31026128c7fb886121ee0cca016c02d06d22fe414a8c0686d3098c1528dc081c70cf411e80e2805b10f401640f78792119a016c44b005a0e241b48e411b7211d423b8e1b01ed11de7208d7308ee41ac75f8d1f1bba0164397872706ce0a4421f81171e22386c6798c7b1aae3bec012850909d605bc723823f0c1511de1698dc888eb05246dc444b8f1a36e21c4cb8316da14842794369805a2fc460381498a420e24724402d84c62fc4016825d180100b63c683671c362f3c288844b178611246ee843f05160a442118b130abe3c445d18e41005a2f5c07b80590e5e1c9c0b7823f04f2302c6f8814884f31a0413c436786d20d9c275838887d700f41f5447382ae08ca179c2f30bd511c66e2826317f911ae16f8a0e88770ad442782b2866f0ad421d82b285270a4c60282a51b7d0a4e169829317f909e6304827881c70bcc70b40a581c602946e583371b650bce84582f31e11114e13f8d1686a301cc13186f88173084c05c4289851211aa191ce67069e3d4c1a884eb207e007a183c323060e247a1ccc453073111b6129823a856308441ef849904750a261448d91050635fa144c35905120ac2235c46b1b0d09a60b481b104d111ae6bd83271b09007600e891e88cf033c48f4465816a02ec04b83b288b3337c08c8d1088a7097414982171b510ac66be82b11af5110e1cb893283a305cc18c81d088230ddc2b4811e880f084470543fd87fa247c2058ab687fb0ffc1fe892e87a3074410c8e3087330e646d382951b5d0e6613f82e71b7901161cc8044878338b40224183830601121c6c38d00890cee19d804487070e0c022438187020112186c30d00890ed657f804482cf059c022426784ce01121d9ceed008907ce0f98044824304840224087810e01121cbc73500890bce1798044872b2004022437b8d8201121b6c81900890d6e3bf8044864b21ac02242e58b32011216ec79300890b464e180448593436402242c78b7e0112161d05900890b0682d8044853f3f54022429b9d42011214bce2f00890a462668044851711d4022427d88e6011213bc479008909ae267804484a71344022415782ae011211dc4e1008908be26f8044842b12dc0224213896a0112108c4b3008908261708fbc840f137402241fb808a1554259836d0dbe05a20fcc0450966152477f8de30bd9077e57d865114cd02b605688c282db336c0adc1e12019056614f84a28237215408d912b1791046e08e811b198905560328ccc82a7055402240eb864a03ac48f414d9d1244520a1c70f10ca2c4209fcd110856363a09dc159008904be2c883190b11049e73b837a821303044f640fd84ee1344080810702a20c4c51a40eb8212110a052c26b014a36da071c3971809037e2fd853506ee39dc1bc40dd9dd23c92063c31b045d031608b8c3c8167249c05688d081633a6c2e3409d818e430203cc4c906410116172800d0cca16c413b804503f6175c0ad8b3701bd011602282dd0c861564025910b0432183a035c2c11b660a2c602406980d60652022c0450ce2135c02289930cca00340fd815b13d2172c2e0804b08fa0d6c6c98069039e161403c8c0280d3135c0228993001a19940ad89e90b96170423e835b1b26012c21c81c9003d011600686650bea011435c809d0162056c0258f3b07821bc427684ef20a201a421c831b082208cc0fd80b30c320314354846308f6032403980dd0b76070c29840dd85da0ed4325831f0eca1c5481483b2819306540e8848d1dc903160258f3b07821bc421c831b0822414441a80dd00f20b3c0628c048167003433285f5008a1ae404e80b102b6012c79d83c10de210e418d841120a2) (ReplayFast.packedGroup 6 0xcec6a88509019201cc1d4805700023a1c09281e10e221e2c0b0809502de08fc0b6900d03c6308a04ac7250e521e847258ead023e358a022c26b1e7601d418d822f001a414410f8ea30202181c13e843902a6020c02a81f308c617743598049008a10341f088af012a08dc1d48099851e0df416d80ad013102ce06780d1174d02b679d864120a206b44888875015a0c7a04cc0551965020e03a827d001a181c13590510d66087c0a990a101763cec21c8c4d115e04c405a823d080d015603a827d001a181c2f085dd20a209ac359805502a63cec21c821f0176072424681950c223c4202ac075001a4144024805505660b04146831504fa09ac0a8822f14be3f0c1b4405582a6072403a827d03e6118c00686070bc217742e6905100f6015410883e307c20e6c1a48f3b0636123419986410c2606bc16d8083020202644a788c9018220344b240998132031405989070182279a062c109122102ce86780ad8ec21e2c1f8816081070c6c1358151017e020c04cc099015a0bfc86787610ec61d0438d8eaf2022103a056c91114fe27b418287b8813328d440689e681072594406894e80f701d413e86070bc217740c08f3b087207d40ca405580ea09f400686070bc2177413590510d6601ec18a82c105420a1417d8c8d1f8608bc02a407b839209f41358049045e3cec21c90a3032a086c6ae835680eb00341359051009208ec10a8f3b063601d4338889b00f60acc19a81c91d26007c1b7811a80f70034828821f001a09ac11d831b0c0e414403a889b0ce2048422b8f3b0cce177427f8215064a0b442e68049017601ec7cc889706de054405f8c670176078448f8723101a1a5203dc26b0476085405d86410636129416886b301060a3c2028753212204c40d6810106de01cc03d809912c2066463140998c2e255a03dc2eb00f5020e0b9857103a101d6006826b04763cec10a84a5064a0b4430385e1009205fc0f990b9212a10e414d8ee5003e428c0398f5d210e3d6c0418237003203e4201888300ea01ee05d8753032231641f8813680eb3654234897e8093036c2c0804904d60c9459f839506da41fc85c817f00ea0b9430386db0cbe0c3403d81c906f501d685c87c12129012602480db02420c4c7ff807506f60b94153828d015901d606d804904a60b0c0908fff0b0201d4151827680eb02cc2c080db009201d444482a7013102ce2c080db0092094c16181211ffe13ac0bf40ad8b02036c129815105521fa204cc0db0242160403a825306263ffc11d8099217221fc27b86631e6e0b940de863c81330a6c09540498092026405680751266099c2d7891e815b012404c826708ea08540bc891f00ea02b4488893305fa24d2056c8c311a612b446840998132012403a815302ae206c488893512661324171806701ba0c8204cc153013102ae0ab89108133012403a81e5123e055c044c0b305ae022405640498b02036c04c80c5009204cc08d8475042a125414880031d2607f412c800d0556053a024c0c504ce012406d809908ea085405d838d06c212942c0807501aa003410c8f1d062e1f6c10786070b4a02ac61f8c73023230aa06ac0db00ea16040248099018a099c23a84a5042a021c330838d06c2035208ec24f0005035603980bb001a086402b85051e3a0c5c3ed80bf041e181c2d280ab01aa0764385811d0e361f54854894b05da1afa0eccc1f1896046461a411d8176069c0558c2118a6046461b40ab8e4602ac4d7864d157503160f2858101b6012406288170ebe01d486985e303b103162c080db05ca1a9c08e852b04a242e414d823b0932429412882e50a56036c2c086a704b618a406242ad855a0c044e28c6c860310a41b842ad988231dc2158c6e818b0034062425b83fe09a2128c58100ea178c3038fbb03cb094c1c1411d8b0201d406d8133075e425403281550c0e1e9c7dd838309320a5a04cc0490b02036c04c879d04a60b0c08e82e5214a0864095411d8ebe047440b40998b02036c04c836f10fe007c10c8f64818b0864156409981b6048474f835f05ca16048208157062e0864156892304b6094472940498b0201d406d80c505ca0264295800d0092047413381e50c7a0bd6545900f0c0d079606d83f7043d012606d8099018a0b94295819d010e01220cec8a5033904763ce819c809301d440d80db0b02031404c81e5003e38c4172852b06020d2c3b890b9008e012408e84f705ea18f41fb83ff13790c0606d80c505ca0264295819c83cb0b9429580db007a067614d846c8133036c04c800d0339031604c80db001a03140cec335043d03160ce86610b0203142768527109103160ce826708ea1604006821500ea036c45b8357003e1dc4023836f06161dec062419d8b02036c3af881704a60b0c45b819d06ad026606d846d042a084405d800d043e036c2c086a7042222641b7821506f6123c24a809903ca019402b839f1c62068c03a800d061617d41808601063330641fa8c6086171c8c055830a86030784180872306171a5416b910b15750c0662e8c51188e315c29d86688133003406d858111320dec353836f03ca019402b839f00ea19fc2fa8f5714be024c065814b034640b404c828f047e0c0466c83730f5a389c393830b183e39bc664430b9d0e11ba180c12306e61eb4713830102320d1c682430198b639bc6be41239b22)))) (q (q (ReplayFast.packedGroup 6 0x1814079843d08c2044c15940e981ca068c036800700c21022072c157027501b61d3806c80c3068c03080c382ae087a04cc46915b901d606d847e80db01242b78577026d01860d18211011611d403681a30116094c18b807502ae060c0a880611e9e3d9464b834b07c2026409d81ff032e006a04cc3ad056101d612981a3011602640d1805f192e082c00d806d81820cbc06d81a3056601d40cb806c80eb036c15a82b304620c44045827d0752089482881ff0ce619741f0406d8346030c06d81a3056613d42758333040e0ad41188311011609f411983a9075a01cc003803703da0f8411286010da6157431a8641051a01b40a882db017e039403a8ae7130612c4123893480eb417c03a891081cb036c0728ae31fae29f2072c9411332451c57d40c381b60acc103831122250296108847481330eb41614007800e02641cd80c08133001c05280c30132039415883d7065e04ea072c21108ea3cda061c0a5000e030c1ce83a10561030e052800702460d24072835f0ab6030a072c21102d20ee428040c3800e012400681a3024604a404c8bd305660d24052834b0422030c3a18f5f01da155c18983e70875030e0038049001a068c09181290132030c1a480a507360b7431a834b03fe155c1b180e50032108407440e583462f4c061802101ca03a6129828081cb0acc07480e5142609ba091c007014a02641f0903b002a0a5c24c83a3058502960d18391000e050c09a81230346087c052813306920f640d88606814b068c09a821f000e050c0048049024602641cd827d1e6e2f4c06182b3056a0c4411886d3029e08ac0d88607046208441e981ff0aae0ca419e80a4829f3cdc31a8f550a2e38d420b829c828704d409dc1a3044904d60d18391000e048c04c813504fa3cdc278413581320b0c0b3889e8247001c108836b073a0e8409a8122826f08440b487030b1504d609d84750f35048e003839d0a9a08440d1812302d2378c2da822482470e841ce851d0591030e12f81428133068c77e8098814b094c25140998346001c09b809902460d8c0528c97026502960d184eb06be0d8c0a79037052e0eec2ab8553014a030c0b583590422402471c824d04ae04d40b082c7001a3caa0b0c0db08c60a5c24c85a509d6068c159864502c21b4c10f881b13720ca426381d3020205940b681e902ea079c05382ed12d505b639c873f0f161bdc21b84871fc625fc4b2905f130505960b2873b0ec60adc488416582ea079c46182ef1225058611c867c829f3c1c1f041238346001c0528137013205a429483e1024609f471a814f0a520f8420b827d01b6068c71c90a102760acc0c28517001208920a7c007034604dc05281690a520f84091827d1c6a068c850813b043d048e2208122814b08440524137842215341ce852302d202961dc8de3206e0a5a04cc00701320e8c13e8f371125010602083e08133068c11081a302660d241a58f071f921d0c1614007800e02640528e4103463284449404180821192052c32f0132001c09b81a3194210640d180991942001c09b814f01b602920a7c1a3013232840038137029e11fc052414f83460acc08980990346328400381370266068c1598e411d7e0c4c21d4099800e39040d1808b0029001e0d190c50a9a0a4404c8523000d026608f858e800f04dc7248007002643146a28e410422068c69683b307c202641b280dd0a3e00340a78eeb066e10f209bc1a302c24314148813682c3386c0d181291c8200520a7cf951d7e0a4411d4137823e3c32094c0651ed9048e78b8132823f036c161406b876201aa084c27d071903d628880f481f314ec02891151e6a01f2076c21107f638d40b480130772448a06ec54d025d03260b280c881ab260431c8956819329343288ac8818b06742768f1b001217ca060c253058500f6060821108d2108c01e8427085a10ac083825302ae054c77480c50ea20ba45ad80391e3a40b484481a30032128c06483af1b0e0f3c6c485fd06e63c443d58c590f42078c763834303663592064c1b9037e08dc52a40c59dd238dc79b84390532256c51a869314ad0306234803d0182109c216842b020e10940a9830f1dd2055c12984230152316471b8c64815302a448f8443119224441e683c3079604a47d340a98e460314054841312fe01244be40c5957225c452382e120fe01e455e40c188d2054c076830f000630e4060891f12e2034c7c08ab904522aea060c3c9079a341435e8d0a807b207c060803d018a0d544c38f591daa11742c6813111461aa42c940c5859e11ca060c0c1064e0a0c062811902460dac68340c581820a0c1938d8f00ca3c941b58cd88183341408c8cd51e4a019479e8288815b080c82f82d681370c8c099409981b60b2204acfbb201e19ca041c5cb0492368a03dc3f519550026857800880eb25948a38a7e80ab0a041ab404592fe29f45718ab90ffe281200ec27d1e6d002636c80088023021400e400980aa01d413e826b20a21acc0a98f3b063600240a8822f14be229407c8fc30136032c02f898a801305140069051043e3cec13581010c0e01d413e831b02a6020c02a81f308c6177435980490012004403f810f03ba01ec04c400984d63cec11e8075045e117c0069051043e068c75181010c82181c13e843902a6020c02a81f308c617842ee8045077a002479f8e7d04e6) (q (ReplayFast.packedGroup 6 0x108c2248c151c82391c00a8bd91be209e4609402f805a00ac01282630abe112c2ab855b0aa613dc0188c1117b2305417385fb17e600bc609850d0d0201640748e4d002900be27584f701b63fac31a847f069e084c1e083cf088900b60168c09005e00b4604802b01b600fc2048ef31e16072c4c5403f8056036c0168c09025e09c45da83f50c063042017c5490a9a20ba016c02b005a00bc06d840901ba15341788271196a0fd43018dba805f0a94012802b1de6036c2f8811719da072c786402d85e203ac01686ed06a100b617880eb0056036c23f844b00620a4421f8f111c360a0463e8d5b03c600b2015c29307b600ac017825d05a63022017c29307b600ac1f28c0480574314148823b0422399a012c02f07fa00ac68b803f004a0e7468d83ef0c063492012c02b1a2e00fc013802f004a346c00f83ef07e2349464888b709d6083c06240259a42013401f802b1a2e0e7c5e480271a3a00bc2fa811b008e419c038806d1a4e310c286868701a600941b980f90f5e340c3ae816706ee08ec1e687c11a45013601783fc807f00bc0158d17007e3484131829504ba2f2468d83eb1a3900fe017802b1a2e0d4c3c68bc9054a346a017c02b1a2e00bc01f804d1a360a945e48331039e3442026c03f005e00ac0a48d16807f00bc0158d171a42098c14a8bc91db2346a017c02b1a2e009c060402b805e00ac19f82f108a60dac5e4402f805600fc1d08d1b07de3494017833f07e23244301820f03f100fe01f8bc9005e02941df802b067e0b0c03582c9044e059c3998d031922034413a81c519fd00fe017802b075a0302017c3fd00a200ac01f802f00be0eb409083a5076a347402485851e2e310c1e48111157100fe028821700fa3472017cc91074a0fc468d402b9a4200bc01f8c9101ee310c01585f50bfa348c2fd80551a4900fe690802f00a200fc32d8d030a7601941fe80990bea310c02b8b4f034e33fa01fc02f00a2348468d853907fa17d401583ef07e2310c6928c91169e068c1078f56805f075c690833f005e00fc62183e1052e034c067849907762f2464882c307aa0e8c02f80cb19fe346c10581891a0500fe017840b005500de01f90ab016900be0178037005500be0eb80a5077e348419f8c4307c20a5c0178e6f04960eec3b787730bf61c1469290331a06057c029804d00d2324404780af000a03bc0968ee9198901a602f806880a7333468d83f1190e324201bcd210bf634942fe8d230bea075c02a80a502a642846668c4d1a360fc4648402b806e00ac029891f125e0f1c691809919220fd43008d2480a700dc0158d210a1e075c1df841119fe02941df8d2100a632441f88d1b00ca055478b8d250346037a029c1c312f100ae0eb8d211792014401583bf1d0215a41bb403783ae348419f8037077e02940588bc9032a00ac0688c91011a349429a880b1e6e014a058c0370182075c1d18d1b07de0fc46928c9100be313201bc1d700a200dc1d18d1b07e202c201bc051006e075c19f83af00ca3d6c68840b1992202660a98bc680a32f2404c8c4300a203446488ed30236026462180d11922440467f851b1da6331401582f101b609f41fe8077001200341ff8233068a1ddc379816f04862ae455e8f1314dd01465e4802b05e20cfc48f83c71a4602c413e83fd0bea039469081950a1e3cdc681853b035201441c540e5874217fc68d83ef1a4902c648f83c71a462f24178833f026601ac42e80b108ea08ec1358f3908f632441fa8d24816302640a08c428133034c1e4891e80fb01f41f58d1703ae3b0c688407d9a36114c14a83531a41015605880ba80a706a4681402787522f241cd83a7013222b401380d301a2310c64881531d55009e04c834907360ea41d388ad077e2f240728cc5004e081c68d80531a422d241f783f11a4a324407680551a4617f41bb820f0f0e24bc380800900fa2a2c00340ed8736346c1f88c9107de3494076820f14bd03b624e83a71a420e6c68d853901320efc1f78d25040e08bc13e8fc3084234a427b84fd0c1a0bcc69385f50a1a1a04093837681330ea45e48207045e0e6c68d83a71a4209f45a48ee519fe0fc41f78c911a4a218425180ed0132106c005834d0bea17f421085c51a4503b65e480d31886010c33d40e58736346c1d38d21008e039404c80d301a2310c7698c9081cb011c1038b4901ca034c6218139110103961df839b1a360e9c690853901ca348c28585fd08360ddc67f87850f660de40d183851a210396023820716920a040a9908881333b941ab8cff0a4e106c2fe8d2280e301c409c855f026634745e48263007e01b40728d0301da02941ec8ee9000638dc6918ccd04c234a42fe86070d0a026457740ed9a3a2f241318ed320ce207c6488d2701a21a1c28680f9005205f467f40e58272059c161830e80e32f24131827d00e23cdc681407184c60e6c68b802b04fa00fc036855f169214ec117820702723bac1879089077e128c4058ccd0a4a17da036c1ab035233fc6888d0300e2067a030c233058e206a003c0c100c2001c036819502ae068c77e80e904a60d2413e81a301da03941068dfd03f605dc009847881cb04ec076806d01b601840d1860701ca0acc11a40ed80da018400a40e980da0184003844a81cb003407d81fe80db055c0d180e500da01d414880db000e03a4785906d0a96) (ReplayFast.packedGroup 6 0x26f410581a718a900462e680c30002003c0158049056a0acc18882310036007402580bb20a2083c10688a301c608cc080806f021e0044231801f024a01cc00a8074803f1c4438a801f0fc21d943c882b7150100be74e8b76803b095c2188e5320963b8200dc0c30056012400782b306220ad435883c10da608e417b85b30d920ef44dc820504a60e0410986b10fa2038a007c00f003601cc0158001046a224c77e8133003a0652007c8db003601cc061802b008201240258d9d01a202ec0078cb30462082c414401b80362fa412988db0186012c4c68c67019e071c65982c3041e017c036401b97d2030c0008317005e181c107856b01c63d9401d801a805f00ac129804b0bd240b4000804100923da4300826d005e061c1f7804300be03041cb8eda808734d46c381a71ac900be061831700c6082c0718039005e3cda020c04300560124000804b01860184434818b07fe01048068213175216f45e9820d0c0d010e021805280c3012c0018cde80a700ac129804b000600042fa806b10d20e5c66c898d0752308c1258cd4808700ac129804b0006012400080c30082084c1cb8ba9131a017c1d483ff008633646638c2319ae335406781891912082c6684043808616f4806404387c2056a020c0030b96101466f8da301e241f406a402f805609f40898f230021007e38987150e361d9415b8968802300040158e55003d0006000802f0e660a4401583a10aee15bc02480c304760514249885b00220acc335860504d10046015800107420044017c02b00020e8402580c1017600ac00083a1018601241d2831701c61a6445180c105660e7403280608003180c00040118096051400840018082012c0218145000200460178d01103d00060208043028a00ac084823304a608ec02580c101860c5c2bb856f07f601240a08605040a047408d876d0002004423483ff1571010e015804101860c5c02481ef1d820e9c0a28205041618140218053047e01b4159843104e601e41f78d4f1ada01c45fe4079982235dc6af807180f605ea036c2411b1d014e0158049056a088c041404380563b042b78049031a02e415a898a8083180c020802b0ade01240c682b50071010606180431d821aec01580490c0601c41398605074e0c5c07181ef008201941a08e4300da01e411f807b02f6014a03dc51b0a2a36e203cc02b00920ad4041404180863b0406186bb0c061814015827d04660e9c18b80e30aee236c0368e4300823dfa036c1a500a701b473280388083030c0158049062e012c8288e431e0e0104030891f086224c40e9805307ba230a035c02b00920ad448d404380860cc4061831701c63bd41588253072e00ac024804b20a2180c03888a304661ef423480b706122b941458079085231c2021c0c3062e038c03580431cca030c18b80e30096038444640438c0601ac061831701c600ac024809d00e20f9c451804304661ef4032808480eb019446d4071856600e2036cb0b1ad9019603280b301a62ed2032c0b318350186407891e80bf0e8c0454057807a036c73387f10d5100fe1198049007e012c02ac9311222014e46480518d5624d2015c08b005600b406d80750226105201fc0091e76022c015802d089a01d201ec0db007a00fc00f8399009b2094016403f807e3df4016403f809a072401f404d811600fe01e80db01360a44161403d9e3e036c0154021810201fc01040239d0a1e842a3802280730edc03d8d8a806b14440c7402380463d02000c0050f7a2dfc0028dbf005a00041d58db3071a00942398433085e094c0a982c304760ff45e384a5001231e41f483c91579008e083835c80030004002805f005a21fc7ad8023071a2da409f88450466206c030802f065a0cac14f82550971008e016800510fe000402f8f5b1b29000600287bd004a00141c6802d075e00d40118039065e08cc2158d6d0a760464083846919da05f40008511034e00fa01cc38d027e11ca01ac005197e0fc46e24023800a035c0164005800a3654016839f000a00946c183a51b3601940178f1d034600e401880571eba34f46b5853b007a211401a850f007a000c495823f089e05ba002c031005a019401280050232008c78e8f1718660cbc119810708d210b4212842704a6054c16180a8804700b41cf8334800b00b41cf8335005a0e946e5839f1b6600c403280251e3a04ac64b8f1719e2008c6aa8c7901b20574737876f065e08cc0828005011e32f4046865b1b9a40ac6b84031805a01941cf83a5004a0294043804d1e3a04ac64b8f170062008c017877900a604646d98d5518f201446b8405399ce333c6198cd300a30ff41e4853b034e17d4405404d805a02040268d9500ca3d6a026c025005a0e941cf8065014a11d410a808100a6013410981190d0e01b4028830f00aa203a036c971045a2aea02ac0811eb50136016808100ca0e9402680539eb6366a026c1a3005a11d410a80a508460e7c0268db307fa17d41b987ad1c4e39bc05d8c78809b013401640519eb61162026c1a3009a0dcc2fa83fc809b1ec43c78374807f05347634031904633d2017c4591b2900b6016808b0062073c017836b1b1e09fc6c14031805e00b4045803105ce07246c14031805a022c0e48d9a805f00b404581c9005a261c2c680fe805b00ac012802d005e098c1738bf30abe112c06d847f1c36))) (q (q (ReplayFast.packedGroup 6 0xb4004801d08cd004e0058157003a0112006c005028a002c0168009003a000405284751146043424980570282003433a8015039240b401081c3013e076c19c85f30b96004c18c4015805a09f400e8005028a11d4052800b00ae228c004800d0cea050400f81331f3207dc0328930801b00b413e801f09d60d7c01f887f0535002e0ab802d001a0e0411980150016033200ac02d0012010a005c02d070208cc0068005028a02ec000800b07820724032802d00120074165893100a22442005c005005a0e04119800d00021694005879d054200b40048014801716940058005005a0e04119800d003e00240008ff9082e04541508015809a0ffc00d4013805a007c00e83090d5a0682005c005028e1ac400e80190016004c08582af07820bdc2d981dd09d10036016801f0012007442686d31c660122002c005005a00dc1d4839b0062009c00a800d005a2ff400e800907de008c608400d803a00c40168009002a001401b839b004e0034036802395163e5a006c2530072009408b801d006200b400480150a2e00341198103020a00d400280370752009c117801f000206d40e082a1050e0a1401e80230df22e1c014403d84a608bc66786dd0053011c12c8159035e0d5a011c117005a00040d185f502ba00a402d841b0f5a1eac37580230146334c3e48c54802b0094002802d006e0ea41cd8031001a08cc00f8001034617d409e8015007210cc6d281b5038219bc6b080230f56016a01cc025022e00d4002802d006e0e6c0008ced1b1e0a840a98002806b0014016803707520e6c018800d0466009c00f8009003a19dc1228025027a005408b803501220f140a984c101a6087201ac00d005a00040d1801d0bea371c6d2853903820abc6b0823f005200d201bc253004e00140168001007a00dc1f082970c020eec02c8151008207241d1803880b300b400f806901950106006803d005a00dc1f085bd006208cc01380090626052c0128065020e11444864037807a009c016801f0012000401b83b9012e00cc2f98553115e054c05a403784a600f4002822f076601043068153004e00da020c03d076616f42dd8027000a007431a8153006f428401b809304a61804006802d003e00740008151059a0b141898171055e0af401c83a3008100f601e81530175015e013802d003e002417a405384a60b5430a403d804a014c018800d04660014016801f0002068c2fa803d036e07241d180571ad6366c6c187471b1d00f60a9802d003e065408380090002068c2fa804b18d631f401e850f06f2009c00085330a76063402c8003036a308408b8b9c807b009c00081a30f5a1eac39387a11d8e01640da81c1173a311408b803d0f06308202cc001173e314408b8e310326308c0c6800280af00b400f8001034617d40db81c90746314462e8c57187231642a3850f00460e3a029c031004e00b400f8009003a014c04a80571516181a029c15300a5015e016801f0012007404a8f970c0d014e016800900620034119804b003e00040d185f500a6015c0128c8518d631f4287805918aa06d46334057805a00240068233009600b400f801d0002321463e868118ce0fcc6414053805a0024018800d0466012c007c02d001200746428c6b04ca077c3e6800e800b094c018802d003e002400e82c3072e08ec40d821500a6015c33b800d004e012c05d82ad00ba0014099405d84a608ec10a802d05860e5c00f801d1f32017202bc25300a608ec10a8031072e206c01682c3003e002400e800d004e012c05d831301c6015c30380951db601760fb804480af094c1cb881b005a002400e8f97011a0ab2029c253072e00b4161801f001213bc27b84fd004e1724424403184a600b400f8009003a09f405283810242116c029803109de19ac01385c9088e181a018c253003a00b4084835f04fa048422d80090cea014c23a801f004e17cc0f88607114a1f04018405384a600b4084835f04fa048422d801f0012007427e84ed0cea009c0f8819d006300c4099404d804e003400e891f0596401c38f873d06fe0afc0ea88e680970034021c01d015a0c2200dc027001a0074537801b05be3c4c184863b13fd00b6021802d04a60b0c18340438086009c000804b0c06072c80d88a50071012e021804d0895012600e85bd109a1b4c3038feb0be5010e0008409039a3bbc13d402380ba008a020c3d1000100fe13e82ba807b06ac07a403b8002272a00ec253023e0072016d06b005900ae48f83870b5e244c82f8942803b036c024803d003a00b402b86a708aa0e62013c2190001007e2c28000803b160c000401b94ea0b5c31d8a00802b039c0134011828a330406781eb1909003e06488368003055c00880c30036012c8288001128e029c4e789d100ce26a2000c01104a6003c01580a504660b0c231801b0096000453f896500ee451c83880bf0e3a03f486340018056003c0528233098e0004024801b00960b7c00a846b1e260c0c2e686070b4a2b8c273897e802b004415b87630e36030c025801b20a20ae45734011801e00ac052803e801f030c01580010092003c15a82b30622006c118804b20a202ec00e8011002a236c00f8c8118fa313c1fa81a71836082c62a401f8112247a00ac04b0322000400880c3001e00ac02482b505660c44118801b003a012c05d8c8118fa313c1fa83ff1836) (ReplayFast.packedGroup 4 0x455b400382ae2444000800b000a0024001891f120e0d6c17c843511910026000800905fe000c497891f02a623242578781002e23e43b080c70fc2066c49a40098002000c497891f02c624ca001c0c10156036c004800d018e27a40018869063a000405e8f3b19be1d3459a8130801b0004055800b925e054c49a88c904020822004c0ab000b0004497893310e6054c4644001804e054c0058157001a206c0078015014200b400480130096094c1618005028a00b4004801d0002019404083a9052e0eec1f386770982004200ac00b02ae0034007881b014e004e0168009003a0152007c00f01760014016801f001e004c20b800d028a005412982c304220014016801f00de38d401984f7067a128c5c983f5168500560028157001a00b40f5810b0422004c7788147028a002c00f8001115e06542328525037600bc029884705b20bec0e184028027094c0028145005a007c0048f9d0c0e02ec161839b151600bc19e8f10801f094c0028145005a003c1618c1b00260e6c1f88c708027094c016801f18fa0b0c1df8001034631ac02783f1174e0e8c638400f8016003440d800502ae051c0a2802d0012007400080131eaa172c7948edb18fe00ac03281c9112a06dc72d800e80270034002802d003e319c009801518fa320c3408c84802b)) (q (ReplayFast.packedGroup 2 0x1aac19087f5000a00343208015022610745a58007054200ea007c4b100050006007800101b60302007c009001d006e00d888e800300041fe40038b2e000a00dc0a7000500660008ae0802f000453d40158002294a009c00115bd0046000897c801f000456e400d80022b32005c001145100262058002800b) (ReplayFast.packedGroup 1 0x55c0a98009002200240008017001e004a000c001002e0b8400d800b018e000c00c8485095e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24767 : (runProg 6 (evenMask 217) (s24767,get4 s24767 0) p24767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h22 h24 h28 h39 h40 h42 h64 h72 h76 h79 h80 h86 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s24767 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4023 u42 42) u72 72) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1173 u24 24),Z5558,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u40 (R u39 Z2035 39) 40),Z6864,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,(R u88 Z2870 88)⟩,⟨⟨Z183,Z4604,Z183,Z183⟩,⟨(R Z1385 u28 28),(R (R Z5737 u42 42) u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2293 u76 76),(R (R Z7033 u64 64) u128 128),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3054⟩,⟨⟨Z512,(R Z4837 u72 72),Z512,Z512⟩,⟨(R u29 Z1555 29),Z5960,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),Z7330,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3359⟩,⟨⟨Z941,(R (R Z5176 u42 42) u106 106),Z941,Z941⟩,⟨Z1826,(R (R Z6652 u64 64) u128 128),Z1826,Z1826⟩,⟨Z2671,(R Z7692 u28 28),Z2671,Z2671⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4172,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u86 86) 88),Z5612,(R u88 (R (R Z1250 u72 72) u86 86) 88),(R u88 (R (R Z1250 u72 72) u86 86) 88)⟩,⟨(R Z2133 u106 106),Z6904,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z2969 u42 42)⟩,⟨⟨Z247,(R (R Z4672 u42 42) u106 106),Z247,Z247⟩,⟨Z1441,(R (R Z5771 u42 42) u106 106),Z1441,Z1441⟩,⟨(R u109 Z2325 109),Z7092,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4871 u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z6052,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3456⟩,⟨⟨Z988,Z5353,Z988,Z988⟩,⟨Z1852,Z6724,Z1852,Z1852⟩,⟨(R u113 Z2726 113),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4381,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1316,Z5666,Z1316,Z1316⟩,⟨Z2218,Z6930,Z2218,Z2218⟩,Z2999⟩,⟨⟨(R u39 Z310 39),(R Z4756 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1477 29),Z5806,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R (R Z7172 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3183⟩,⟨⟨(R u80 Z712 80),(R Z4902 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1733 u42 42),Z6164,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2588 49),Z7524,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3536⟩,⟨⟨(R u88 Z1026 88),Z5385,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u40 Z1925 40),(R Z6768 u28 28),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2781,Z7782,Z2781,Z2781⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4526 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1349,Z5699,Z1349,Z1349⟩,⟨Z2241,(R Z6988 u28 28),Z2241,Z2241⟩,Z3033⟩,⟨⟨(R u65 Z434 65),(R Z4798 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1503 29),(R (R Z5849 u42 42) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z7248,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5135,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1800,(R Z6521 u28 28),Z1800,Z1800⟩,⟨Z2649,(R (R Z7566 u64 64) u128 128),Z2649,Z2649⟩,Z3614⟩,⟨⟨(R u22 Z1105 22),Z5516,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R Z1973 u104 104),(R Z6833 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2818,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4042 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1179 88),Z5572,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u40 (R u39 Z2039 39) 40),(R (R Z6873 u64 64) u128 128),(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z191 u76 76),Z4620,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1394,Z5743,Z1394,Z1394⟩,⟨(R u45 Z2302 45),(R Z7042 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R Z538 u15 15),(R Z4845 u72 72),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1568 29),Z5980,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,(R Z7347 u28 28),Z2522,Z2522⟩,Z3392⟩,⟨⟨Z960,Z5180,Z960,Z960⟩,⟨(R u40 Z1830 40),Z6676,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2675,(R Z7700 u28 28),Z2675,Z2675⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4184,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),(R (R Z5634 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,Z6910,Z2197,Z2197⟩,Z2976⟩,⟨⟨Z262,Z4696,Z262,Z262⟩,⟨Z1452,Z5778,Z1452,Z1452⟩,⟨(R u45 Z2332 45),Z7103,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4875 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z6064,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7397 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3495⟩,⟨⟨Z999,(R (R Z5366 u42 42) u106 106),Z999,Z999⟩,⟨Z1859,Z6732,Z1859,Z1859⟩,⟨Z2748,Z7735,Z2748,Z2748⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4406,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1329 u28 28),Z5674,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2223,Z6950,Z2223,Z2223⟩,Z3006⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1486 93),Z5815,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),Z7205,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z5083,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1750,(R (R Z6292 u64 64) u128 128),Z1750,Z1750⟩,⟨(R u113 Z2602 113),Z7535,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3564⟩,⟨⟨(R u88 Z1032 88),(R (R Z5398 u42 42) u106 106),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u40 Z1937 40),(R (R Z6778 u64 64) u128 128),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2785 u86 86),Z7818,(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4534,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1355,Z5707,Z1355,Z1355⟩,⟨(R u12 Z2252 12),Z6994,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3038⟩,⟨⟨(R u65 Z447 65),(R Z4816 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1507 29),Z5853,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2505 49),Z7258,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3318⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5145,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1813 u103 103),(R (R (R Z6532 u28 28) u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2653,(R Z7586 u28 28),Z2653,Z2653⟩,Z3618⟩,⟨⟨(R (R u22 Z1118 22) u24 24),Z5527,(R (R u22 Z1118 22) u24 24),(R (R u22 Z1118 22) u24 24)⟩,⟨(R u40 (R u39 Z1978 39) 40),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,Z2831,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4146,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1190,Z5579,Z1190,Z1190⟩,⟨(R u40 Z2045 40),(R (R Z6880 u64 64) u128 128),(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u113 Z2933 113)⟩,⟨⟨Z218,(R (R Z4660 u42 42) u106 106),Z218,Z218⟩,⟨Z1406,Z5751,Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R (R Z7067 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3086⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4852 u42 42) u72 72) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1590 93),Z6008,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3432⟩,⟨⟨Z969,Z5185,Z969,Z969⟩,⟨Z1834,Z6696,Z1834,Z1834⟩,⟨Z2679,(R Z7712 u28 28),Z2679,Z2679⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4274,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1281 93),Z5645,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2205,Z6915,Z2205,Z2205⟩,Z2987⟩,⟨⟨Z282,Z4706,Z282,Z282⟩,⟨(R Z1463 u76 76),Z5788,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2339 45),(R Z7125 u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z689,(R (R (R Z4886 u42 42) u72 72) u106 106),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6116,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,Z7496,Z2574,Z2574⟩,Z3503⟩,⟨⟨Z1017,(R (R Z5375 u42 42) u106 106),Z1017,Z1017⟩,⟨(R Z1866 u104 104),Z6742,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2755,Z7749,Z2755,Z2755⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4450,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1337,(R (R Z5688 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2230,(R Z6960 u28 28),Z2230,Z2230⟩,Z3018⟩,⟨⟨(R u40 Z360 40),(R Z4766 u72 72),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u93 Z1492 93),(R (R Z5841 u42 42) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z7216 u28 28),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z5110,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R Z1760 u106 106),(R (R Z6400 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2612 113),Z7546,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩,⟨⟨Z1039,(R (R Z5402 u42 42) u106 106),Z1039,Z1039⟩,⟨Z1957,(R (R Z6805 u64 64) u128 128),Z1957,Z1957⟩,⟨Z2796,(R (R Z7832 u64 64) u128 128),Z2796,Z2796⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1359,Z5720,Z1359,Z1359⟩,⟨(R Z2263 u42 42),(R (R Z7008 u64 64) u128 128),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3044⟩,⟨⟨(R u12 Z471 12),(R Z4823 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1527 93),Z5859,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2509 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3326⟩,⟨⟨Z923,(R (R Z5158 u42 42) u106 106),Z923,Z923⟩,⟨Z1818,Z6560,Z1818,Z1818⟩,⟨Z2662,(R (R Z7617 u64 64) u128 128),Z2662,Z2662⟩,Z3633⟩,⟨⟨Z1160,Z5541,Z1160,Z1160⟩,⟨(R u40 (R u39 Z1984 39) 40),Z6843,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,(R Z2838 u103 103),(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4162 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1234 88),Z5593,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u40 Z2056 40),(R Z6890 u28 28),(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z2946⟩,⟨⟨(R u65 Z232 65),(R (R Z4667 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1410,Z5759,Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z7086,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3093⟩,⟨⟨(R u12 Z569 12),(R Z4863 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1594 93),Z6024,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z7364,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3451⟩,⟨⟨Z981,Z5191,Z981,Z981⟩,⟨Z1838,Z6714,Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R Z7721 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4296,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),Z5658,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2212,(R Z6921 u28 28),Z2212,Z2212⟩,(R Z2995 u106 106)⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4732,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u29 Z1469 29),(R (R Z5799 u42 42) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2363 109),Z7139,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3158⟩,⟨⟨(R u80 Z708 80),(R Z4898 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6148,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7518 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3527⟩,⟨⟨(R u88 Z1022 88),Z5380,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 Z1905 109),Z6754,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2771,(R (R Z7762 u64 64) u128 128),Z2771,Z2771⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4490,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1345,Z5693,Z1345,Z1345⟩,⟨Z2237,(R Z6983 u28 28),Z2237,Z2237⟩,Z3029⟩,⟨⟨(R u1 Z408 1),(R Z4790 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5845 u42 42) u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2435,(R Z7242 u28 28),Z2435,Z2435⟩,Z3254⟩,⟨⟨(R u80 Z819 80),Z5129,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1765,(R Z6496 u28 28),Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z7553,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3591⟩,⟨⟨(R u93 Z1083 93),Z5410,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,(R (R Z6817 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u39 Z2804 39),(R (R Z7842 u64 64) u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩,Z3876⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4584,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1380,(R (R Z5733 u42 42) u106 106),Z1380,Z1380⟩,⟨Z2285,(R (R Z7021 u64 64) u128 128),Z2285,Z2285⟩,Z3049⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4831 u42 42) u72 72) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1536 93),Z5868,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2513 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3339⟩,⟨⟨(R Z931 u86 86),(R (R Z5172 u42 42) u106 106),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1822,Z6636,Z1822,Z1822⟩,⟨Z2667,(R (R Z7632 u64 64) u128 128),Z2667,Z2667⟩,Z3642⟩,⟨⟨(R Z1169 u24 24),Z5547,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 (R u39 Z2031 39) 40),Z6851,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,(R u40 Z2843 40),(R Z4009 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4024 u42 42) u72 72) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1175 88),(R (R Z5567 u42 42) u106 106),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u40 (R u39 Z2036 39) 40),Z6866,(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,(R u88 Z2873 88)⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4606,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1388,Z5738,Z1388,Z1388⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7035 u64 64) u128 128),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3055⟩,⟨⟨(R u12 Z516 12),(R Z4838 u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1557 29),Z5964,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),(R (R Z7331 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3361⟩,⟨⟨Z953,(R (R Z5177 u42 42) u106 106),Z953,Z953⟩,⟨Z1827,Z6656,Z1827,Z1827⟩,⟨Z2672,(R (R (R Z7696 u28 28) u64 64) u128 128),Z2672,Z2672⟩,Z3691⟩⟩,⟨⟨⟨Z35,Z4174,Z35,Z35⟩,⟨(R u88 (R (R Z1251 u72 72) u86 86) 88),(R (R Z5618 u42 42) u106 106),(R u88 (R (R Z1251 u72 72) u86 86) 88),(R u88 (R (R Z1251 u72 72) u86 86) 88)⟩,⟨Z2189,(R Z6906 u28 28),Z2189,Z2189⟩,(R Z2970 u42 42)⟩,⟨⟨(R u22 Z250 22),Z4674,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1443,(R (R Z5772 u42 42) u106 106),Z1443,Z1443⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7093,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4872 u72 72),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6057 u28 28),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7391 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3458⟩,⟨⟨Z989,(R (R Z5356 u42 42) u106 106),Z989,Z989⟩,⟨Z1853,Z6726,Z1853,Z1853⟩,⟨Z2731,(R (R (R Z7731 u28 28) u64 64) u128 128),Z2731,Z2731⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4386,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1324,Z5670,Z1324,Z1324⟩,⟨Z2219,(R (R Z6931 u64 64) u128 128),Z2219,Z2219⟩,Z3002⟩,⟨⟨(R u39 Z316 39),(R Z4757 u72 72),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u29 Z1483 29),Z5807,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7177 u28 28),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z722 u77 77),(R Z4903 u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R Z1734 u42 42),(R (R Z6168 u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2589 49),Z7527,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3538⟩,⟨⟨(R u88 Z1027 88),Z5387,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u40 Z1928 40),Z6774,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2782 u86 86),Z7785,(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4527 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1351,Z5700,Z1351,Z1351⟩,⟨Z2242,(R Z6989 u28 28),Z2242,Z2242⟩,Z3034⟩,⟨⟨(R u65 Z440 65),(R Z4813 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1504 29),(R (R Z5850 u42 42) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),Z7250,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5137,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1801,(R Z6524 u28 28),Z1801,Z1801⟩,⟨Z2650,(R Z7578 u28 28),Z2650,Z2650⟩,Z3615⟩,⟨⟨(R u22 Z1114 22),Z5521,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z1974 u104 104),(R Z6835 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2820,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1180 88),Z5573,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u40 (R u39 Z2040 39) 40),Z6875,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4651 u42 42) u106 106),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1395,Z5745,Z1395,Z1395⟩,⟨(R u45 Z2305 45),Z7054,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3080⟩,⟨⟨(R u79 Z550 79),(R Z4846 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1580 93),(R Z5988 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),(R Z7348 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3393⟩,⟨⟨Z962,Z5182,Z962,Z962⟩,⟨(R u40 Z1831 40),Z6680,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2676,(R Z7701 u28 28),Z2676,Z2676⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4186,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1266 29),(R (R Z5636 u42 42) u106 106),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2198,Z6911,Z2198,Z2198⟩,Z2979⟩,⟨⟨(R u22 Z263 22),Z4698,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1454,Z5779,Z1454,Z1454⟩,⟨(R u45 Z2333 45),(R Z7119 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3105⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6080,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2556 113),(R Z7490 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3496⟩,⟨⟨Z1005,Z5368,Z1005,Z1005⟩,⟨Z1860,Z6734,Z1860,Z1860⟩,⟨(R u22 Z2749 22),Z7739,(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3793⟩⟩,⟨⟨⟨Z87,Z4434,Z87,Z87⟩,⟨(R Z1330 u28 28),Z5675,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2224,Z6952,Z2224,Z2224⟩,Z3009⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4763 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1488 93),(R (R Z5838 u42 42) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7206,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3209⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z5086,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1751,Z6365,Z1751,Z1751⟩,⟨(R u113 Z2603 113),Z7536,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3566⟩,⟨⟨(R u88 Z1033 88),(R (R Z5399 u42 42) u106 106),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u40 Z1939 40),(R Z6795 u28 28),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z2786 u86 86),(R (R Z7822 u64 64) u128 128),(R Z2786 u86 86),(R Z2786 u86 86)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4535,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1356,(R (R Z5710 u42 42) u106 106),Z1356,Z1356⟩,⟨(R u12 Z2260 12),(R (R Z7000 u64 64) u128 128),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3041⟩,⟨⟨(R Z455 u77 77),(R (R (R Z4819 u42 42) u72 72) u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 (R u22 Z1508 22) 29),Z5854,(R u29 (R u22 Z1508 22) 29),(R u29 (R u22 Z1508 22) 29)⟩,⟨(R u113 Z2506 113),Z7259,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3319⟩,⟨⟨Z883,Z5146,Z883,Z883⟩,⟨(R Z1814 u103 103),Z6544,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2654,(R (R (R Z7587 u28 28) u64 64) u128 128),Z2654,Z2654⟩,Z3619⟩,⟨⟨(R (R u22 Z1119 22) u24 24),Z5531,(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨(R u40 (R u39 Z1980 39) 40),Z6839,(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,(R Z2834 u103 103),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,Z5580,Z1193,Z1193⟩,⟨(R u40 Z2046 40),(R (R Z6882 u64 64) u128 128),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4663 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1407,(R (R Z5754 u42 42) u106 106),Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z7082,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3087⟩,⟨⟨(R u79 Z557 79),(R Z4857 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6012,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2527 49),Z7353,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3433⟩,⟨⟨Z971,Z5186,Z971,Z971⟩,⟨(R u40 Z1835 40),(R (R Z6700 u64 64) u128 128),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2680,(R Z7715 u28 28),Z2680,Z2680⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4278,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),Z5646,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R (R Z6916 u64 64) u128 128),Z2209,Z2209⟩,Z2990⟩,⟨⟨Z291,Z4708,Z291,Z291⟩,⟨(R Z1464 u76 76),(R (R Z5796 u42 42) u106 106),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2357 109),(R (R (R Z7127 u28 28) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4887 u42 42) u72 72) u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6120,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R (R Z7500 u64 64) u128 128),Z2575,Z2575⟩,Z3505⟩,⟨⟨Z1018,Z5376,Z1018,Z1018⟩,⟨(R Z1867 u104 104),Z6746,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2762,(R (R Z7753 u64 64) u128 128),Z2762,Z2762⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4454,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1342,(R (R Z5689 u42 42) u106 106),Z1342,Z1342⟩,⟨Z2231,Z6964,Z2231,Z2231⟩,Z3023⟩,⟨⟨(R u40 Z366 40),(R Z4767 u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u93 Z1493 93),(R (R Z5842 u42 42) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),(R (R Z7226 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z5114,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1761,Z6412,Z1761,Z1761⟩,⟨(R u113 Z2613 113),Z7548,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3577⟩,⟨⟨Z1042,Z5403,Z1042,Z1042⟩,⟨Z1960,(R Z6807 u28 28),Z1960,Z1960⟩,⟨(R u39 Z2797 39),(R (R Z7836 u64 64) u128 128),(R u39 Z2797 39),(R u39 Z2797 39)⟩,Z3868⟩⟩,⟨⟨⟨Z141,(R (R Z4562 u42 42) u106 106),Z141,Z141⟩,⟨Z1360,Z5722,Z1360,Z1360⟩,⟨Z2273,Z7016,Z2273,Z2273⟩,Z3046⟩,⟨⟨Z491,(R Z4824 u72 72),Z491,Z491⟩,⟨(R u93 Z1530 93),Z5863,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),Z7278,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3328⟩,⟨⟨Z924,Z5160,Z924,Z924⟩,⟨(R u40 Z1819 40),Z6564,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2663,Z7618,Z2663,Z2663⟩,Z3635⟩,⟨⟨Z1161,Z5542,Z1161,Z1161⟩,⟨(R u40 (R u39 Z1986 39) 40),(R (R Z6847 u64 64) u128 128),(R u40 (R u39 Z1986 39) 40),(R u40 (R u39 Z1986 39) 40)⟩,(R Z2839 u103 103),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4163 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1236 88),(R (R Z5601 u42 42) u106 106),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z2107 u42 42),(R (R Z6900 u64 64) u128 128),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z2947⟩,⟨⟨(R u65 Z233 65),(R (R Z4668 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,Z5760,Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z7088,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3094⟩,⟨⟨(R u12 Z574 12),(R Z4864 u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z6028 u64 64) u128 128),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2532 49),(R (R Z7369 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3452⟩,⟨⟨Z982,Z5335,Z982,Z982⟩,⟨Z1846,Z6715,Z1846,Z1846⟩,⟨(R u113 Z2714 113),(R (R (R Z7722 u28 28) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4298,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1299 93),Z5660,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2213,Z6923,Z2213,Z2213⟩,(R Z2996 u106 106)⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z4752 u72 72),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u29 Z1470 29),(R (R Z5800 u42 42) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2364 109),Z7152,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 Z709 80),(R Z4899 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6152,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7520 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3528⟩,⟨⟨Z1023,Z5381,Z1023,Z1023⟩,⟨(R u109 Z1906 109),Z6755,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2772,(R (R Z7765 u64 64) u128 128),Z2772,Z2772⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4494,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1346,Z5694,Z1346,Z1346⟩,⟨Z2238,(R Z6985 u28 28),Z2238,Z2238⟩,Z3030⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4792 u42 42) u72 72) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1500,(R (R Z5846 u42 42) u106 106),Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7243 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3255⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5131 u42 42) u106 106),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u39 Z1770 39),(R Z6500 u28 28),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2617 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3594⟩,⟨⟨(R u93 Z1088 93),Z5411,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1970,(R Z6829 u28 28),Z1970,Z1970⟩,⟨(R u39 Z2807 39),(R (R Z7845 u64 64) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3877⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4594 u42 42) u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1382 u28 28),(R (R Z5734 u42 42) u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2290 u76 76) u106 106),Z7022,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3050⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4834 u72 72),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1552 u86 86),Z5872,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2514 113),(R Z7309 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3351⟩,⟨⟨(R Z932 u86 86),(R (R Z5173 u42 42) u106 106),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u40 Z1823 40),Z6644,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2668,(R Z7688 u28 28),Z2668,Z2668⟩,Z3644⟩,⟨⟨(R Z1170 u24 24),Z5550,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 (R u39 Z2032 39) 40),Z6854,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,(R u40 Z2846 40),(R Z4016 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4030 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1177 88),(R (R Z5569 u42 42) u106 106),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u40 (R u39 Z2037 39) 40),(R (R Z6868 u64 64) u128 128),(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,(R u88 Z2879 88)⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4616,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1390,Z5740,Z1390,Z1390⟩,⟨(R u45 Z2297 45),(R (R Z7036 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3060⟩,⟨⟨(R u12 Z521 12),(R Z4840 u72 72),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1564 29),Z5968,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R Z7343 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3375⟩,⟨⟨Z957,Z5178,Z957,Z957⟩,⟨Z1828,Z6660,Z1828,Z1828⟩,⟨Z2673,(R Z7698 u28 28),Z2673,Z2673⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4176,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R (R Z1253 u72 72) u86 86) 88),(R (R Z5632 u42 42) u106 106),(R u88 (R (R Z1253 u72 72) u86 86) 88),(R u88 (R (R Z1253 u72 72) u86 86) 88)⟩,⟨Z2193,Z6907,Z2193,Z2193⟩,(R Z2972 u42 42)⟩,⟨⟨(R u22 Z259 22),Z4676,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1446,(R (R Z5773 u42 42) u106 106),Z1446,Z1446⟩,⟨Z2329,(R (R Z7094 u64 64) u128 128),Z2329,Z2329⟩,Z3102⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4873 u72 72),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6059 u28 28),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7394 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3488⟩,⟨⟨Z992,Z5357,Z992,Z992⟩,⟨Z1854,Z6729,Z1854,Z1854⟩,⟨Z2734,(R (R (R Z7732 u28 28) u64 64) u128 128),Z2734,Z2734⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4402,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1327,Z5671,Z1327,Z1327⟩,⟨Z2220,Z6946,Z2220,Z2220⟩,Z3003⟩,⟨⟨(R Z321 u15 15),(R Z4758 u72 72),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u93 Z1484 93),Z5808,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),(R (R Z7187 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z5079,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1735,Z6216,Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z7532,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3540⟩,⟨⟨(R u88 Z1028 88),Z5389,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u40 Z1935 40),Z6775,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2783 u86 86),(R (R Z7786 u64 64) u128 128),(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4528 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1353,Z5701,Z1353,Z1353⟩,⟨(R u12 Z2249 12),(R Z6990 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3035⟩,⟨⟨(R u65 Z441 65),(R Z4814 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 (R u22 Z1505 22) 29),(R (R Z5851 u42 42) u106 106),(R u29 (R u22 Z1505 22) 29),(R u29 (R u22 Z1505 22) 29)⟩,⟨(R u49 Z2492 49),Z7251,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5141 u42 42) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1811,(R (R (R Z6529 u28 28) u64 64) u128 128),Z1811,Z1811⟩,⟨Z2651,(R Z7579 u28 28),Z2651,Z2651⟩,Z3616⟩,⟨⟨(R (R u22 Z1116 22) u24 24),Z5522,(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨Z1975,(R Z6836 u28 28),Z1975,Z1975⟩,Z2822,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4126,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1181 88),Z5577,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u40 Z2042 40),(R (R Z6877 u64 64) u128 128),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4655 u42 42) u106 106),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1396,Z5746,Z1396,Z1396⟩,⟨(R u45 Z2312 45),(R Z7057 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3081⟩,⟨⟨(R u79 Z551 79),(R Z4847 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5992,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2524 49),(R Z7349 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨Z967,Z5183,Z967,Z967⟩,⟨Z1832,(R (R Z6688 u64 64) u128 128),Z1832,Z1832⟩,⟨Z2677,(R Z7703 u28 28),Z2677,Z2677⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4188,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1267 29),Z5639,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2199,Z6912,Z2199,Z2199⟩,Z2983⟩,⟨⟨(R u22 Z267 22),Z4700,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1460 u76 76),Z5781,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2337 45),(R Z7121 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z671,(R (R (R Z4884 u42 42) u72 72) u106 106),Z671,Z671⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6084,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2557 113),Z7492,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3498⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z5372,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1864,Z6735,Z1864,Z1864⟩,⟨(R u22 Z2752 22),(R (R Z7740 u64 64) u128 128),(R u22 Z2752 22),(R u22 Z2752 22)⟩,Z3794⟩⟩,⟨⟨⟨Z88,(R (R Z4442 u42 42) u106 106),Z88,Z88⟩,⟨Z1335,Z5677,Z1335,Z1335⟩,⟨Z2225,Z6955,Z2225,Z2225⟩,Z3012⟩,⟨⟨Z354,(R Z4764 u72 72),Z354,Z354⟩,⟨(R u93 Z1489 93),(R (R Z5839 u42 42) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z7211,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3211⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z5106,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1754,Z6367,Z1754,Z1754⟩,⟨(R u113 Z2604 113),Z7537,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3569⟩,⟨⟨(R u88 Z1034 88),(R (R Z5400 u42 42) u106 106),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u40 Z1940 40),Z6799,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2787,(R (R Z7829 u64 64) u128 128),Z2787,Z2787⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4536,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1357,Z5712,Z1357,Z1357⟩,⟨(R u12 Z2261 12),Z7002,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3042⟩,⟨⟨Z459,(R Z4821 u72 72),Z459,Z459⟩,⟨(R u29 (R u22 Z1509 22) 29),Z5856,(R u29 (R u22 Z1509 22) 29),(R u29 (R u22 Z1509 22) 29)⟩,⟨(R u113 Z2507 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3320⟩,⟨⟨(R u22 Z894 22),Z5148,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1815,Z6552,Z1815,Z1815⟩,⟨Z2659,(R (R Z7604 u64 64) u128 128),Z2659,Z2659⟩,Z3620⟩,⟨⟨(R (R u22 Z1121 22) u24 24),(R (R Z5535 u42 42) u106 106),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨(R u40 (R u39 Z1981 39) 40),Z6841,(R u40 (R u39 Z1981 39) 40),(R u40 (R u39 Z1981 39) 40)⟩,(R Z2836 u103 103),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4154,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1200,Z5587,Z1200,Z1200⟩,⟨(R u40 Z2049 40),(R (R Z6883 u64 64) u128 128),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4664 u42 42) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1408,Z5756,Z1408,Z1408⟩,⟨(R u109 Z2316 109),(R Z7084 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3088⟩,⟨⟨(R Z562 u76 76),(R Z4859 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1592 93),Z6016,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),Z7356,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3434⟩,⟨⟨Z979,Z5189,Z979,Z979⟩,⟨(R u40 Z1836 40),(R (R Z6708 u64 64) u128 128),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2682 49),(R (R (R Z7717 u28 28) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4288 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),(R (R Z5656 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2210,Z6918,Z2210,Z2210⟩,(R Z2993 u106 106)⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4716,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1465 u76 76),(R (R Z5797 u42 42) u106 106),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2358 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4888 u42 42) u72 72) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6125 u28 28),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7513 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3506⟩,⟨⟨(R u88 Z1020 88),Z5377,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1869 u104 104),(R (R Z6747 u64 64) u128 128),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2763,Z7757,Z2763,Z2763⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4466,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1343,(R (R Z5690 u42 42) u106 106),Z1343,Z1343⟩,⟨Z2235,(R (R Z6970 u64 64) u128 128),Z2235,Z2235⟩,Z3026⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4787 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1495 93),(R (R Z5843 u42 42) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z7238 u28 28),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z5115,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R Z1762 u106 106),Z6432,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2614 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3578⟩,⟨⟨(R u29 (R u22 Z1044 22) 29),Z5404,(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨Z1967,Z6811,Z1967,Z1967⟩,⟨(R u39 Z2801 39),(R (R Z7839 u64 64) u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3874⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4563 u42 42) u106 106),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1374,Z5724,Z1374,Z1374⟩,⟨Z2274,Z7017,Z2274,Z2274⟩,Z3047⟩,⟨⟨Z502,(R Z4825 u72 72),Z502,Z502⟩,⟨(R u93 Z1532 93),Z5864,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3333⟩,⟨⟨Z929,Z5162,Z929,Z929⟩,⟨Z1820,(R (R Z6568 u64 64) u128 128),Z1820,Z1820⟩,⟨Z2665,(R (R Z7622 u64 64) u128 128),Z2665,Z2665⟩,Z3639⟩,⟨⟨Z1165,(R (R Z5544 u42 42) u106 106),Z1165,Z1165⟩,⟨(R u40 (R u39 Z1987 39) 40),Z6849,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,Z2840,(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4164 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1245 88),Z5606,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u109 Z2121 109),Z6901,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2953⟩,⟨⟨(R u65 Z239 65),(R (R Z4670 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1412,(R (R Z5769 u42 42) u106 106),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z7089,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3098⟩,⟨⟨(R u12 Z580 12),(R Z4866 u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1606,Z6032,Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R (R Z7382 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3454⟩,⟨⟨Z985,(R (R Z5345 u42 42) u106 106),Z985,Z985⟩,⟨Z1847,Z6718,Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4306,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,Z5662,Z1304,Z1304⟩,⟨Z2214,Z6925,Z2214,Z2214⟩,(R Z2997 u106 106)⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z4754 u72 72),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R u29 Z1473 29),(R (R Z5801 u42 42) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2365 109),(R (R Z7157 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 Z710 80),(R Z4900 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6156,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3531⟩,⟨⟨Z1024,(R (R Z5383 u42 42) u106 106),Z1024,Z1024⟩,⟨(R Z1920 u103 103),Z6758,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2774,Z7776,Z2774,Z2774⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4496,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1347,Z5695,Z1347,Z1347⟩,⟨Z2239,(R Z6986 u28 28),Z2239,Z2239⟩,Z3031⟩,⟨⟨(R u1 Z415 1),(R Z4796 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1501 29),(R (R Z5847 u42 42) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2468 80),(R Z7245 u28 28),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5132,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,(R Z6508 u28 28),Z1789,Z1789⟩,⟨Z2626,Z7562,Z2626,Z2626⟩,Z3595⟩,⟨⟨(R Z1091 u86 86),Z5509,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R Z1971 u104 104),(R Z6830 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2815,(R (R Z7848 u64 64) u128 128),Z2815,Z2815⟩,Z3878⟩⟩,⟨⟨⟨Z164,(R (R Z4596 u42 42) u106 106),Z164,Z164⟩,⟨(R Z1383 u28 28),(R (R Z5735 u42 42) u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z7026 u64 64) u128 128),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3051⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4835 u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1553,(R (R Z5950 u64 64) u128 128),Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z7311,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩,⟨⟨Z933,(R (R Z5174 u42 42) u106 106),Z933,Z933⟩,⟨(R u40 Z1824 40),Z6648,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2669,(R Z7690 u28 28),Z2669,Z2669⟩,Z3647⟩,⟨⟨(R Z1171 u24 24),Z5554,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u40 (R u39 Z2033 39) 40),(R (R Z6855 u64 64) u128 128),(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,(R u40 Z2852 40),(R (R (R Z4021 u42 42) u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4034 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1178 88),(R (R Z5570 u42 42) u106 106),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u40 (R u39 Z2038 39) 40),Z6869,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨(R Z190 u72 72),Z4618,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1393,Z5742,Z1393,Z1393⟩,⟨(R u45 Z2298 45),Z7039,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3066⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1566 29),Z5976,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),(R Z7344 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3382⟩,⟨⟨Z959,Z5179,Z959,Z959⟩,⟨(R u40 Z1829 40),(R (R Z6672 u64 64) u128 128),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2674,(R Z7699 u28 28),Z2674,Z2674⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4182,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,(R (R Z5633 u42 42) u106 106),Z1254,Z1254⟩,⟨Z2196,Z6908,Z2196,Z2196⟩,Z2973⟩,⟨⟨(R u22 Z261 22),Z4694,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1448,Z5776,Z1448,Z1448⟩,⟨(R u45 Z2331 45),Z7101,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4874 u72 72),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z6060 u28 28),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7396 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3489⟩,⟨⟨Z993,Z5358,Z993,Z993⟩,⟨Z1858,(R (R Z6730 u64 64) u128 128),Z1858,Z1858⟩,⟨(R u22 Z2743 22),Z7734,(R u22 Z2743 22),(R u22 Z2743 22)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4404,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1328 u28 28),(R (R Z5673 u42 42) u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2222,(R Z6948 u28 28),Z2222,Z2222⟩,Z3005⟩,⟨⟨(R u79 Z340 79),(R Z4759 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1485 93),Z5810,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7204 u28 28),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z5081 u42 42) u106 106),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R Z1736 u42 42),(R (R Z6232 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2591 49),Z7533,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3559⟩,⟨⟨Z1031,(R (R Z5397 u42 42) u106 106),Z1031,Z1031⟩,⟨(R u40 Z1936 40),Z6777,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2784 u86 86),(R (R Z7796 u64 64) u128 128),(R Z2784 u86 86),(R Z2784 u86 86)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4533,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1354,Z5705,Z1354,Z1354⟩,⟨(R u12 Z2251 12),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3037⟩,⟨⟨(R u65 Z446 65),(R Z4815 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1506 29),(R (R Z5852 u42 42) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5143,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u103 103),(R (R (R Z6531 u28 28) u64 64) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2652,(R Z7584 u28 28),Z2652,Z2652⟩,Z3617⟩,⟨⟨(R (R u22 Z1117 22) u24 24),(R (R Z5525 u42 42) u106 106),(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨(R Z1976 u104 104),(R Z6837 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2828,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1184 88),Z5578,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u40 Z2043 40),Z6879,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4656 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1402,Z5749,Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z7062,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3082⟩,⟨⟨(R u79 Z555 79),(R Z4848 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1583 93),Z6004,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),(R Z7350 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3427⟩,⟨⟨Z968,Z5184,Z968,Z968⟩,⟨Z1833,Z6692,Z1833,Z1833⟩,⟨Z2678,(R (R (R Z7704 u28 28) u64 64) u128 128),Z2678,Z2678⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4270,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1278,Z5644,Z1278,Z1278⟩,⟨Z2204,Z6913,Z2204,Z2204⟩,Z2985⟩,⟨⟨Z269,Z4702,Z269,Z269⟩,⟨(R Z1462 u76 76),Z5784,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2338 45),(R Z7124 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z688,(R (R (R Z4885 u42 42) u72 72) u106 106),Z688,Z688⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z6100 u64 64) u128 128),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2558 113),Z7494,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3500⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z5373,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R Z1865 u104 104),(R Z6737 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u22 Z2754 22),Z7748,(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4443 u42 42) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1336,Z5679,Z1336,Z1336⟩,⟨Z2229,(R (R Z6958 u64 64) u128 128),Z2229,Z2229⟩,Z3017⟩,⟨⟨(R u40 Z357 40),(R Z4765 u72 72),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u93 Z1490 93),(R (R Z5840 u42 42) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),(R (R Z7214 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3228⟩,⟨⟨(R u80 (R u79 Z760 79) 80),(R (R Z5108 u42 42) u106 106),(R u80 (R u79 Z760 79) 80),(R u80 (R u79 Z760 79) 80)⟩,⟨(R Z1759 u106 106),Z6368,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2605 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩,⟨⟨Z1035,(R (R Z5401 u42 42) u106 106),Z1035,Z1035⟩,⟨Z1956,Z6801,Z1956,Z1956⟩,⟨(R u39 Z2795 39),(R (R Z7831 u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4538,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1358,(R (R Z5718 u42 42) u106 106),Z1358,Z1358⟩,⟨(R u12 Z2262 12),Z7007,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3043⟩,⟨⟨(R u12 Z460 12),(R Z4822 u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1510 29),Z5857,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2508 113),Z7272,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3325⟩,⟨⟨Z907,(R (R Z5150 u42 42) u106 106),Z907,Z907⟩,⟨(R Z1817 u103 103),Z6556,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2660,Z7612,Z2660,Z2660⟩,Z3632⟩,⟨⟨Z1148,Z5537,Z1148,Z1148⟩,⟨(R u40 (R u39 Z1983 39) 40),Z6842,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,(R Z2837 u103 103),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4156,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1232 88),Z5589,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u40 Z2050 40),Z6887,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2942⟩,⟨⟨(R u65 Z227 65),(R (R Z4666 u42 42) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1409,Z5757,Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z7085,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3092⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6020,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2530 49),(R (R Z7361 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3437⟩,⟨⟨Z980,Z5190,Z980,Z980⟩,⟨(R u40 Z1837 40),(R (R Z6712 u64 64) u128 128),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2708 113),(R Z7719 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4294,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1292 93),Z5657,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2211,Z6919,Z2211,Z2211⟩,Z2994⟩,⟨⟨(R Z295 u72 72),Z4720,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1468 29),(R (R Z5798 u42 42) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),Z7138,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z695 u16 16),(R Z4896 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6132,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),(R Z7515 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3512⟩,⟨⟨(R u88 Z1021 88),Z5379,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1870 u104 104),(R Z6753 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2768,(R (R Z7758 u64 64) u128 128),Z2768,Z2768⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4478,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1344,(R (R Z5692 u42 42) u106 106),Z1344,Z1344⟩,⟨Z2236,(R Z6982 u28 28),Z2236,Z2236⟩,Z3028⟩,⟨⟨Z406,(R Z4788 u72 72),Z406,Z406⟩,⟨(R u93 Z1497 93),(R (R Z5844 u42 42) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z7239 u28 28),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R (R Z5120 u42 42) u106 106),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R Z1763 u106 106),(R (R Z6448 u64 64) u128 128),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2615 113),Z7552,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3589⟩,⟨⟨(R u93 Z1082 93),Z5409,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1968,Z6813,Z1968,Z1968⟩,⟨(R u39 Z2803 39),(R (R Z7841 u64 64) u128 128),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3875⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4564 u42 42) u106 106),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1376,(R (R Z5732 u42 42) u106 106),Z1376,Z1376⟩,⟨Z2276,Z7020,Z2276,Z2276⟩,Z3048⟩,⟨⟨(R Z506 u76 76),(R Z4826 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1533 93),Z5867,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3337⟩,⟨⟨(R Z930 u86 86),Z5164,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1821,(R (R Z6600 u64 64) u128 128),Z1821,Z1821⟩,⟨Z2666,(R (R Z7629 u64 64) u128 128),Z2666,Z2666⟩,Z3641⟩,⟨⟨Z1167,Z5546,Z1167,Z1167⟩,⟨(R u39 Z1996 39),Z6850,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2841,(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4170,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u86 86) 88),(R (R Z5610 u42 42) u106 106),(R u88 (R (R Z1248 u72 72) u86 86) 88),(R u88 (R (R Z1248 u72 72) u86 86) 88)⟩,⟨(R u109 Z2122 109),Z6903,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2959⟩,⟨⟨(R Z244 u77 77),(R (R Z4671 u42 42) u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1440,(R (R Z5770 u42 42) u106 106),Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z7091,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R Z4869 u42 42) u72 72) u106 106),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z6036,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2550 113),Z7383,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3455⟩,⟨⟨Z986,Z5352,Z986,Z986⟩,⟨Z1848,(R Z6720 u28 28),Z1848,Z1848⟩,⟨(R u113 Z2720 113),(R Z7728 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4378,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,(R (R Z5665 u42 42) u106 106),Z1307,Z1307⟩,⟨Z2217,Z6926,Z2217,Z2217⟩,(R Z2998 u106 106)⟩,⟨⟨Z300,(R Z4755 u72 72),Z300,Z300⟩,⟨(R u29 Z1474 29),Z5804,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,(R (R Z7162 u64 64) u128 128),Z2382,Z2382⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 Z711 80),(R Z4901 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1712,Z6160,Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z7522,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3533⟩,⟨⟨Z1025,Z5384,Z1025,Z1025⟩,⟨Z1924,(R (R Z6763 u64 64) u128 128),Z1924,Z1924⟩,⟨Z2777,(R (R Z7781 u64 64) u128 128),Z2777,Z2777⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4518,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1348,Z5698,Z1348,Z1348⟩,⟨Z2240,(R Z6987 u28 28),Z2240,Z2240⟩,Z3032⟩,⟨⟨(R u1 Z421 1),(R Z4797 u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 (R u22 Z1502 22) 29),(R (R Z5848 u42 42) u106 106),(R u29 (R u22 Z1502 22) 29),(R u29 (R u22 Z1502 22) 29)⟩,⟨(R u80 Z2474 80),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5133,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,(R Z6516 u28 28),Z1799,Z1799⟩,⟨Z2628,(R (R Z7563 u64 64) u128 128),Z2628,Z2628⟩,Z3613⟩,⟨⟨(R u22 Z1102 22),Z5511,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z1972 u104 104),(R Z6832 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2817,(R (R Z7852 u64 64) u128 128),Z2817,Z2817⟩,Z3879⟩⟩,⟨⟨⟨Z177,Z4602,Z177,Z177⟩,⟨(R Z1384 u28 28),(R (R Z5736 u42 42) u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7030 u64 64) u128 128),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3052⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4836 u72 72),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1554 29),Z5956,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),(R (R Z7319 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3357⟩,⟨⟨(R Z934 u86 86),(R (R Z5175 u42 42) u106 106),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u40 Z1825 40),(R (R Z6649 u64 64) u128 128),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2670,(R Z7691 u28 28),Z2670,Z2670⟩,Z3649⟩,⟨⟨(R Z1172 u24 24),Z5556,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 (R u39 Z2034 39) 40),Z6863,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,Z2867,(R (R (R Z4022 u42 42) u72 72) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24767 ok24767)
