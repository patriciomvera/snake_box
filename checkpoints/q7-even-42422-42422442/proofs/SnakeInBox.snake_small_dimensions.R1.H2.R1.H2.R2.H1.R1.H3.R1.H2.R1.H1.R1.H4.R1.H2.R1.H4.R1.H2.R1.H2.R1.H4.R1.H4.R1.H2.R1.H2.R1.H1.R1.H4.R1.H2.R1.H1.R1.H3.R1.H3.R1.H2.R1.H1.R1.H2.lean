import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s36334 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 109961632350236) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377247941) (lf 882790748645785614) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 8560172037099036901396) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3228021) (lf 9597722763) (lf 9597722763)) (node (lf 4362477615) (lf 112163608428616) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114897932) (lf 1130504672546062372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654017630382) (lf 8781541981979301953572) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 6641530511650192507012) (lf 16912449603) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 7527046286976412385308) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 1130512370469748792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372058511608756486326) (lf 1153051258790969392) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274378863047984037892) (lf 810743601377476654) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 9371810776238875213870) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 140754334580840) (lf 16980353229) (lf 16980353229)) (lf 3219847))) (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 130304007577741) (lf 15033172008) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035937878814244998) (lf 747682760227078164) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 8707655918795945803798) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308936883) (lf 138552827412566) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 1130538757407031332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657384043480219696) (lf 1153051257985663012) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 819738705199775878) (lf 123156242301024) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35737953558569) (lf 918828887084204072) (lf 35737953558569) (lf 35737953558569)) (node (lf 999917328870719638) (lf 936856482887630916) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753864818872) (lf 8560226106682844512324) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 88859811120682653817520134) (lf 954868679756505152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523358271) (lf 9371909865326282195008) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 1108019659154571380) (lf 843877) (lf 843877)) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3539279) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810447) (lf 105564793733166) (lf 61026049810447) (lf 61026049810447)) (node (lf 7047028805) (lf 1071941933398343700) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 6494001601647080685604) (lf 1941613) (lf 1941613))) (node (node (lf 95667109314694) (lf 1597480) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025196665124454420) (lf 112160387203112) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 794705) (lf 1130533259983028262) (lf 794705) (lf 794705)) (node (lf 16980549875) (lf 1153022670817132582) (lf 16980549875) (lf 16980549875))) (node (node (lf 1286173) (lf 1144000075715338268) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 918834384642424872) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 1044943975603830854) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 1153051260267364422) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727649128487) (lf 1008922875703066708) (lf 57727649128487) (lf 57727649128487)) (node (lf 11806208975238779568176) (lf 698136016963354636) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 1153030365653811212) (lf 1892515) (lf 1892515)) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3195235) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971431) (lf 139650057355316) (lf 131403384971431) (lf 131403384971431)) (node (lf 630859) (lf 1130512368188047382) (lf 630859) (lf 630859)) (node (lf 1135037413930598572) (lf 9002803831672416895012) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 963869286505037876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 1130517867491098672) (lf 1744981) (lf 1744981)) (node (lf 69826975162455) (lf 7674674293757002055728) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 794689) (lf 138549404860456) (lf 794689) (lf 794689)) (node (lf 1466523) (lf 7084360466799689891884) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 1071971070926241872) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099197104318) (lf 1153055660864077932) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7181017131) (lf 12080840756) (lf 7181017131) (lf 7181017131)) (node (lf 614467) (lf 1130531059214909452) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 8781442890692871716878) (lf 7852564517) (lf 7852564517)) (lf 3391789)))) (node (node (node (node (lf 548875) (lf 3473723) (lf 548875) (lf 548875)) (node (lf 90673421238059478307651596) (lf 123155772080156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 1044920335231418382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 1153051256911921172) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477609) (lf 138551887888456) (lf 4362477609) (lf 4362477609)) (node (lf 112713566560397) (lf 1130512369127571492) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 8707800041680603316260) (lf 7449944145) (lf 7449944145))) (node (node (lf 7822230220957683957892) (lf 17047249022) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418967) (lf 7527136358968959959068) (lf 135801968418967) (lf 135801968418967)) (node (lf 7986667591) (lf 1130531062167699512) (lf 7986667591) (lf 7986667591)) (node (lf 17249001705) (lf 9076689898154307928120) (lf 17249001705) (lf 17249001705))) (node (node (lf 810742502000967812) (lf 1144009973803499566) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16980123837) (lf 9371765743541136310324) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 1130537662727225452) (lf 17114603743) (lf 17114603743)) (lf 3293443))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 98967589650476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4899528773) (lf 828747553519894548) (lf 4899528773) (lf 4899528773)) (node (lf 7047028777) (lf 7305793441184017317910) (lf 7047028777) (lf 7047028777))) (node (node (lf 918820095354028164) (lf 3408255) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (node (lf 5436399631) (lf 1130500274633703462) (lf 5436399631) (lf 5436399631)) (node (lf 16577896691) (lf 7305703377987562766374) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870386017198214) (lf 89620666974236) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1405158271937314856) (lf 900815587817930792) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 9076798001593970114710) (lf 1062957274601717828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007723) (lf 1153049061109858372) (lf 1007723) (lf 1007723))) (node (node (lf 127005875298439) (lf 1144019866924638272) (lf 127005875298439) (lf 127005875298439)) (node (lf 516143) (lf 7896161336625625464904) (lf 516143) (lf 516143)) (node (lf 942183) (lf 140753998405750) (lf 942183) (lf 942183)) (lf 3358995))) (node (node (node (lf 13221666949) (lf 3211609) (lf 13221666949) (lf 13221666949)) (node (lf 91277957880799342247591950) (lf 117659421818926) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 860233) (lf 1130538756333289492) (lf 860233) (lf 860233)) (node (lf 8389501005) (lf 7674593222366639472676) (lf 8389501005) (lf 8389501005))) (node (node (lf 5570224147) (lf 11678277678) (lf 5570224147) (lf 5570224147)) (node (lf 134702322573461) (lf 138548666662952) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027423944) (lf 1130537658029604902) (lf 14027423944) (lf 14027423944)) (node (lf 16980549861) (lf 8560181054193896308774) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386137229) (lf 95662008287272) (lf 103914386137229) (lf 103914386137229)) (node (lf 417835) (lf 1008911876090232872) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 1071965573368102982) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 8707908152260916215888) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31339370061861) (lf 1135024762163740739) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115557171377) (lf 738675560435449868) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990851) (lf 1153051256375050252) (lf 1990851) (lf 1990851)) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3178857) (lf 13355901063) (lf 13355901063)) (node (lf 7010555477762724118670) (lf 116560447045686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1053954476615417994) (lf 1062934734277804054) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413527748780) (lf 7674674287159932289060) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 99516071190675) (lf 13691805772) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772698647) (lf 963875883574804544) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433429) (lf 1130533260654116912) (lf 7852433429) (lf 7852433429)) (node (lf 17114783987) (lf 1153022671488221232) (lf 17114783987) (lf 17114783987))) (node (node (lf 319523) (lf 810742501865848876) (lf 319523) (lf 319523)) (node (lf 2056347) (lf 9371756731943835041836) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 1130538760359821392) (lf 8389369941) (lf 8389369941)) (lf 141304359002305)) (node (node (lf 11611234443) (lf 13691453516) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 1130534357749841932) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 9076689875064563744782) (lf 15638241477) (lf 15638241477)) (lf 3359023)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 11677319208) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839069255) (lf 1071934784895041550) (lf 5839069255) (lf 5839069255)) (node (lf 16040927463) (lf 7674584207470803320854) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879694508) (lf 123158993305676) (lf 11879694508) (lf 11879694508)) (node (lf 121510062301325) (lf 1130531060825522212) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315726385) (lf 1153035864822644772) (lf 7315726385) (lf 7315726385))) (node (node (lf 5838659603) (lf 95668451606574) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 9371810766343270563868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419007622332438) (lf 1130534360702631992) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248985273) (lf 9076861034940148318264) (lf 17248985273) (lf 17248985273))) (node (node (lf 8412526040113556504708) (lf 1135006073083625524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 9371864822732938641460) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 140753327317100) (lf 141302345490641) (lf 141302345490641)) (lf 3449251))) (node (node (node (lf 303109) (lf 3375437) (lf 303109) (lf 303109)) (node (lf 8707709976289488437388) (lf 112161729380396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047028807) (lf 891797948303196180) (lf 7047028807) (lf 7047028807)) (node (lf 128108541542600) (lf 8560181045397803286550) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828892453707908) (lf 3539327) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987412501) (lf 864776900563173404) (lf 64324987412501) (lf 64324987412501)) (node (lf 1504262754050588742) (lf 1130511269750145062) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16577880243) (lf 9076590809066900946982) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268885140) (lf 878307490923020316) (lf 10268885140) (lf 10268885140)) (node (lf 106115288719513) (lf 1008901980485435432) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510256201) (lf 1098986071620747332) (lf 6510256201) (lf 6510256201)) (node (lf 2056427) (lf 1153055658179723332) (lf 2056427) (lf 2056427))) (node (node (lf 1035927981061849222) (lf 963880284506996808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575599) (lf 8265096220299510841420) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 6493992581253686394892) (lf 1892581) (lf 1892581)) (lf 3277079))) (node (node (node (lf 122887) (lf 3359067) (lf 122887) (lf 122887)) (node (lf 97318524510375) (lf 100067638165556) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035269) (lf 1130493676490096662) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639757) (lf 1153012775078117412) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161191059) (lf 13087703092) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 918828892184739884) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 140754334040102) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 8707908129171172032550) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282651873428) (lf 100066497314856) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 963880277192015912) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 1107994370387132486) (lf 1826971) (lf 1826971)) (node (lf 1720444884832141374) (lf 9076861048134287851600) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 57728185999397) (lf 1144037461594194016) (lf 57728185999397) (lf 57728185999397)) (node (lf 869299194305118384) (lf 828747552983023628) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 6125057700878335901710) (lf 7315726437) (lf 7315726437)) (lf 3309861))) (node (node (node (lf 145138219270148) (lf 3342697) (lf 145138219270148) (lf 145138219270148)) (node (lf 8781505959783715618958) (lf 139650191573046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 1107970730551590934) (lf 44535388872717) (lf 44535388872717)) (node (lf 909359) (lf 9002839860469435924516) (lf 909359) (lf 909359))) (node (node (lf 99516339658901) (lf 14362001443) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 954875281389813836) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319253) (lf 1130537658700693552) (lf 134704470319253) (lf 134704470319253)) (node (lf 17114783959) (lf 8560226095687728234544) (lf 17114783959) (lf 17114783959))) (node (node (lf 1368227) (lf 918828892922937388) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 7822320301741961707564) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 1130533264412213352) (lf 8389369885) (lf 8389369885)) (lf 17249050849)) (node (node (lf 8633859947400709554314) (lf 16912679036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926090784102505085681668) (lf 140747891376140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 9076861011850404134926) (lf 15906676901) (lf 15906676901)) (lf 3522863)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 13422362664) (lf 97318390243469) (lf 97318390243469)) (node (lf 127007083520135) (lf 140747891392526) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577847527) (lf 7305658333195195957270) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 3391869) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 1130534359360454692) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385143260479536) (lf 9076843009546522525732) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 118207768879251) (lf 105563317362752) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 9298113862040845713436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 140754334187576) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153056760913526968) (lf 8560181070686570725444) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 56628003282983) (lf 1135007172595253302) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564735) (lf 7822338327135587500096) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 1108016360619688046) (lf 140752589668572) (lf 140752589668572)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3539277) (lf 4630618117) (lf 4630618117)) (node (lf 26941189316623) (lf 138550008840236) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874309) (lf 1044920335634071572) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 8707908120375079010326) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597698182) (lf 10940022812) (lf 9597698182) (lf 9597698182)) (node (lf 64324987297813) (lf 98966247473192) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 1130517866820010022) (lf 5436448841) (lf 5436448841)) (node (lf 68727329415221) (lf 8560118003799113007142) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12349284500) (lf 1008895937198424092) (lf 12349284500) (lf 12349284500)) (node (lf 12953526453) (lf 918833285130780712) (lf 12953526453) (lf 12953526453)) (node (lf 189122443116616) (lf 140750642962500) (lf 189122443116616) (lf 189122443116616)) (node (lf 14020088513050675216444) (lf 8781695123058330501190) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2751782949) (lf 1135019264605519939) (lf 2751782949) (lf 2751782949)) (node (lf 17114325167) (lf 85221547401228) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 8707655913298387664908) (lf 1876131) (lf 1876131)) (lf 3522845))) (node (node (node (lf 2617368583) (lf 3539291) (lf 2617368583) (lf 2617368583)) (node (lf 105015240155279) (lf 116560312827956) (lf 105015240155279) (lf 105015240155279)) (node (lf 127556839325892) (lf 1130504671606538262) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127590573) (lf 7674638258362913259556) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 954858788715397166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 1130511270421233712) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 9076861025044543668262) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 4228046863) (lf 112163272884264) (lf 4228046863) (lf 4228046863)) (node (lf 1564843) (lf 1135019264605519912) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 1044949473161969744) (lf 2056395) (lf 2056395)) (node (lf 141304358887615) (lf 9003083094431732973676) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7046832169) (lf 10470227996) (lf 7046832169) (lf 7046832169)) (node (lf 1153027620231119024) (lf 1130512367516958732) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852630117) (lf 6494001589552452780046) (lf 7852630117) (lf 7852630117)) (lf 3260711))) (node (node (node (lf 145140367032326) (lf 3457393) (lf 145140367032326) (lf 145140367032326)) (node (lf 35737416622125) (lf 117660629778496) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 1130494776941264932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017663206) (lf 8707745998485074772004) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117110136316053) (lf 15033720928) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730988573316399126) (lf 864776894657396764) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653364932) (lf 140754334122032) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 8781695110963702595632) (lf 16577650871) (lf 16577650871))) (node (node (lf 29140078370853) (lf 1008913530458210348) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074909) (lf 9371765740242601426990) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 1130537662458789992) (lf 15101304989) (lf 15101304989)) (lf 1157564759124213952)) (node (node (lf 26941055082509) (lf 95667980976156) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840344261) (lf 738675560569667598) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 9002686729286012026900) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3309881) (lf 155653) (lf 155653)) (node (lf 90671650296583557193433100) (lf 112160655638556) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747289221) (lf 1130511268139532302) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 9076689878363098628116) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 35737416605737) (lf 116561655005256) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724082885) (lf 882795697320525860) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976937) (lf 9076689887159191650340) (lf 7449976937) (lf 7449976937))) (node (node (lf 7822122132367603810436) (lf 16913031292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 7895981168451274506268) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 936849887965347896) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001717) (lf 9003083061446384140336) (lf 17249001717) (lf 17249001717))) (node (node (lf 88255274414891845003001860) (lf 819750800632234030) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 9371909855430677545006) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 1071986464089030764) (lf 14832738461) (lf 14832738461)) (lf 3227907))) (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 16912449576) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466154191170060422) (lf 1130494775867523092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 9076590800270807924758) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 139652339056726) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 140748495478820) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 1153052357497307172) (lf 1990771) (lf 1990771))) (node (node (lf 963853893275631750) (lf 138548666662979) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737953542185) (lf 954857684640038952) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951382) (lf 1130517868833275972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1024123) (lf 8707800059272789360708) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120685952352403462) (lf 963875879145463872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 9298167925027583557696) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 1130538762775740532) (lf 942181) (lf 942181)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 34637770711055) (lf 109962840309806) (lf 34637770711055) (lf 34637770711055)) (node (lf 7047094345) (lf 1130534358286712852) (lf 7047094345) (lf 7047094345)) (node (lf 8389501035) (lf 6789149506826970382372) (lf 8389501035) (lf 8389501035))) (node (node (lf 1204243) (lf 11544059948) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 116558433779752) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 1071947981182058534) (lf 5436448841) (lf 5436448841)) (node (lf 16443662549) (lf 8560172046994641551398) (lf 16443662549) (lf 16443662549))) (node (node (lf 1946329101) (lf 94568939094056) (lf 1946329101) (lf 1946329101)) (node (lf 499763) (lf 1135007169977434152) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 1130531063107223622) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 1153052359779008582) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3825541159) (lf 1135023662652096579) (lf 3825541159) (lf 3825541159)) (node (lf 106115691389105) (lf 698139315498287116) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990891) (lf 8707908114877520871436) (lf 1990891) (lf 1990891)) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3260771) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746023) (lf 105565330604086) (lf 131404458746023) (lf 131404458746023)) (node (lf 876619) (lf 936833944711200790) (lf 876619) (lf 876619)) (node (lf 1067481769849749676) (lf 9076590807967389319204) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182981059645083369476) (lf 13690830883) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424645268) (lf 1144013271600185396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933445) (lf 1044931880975925296) (lf 5704933445) (lf 5704933445)) (node (lf 69826975031351) (lf 8560118009296671146032) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6510092317) (lf 139648916504616) (lf 6510092317) (lf 6510092317)) (node (lf 2056371) (lf 7822230229749414133804) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 1130534362313244752) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 1153056760375722092) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3154468875) (lf 12215058486) (lf 3154468875) (lf 3154468875)) (node (lf 680003) (lf 1062934733606715404) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1153018271159943182) (lf 6778560549) (lf 6778560549)) (lf 3440941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307602444) (lf 138548935098396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670170696942895236) (lf 1130531059349127182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 6125057705276382412822) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3277175) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681343016) (lf 139651399532616) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510062301381) (lf 936838892849070116) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449944113) (lf 8781587017975575740452) (lf 7449944113) (lf 7449944113))) (node (node (lf 7822230220957885309060) (lf 89620667891740) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642742935) (lf 7822284264148849655836) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839052823) (lf 1062950677531951160) (lf 5839052823) (lf 5839052823)) (node (lf 17249001657) (lf 1153030368606601272) (lf 17249001657) (lf 17249001657))) (node (node (lf 1026919682631049378) (lf 819754099167117364) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12685058221) (lf 7527136372163099492404) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1108015261108060268) (lf 17114587351) (lf 17114587351)) (lf 3318163))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899528773) (lf 1130504671472320532) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 8707745990788493377558) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579237) (lf 85772107841564) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449747471) (lf 828753601303609382) (lf 7449747471) (lf 7449747471)) (node (lf 16443662547) (lf 7674638259462424887334) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870385950048390) (lf 774708756574732316) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 918829986595848232) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272597) (lf 1130533261996294212) (lf 6510272597) (lf 6510272597)) (node (lf 2072827) (lf 8781713136357328388164) (lf 2072827) (lf 2072827))) (node (node (lf 819750800901554310) (lf 918844280247222307) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8523341871) (lf 9298113886230101524552) (lf 8523341871) (lf 8523341871)) (node (lf 843843) (lf 140754334695542) (lf 843843) (lf 843843)) (lf 3195157))) (node (node (node (lf 13221798021) (lf 3277145) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 123156980039726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455614661) (lf 140747891441684) (lf 114912455614661) (lf 114912455614661)) (node (lf 8389500973) (lf 8560036937906308562980) (lf 8389500973) (lf 8389500973))) (node (node (lf 10109185075051545919507) (lf 13087653934) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 103916265447589) (lf 139648178307112) (lf 103916265447589) (lf 103916265447589)) (node (lf 15034097868) (lf 1107976778201088038) (lf 15034097868) (lf 15034097868)) (node (lf 16980549845) (lf 8781541983078813581350) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719730837) (lf 107214061027368) (lf 121508719730837) (lf 121508719730837)) (node (lf 11585104751533025017898) (lf 1144019866924613672) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827027) (lf 1130534361642156102) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 8781695128555888640080) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3288670245) (lf 1144031961552699427) (lf 3288670245) (lf 3288670245)) (node (lf 141300197728441) (lf 747682759690207244) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990819) (lf 9076870017950147264524) (lf 1990819) (lf 1990819)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 1130533258909286422) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8560118002699601379364) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 14228414548) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508519) (lf 1008911879848591424) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 1071953478740197424) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 8560172052492199690288) (lf 16577880279) (lf 16577880279))) (node (node (lf 352291) (lf 819749701120606252) (lf 352291) (lf 352291)) (node (lf 9224227824150015983770) (lf 8265006130714777223212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 140751448268880) (lf 6241820701) (lf 6241820701)) (lf 17249067233)) (node (node (lf 15772000427) (lf 14228324436) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 1098963530625744908) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 8781587005880947834894) (lf 15638241445) (lf 15638241445)) (lf 3408175)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 12080021544) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821732469624815622) (lf 1130534357884059662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 8560027923010472411158) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797112474035109892) (lf 3187075) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 105564995961004) (lf 138552156323916) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306155323533) (lf 1062939682415673380) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315529777) (lf 8707908128071660404772) (lf 7315529777) (lf 7315529777))) (node (node (lf 5838921751) (lf 98966986489908) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 7527172387765978988572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1130537659237564472) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443580601) (lf 1153051259327840312) (lf 16443580601) (lf 16443580601))) (node (node (lf 1368103) (lf 1144013272338382900) (lf 1368103) (lf 1368103)) (node (lf 16980091053) (lf 9371900851529957670964) (lf 16980091053) (lf 16980091053)) (node (lf 141302345474257) (lf 140754334613612) (lf 141302345474257) (lf 141302345474257)) (lf 3482023))) (node (node (node (lf 565253) (lf 3391821) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 598087) (lf 1130512368053829652) (lf 598087) (lf 598087)) (node (lf 1925227) (lf 9002902903167637831702) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 1335448) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 963856092365504540) (lf 31339638464533) (lf 31339638464533)) (node (lf 1504262754050588686) (lf 891803996086911014) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16309182643) (lf 1153018272770555942) (lf 16309182643) (lf 16309182643))) (node (node (lf 101165338640532) (lf 900805692213452828) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526455) (lf 1135002771930857512) (lf 12953526455) (lf 12953526455)) (node (lf 189122443133012) (lf 1130537660042870852) (lf 189122443133012) (lf 189122443133012)) (node (lf 2072701) (lf 8560226107782356140102) (lf 2072701) (lf 2072701))) (node (node (lf 8486322024707295297670) (lf 1144024264971190339) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114341567) (lf 9298113888429124780108) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 7674584201973245181964) (lf 1925349) (lf 1925349)) (lf 3326231))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (node (lf 105015240155303) (lf 105565196386356) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044949476249747652) (lf 747682760361295894) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639725) (lf 6789194542823244169252) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161207443) (lf 12214255651) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 963864888458526764) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 828759098861748272) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 9003056034351061729318) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282651873420) (lf 109962102112296) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 1135017065582231592) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1130538759688732742) (lf 1728715) (lf 1728715)) (node (lf 1720444884832075838) (lf 8781713156148537688168) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 7046766629) (lf 1144052854756982908) (lf 7046766629) (lf 7046766629)) (node (lf 9445602264933595545776) (lf 882790748511567884) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852597349) (lf 6493992582353198022670) (lf 7852597349) (lf 7852597349)) (lf 3326245))) (node (node (node (lf 145140366753796) (lf 3285391) (lf 145140366753796) (lf 145140366753796)) (node (lf 8781505959233624260750) (lf 109964048269376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132727140365) (lf 140747891458070) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 1153022670682914852) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525703317) (lf 14362001475) (lf 117108525703317) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 963886878691082324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 1107982275759226928) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783927) (lf 8707800048277673082928) (lf 17114783927) (lf 17114783927))) (node (node (lf 1400995) (lf 918841537910636588) (lf 1400995) (lf 1400995)) (node (lf 4362575901) (lf 7822338316140471222316) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 1071984265065775208) (lf 15101305045) (lf 15101305045)) (lf 17249050817)) (node (node (lf 1417261) (lf 17046896766) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 140754333827084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 9076870019049658892302) (lf 16443547845) (lf 16443547845)) (lf 3244337)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 13690830888) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023044231) (lf 140754333843470) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 8560036930209727168534) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 3416479) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1098968479434702884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577299093589848621104) (lf 1153049058962374692) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 100615582834823) (lf 112160387203139) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 783720896249823272) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 891820488761327684) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753999134904) (lf 8781541999571487998020) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 56628540203047) (lf 1144014371850010678) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592311) (lf 9298077853035035983936) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 1130538762373087342) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060967) (lf 139649520484396) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436416069) (lf 1130531059751780372) (lf 5436416069) (lf 5436416069)) (node (lf 16040943819) (lf 9076843001849941131286) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667109314694) (lf 10469531676) (lf 95667109314694) (lf 95667109314694)) (node (lf 93089501971846011145191444) (lf 100065759117352) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 1044926383417786406) (lf 6510223437) (lf 6510223437)) (node (lf 68727329169461) (lf 8707691956389057855526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286299) (lf 1008913529384468508) (lf 1286299) (lf 1286299)) (node (lf 12416622745) (lf 954862082686615592) (lf 12416622745) (lf 12416622745)) (node (lf 761931) (lf 140754334285892) (lf 761931) (lf 761931)) (node (lf 14020088513050138345532) (lf 9076843028238220197958) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57727112241189) (lf 1144026463994478659) (lf 57727112241189) (lf 57727112241189)) (node (lf 1144019871287656622) (lf 90170356359204) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925351) (lf 8707691942095406694412) (lf 1925351) (lf 1925351)) (lf 3359007))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (node (lf 131404458762415) (lf 117659824472116) (lf 131404458762415) (lf 131404458762415)) (node (lf 127557309112518) (lf 882790749182656534) (lf 127557309112518) (lf 127557309112518)) (node (lf 130307497500845) (lf 8560081973902582349860) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465171) (lf 13087801408) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 963865987970154542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 891809493645049904) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 9076870032243798425638) (lf 2023543) (lf 2023543))) (node (node (lf 157234323701774) (lf 116561319460904) (lf 157234323701774) (lf 157234323701774)) (node (lf 1564827) (lf 1144026463994478632) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1130531063778312272) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106334) (lf 9076870070726705397868) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7046897705) (lf 1245224) (lf 7046897705) (lf 7046897705)) (node (lf 1153027620096901296) (lf 936833944040112140) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693637) (lf 8560036925811680657422) (lf 7315693637) (lf 7315693637)) (lf 3309863))) (node (node (node (lf 145140367032324) (lf 3482023) (lf 145140367032324) (lf 145140367032324)) (node (lf 3288719405) (lf 123158187999296) (lf 3288719405) (lf 3288719405)) (node (lf 100344237589254090412032012) (lf 792723704772952100) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144045712696983726) (lf 1153029267752779812) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339626117) (lf 15033172035) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 900805692213231644) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 882806692436803640) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310421719) (lf 1153049059767681072) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 29139809902597) (lf 1135001675037114412) (lf 29139809902597) (lf 29139809902597)) (node (lf 8389107765) (lf 7822284274044454305838) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 1108013062084804712) (lf 14832804045) (lf 14832804045)) (lf 3162371)) (node (node (lf 59926672416805) (lf 98966515908636) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713432342661) (lf 747682759824424974) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 6493992585651732906004) (lf 1892455) (lf 1892455)) (lf 3424567))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 90119) (lf 90119)) (node (lf 90673421238059478307651620) (lf 116558702215196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670172896167502018) (lf 891797947900542990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986864231) (lf 8707908119275567382548) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 3309941) (lf 13624254603) (lf 13624254603)) (node (lf 3288703017) (lf 117661166649416) (lf 3288703017) (lf 3288703017)) (node (lf 114912724082829) (lf 1130511269615927332) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976913) (lf 1153030367264423972) (lf 7449976913) (lf 7449976913))) (node (node (lf 7822230220957885309074) (lf 17046986878) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669463) (lf 8264916049926136627228) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 1130517868027969592) (lf 1761367) (lf 1761367)) (node (lf 16577896681) (lf 1153052358302613552) (lf 16577896681) (lf 16577896681))) (node (node (lf 99517413499013) (lf 1008901984982138926) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 9371954891426951331886) (lf 12953559213) (lf 12953559213)) (node (lf 16980353181) (lf 1130534364192292972) (lf 16980353181) (lf 16980353181)) (lf 3260675))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 17046683688) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575395639430) (lf 792718756500865044) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 7305739397988488773654) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308953267) (lf 138553498501216) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 140754334023716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 6789194543922755797030) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386017198226) (lf 139648916717694) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1405154423445291048) (lf 1135001672419213352) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1108003719927611542) (lf 1044942876092203076) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040507) (lf 8707908145663846449220) (lf 1040507) (lf 1040507))) (node (node (lf 100617059360903) (lf 1008913531800387648) (lf 100617059360903) (lf 100617059360903)) (node (lf 516151) (lf 9372081002112122585152) (lf 516151) (lf 516151)) (node (lf 827459) (lf 140753864188020) (lf 827459) (lf 827459)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 112161863598126) (lf 61026049777679) (lf 61026049777679)) (node (lf 663625) (lf 1098963531162615828) (lf 663625) (lf 663625)) (node (lf 8389501029) (lf 7231871364596804927524) (lf 8389501029) (lf 8389501029))) (node (node (lf 1543675923) (lf 11543273516) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 117657945423912) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 1130534359494672422) (lf 6510223437) (lf 6510223437)) (node (lf 16443662517) (lf 8707745999584586399782) (lf 16443662517) (lf 16443662517))) (node (node (lf 33537050976269) (lf 107213926793256) (lf 33537050976269) (lf 33537050976269)) (node (lf 499755) (lf 1144014369366392872) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 1062958374113345606) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 9076897071433748742214) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57728185999399) (lf 1144030862041055299) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197744825) (lf 1130484879725854732) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 8781713105571002810380) (lf 1925315) (lf 1925315)) (lf 3211553))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 109963377180726) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 1044920335768289302) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930401964) (lf 1153018272636338212) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10182981059645553156100) (lf 13691543628) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1499191) (lf 954863186761908278) (lf 1499191) (lf 1499191)) (node (lf 7852433477) (lf 1130531061630828592) (lf 7852433477) (lf 7852433477)) (node (lf 13798732086116386390102) (lf 8707691961886615994416) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 158336117375004) (lf 783720904101576748) (lf 158336117375004) (lf 158336117375004)) (node (lf 1400987) (lf 7896017206044386557996) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 1098992668690514000) (lf 8389402717) (lf 8389402717)) (lf 17249067261)) (node (node (lf 7181033515) (lf 12886147136) (lf 7181033515) (lf 7181033515)) (node (lf 1614019) (lf 1130533258238197772) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 8781532962685419290638) (lf 15906709733) (lf 15906709733)) (lf 3457325)))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 139648446742556) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670172895966150788) (lf 1062934733740933134) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 6493992586751244533782) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888523) (lf 3309943) (lf 24740957888523) (lf 24740957888523)) (node (lf 106114751783085) (lf 116561923440716) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323589) (lf 1130517866685792292) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449747505) (lf 9002947946860493013028) (lf 7449747505) (lf 7449747505))) (node (node (lf 1237015) (lf 10939990056) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 7896071240443822080028) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 1130533261190987832) (lf 7986667543) (lf 7986667543)) (node (lf 16577798329) (lf 8707800052675719594040) (lf 16577798329) (lf 16577798329))) (node (node (lf 1026915284114751620) (lf 900818892459933748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12685058205) (lf 9298023803242437673012) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 1108015258960576620) (lf 1843297) (lf 1843297)) (lf 3326211))) (node (node (node (lf 106501) (lf 3293511) (lf 106501) (lf 106501)) (node (lf 8707709976289488486540) (lf 105564659515436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416071) (lf 882790749048438804) (lf 5436416071) (lf 5436416071)) (node (lf 15638257865) (lf 9076680872263355498518) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828892453707914) (lf 3473791) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864371) (lf 774704908015599644) (lf 64325255864371) (lf 64325255864371)) (node (lf 5033746447) (lf 1130504672680280102) (lf 5033746447) (lf 5033746447)) (node (lf 16443662515) (lf 8560081975002093977638) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462613) (lf 878296495806578716) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 954858784151683112) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839167561) (lf 1071964473856475204) (lf 5839167561) (lf 5839167561)) (node (lf 2089211) (lf 9003074065242245660740) (lf 2089211) (lf 2089211))) (node (node (lf 1035927981531652258) (lf 918844288233209928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1040447) (lf 9371900862525073948744) (lf 1040447) (lf 1040447)) (node (lf 843811) (lf 8559955859918876213260) (lf 843811) (lf 843811)) (lf 3277077))) (node (node (node (lf 882795696851353733) (lf 3293529) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 91277957943850287122137102) (lf 138550143057966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595147973) (lf 140754333892628) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315497005) (lf 8707610890496253411364) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 12080930868) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 810742501127651372) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034097864) (lf 1130538757541249062) (lf 15034097864) (lf 15034097864)) (node (lf 16980549813) (lf 9076689888258703278118) (lf 16980549813) (lf 16980549813))) (node (node (lf 846763051944411276) (lf 98966985670696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 918844280247222312) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1098987171132375110) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 9076843033735778336848) (lf 2089087) (lf 2089087))) (node (node (lf 57727649128485) (lf 1144031961552699459) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197728433) (lf 792718755963994124) (lf 141300197728433) (lf 141300197728433)) (node (lf 8929278100447367282850) (lf 7305586271203111387150) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227941))) (node (node (node (lf 891803995751956615) (lf 3260777) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 8781442908838841073806) (lf 123157516910646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388921869) (lf 1071941933532561430) (lf 44535388921869) (lf 44535388921869)) (node (lf 1040495) (lf 8707691955289546227748) (lf 1040495) (lf 1040495))) (node (node (lf 117108525670547) (lf 14227767363) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 954873082366558280) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319301) (lf 1130534360165761072) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 8560181059691454447664) (lf 16577880247) (lf 16577880247))) (node (node (lf 417827) (lf 864785697394393132) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 9371810775139363586092) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 140754334384208) (lf 8389369933) (lf 8389369933)) (lf 17249067201)) (node (node (lf 11745452171) (lf 14362542166) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 1130537656284774412) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 8707908115977032499214) (lf 16443613413) (lf 16443613413)) (lf 3457327)))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 12214255656) (lf 130303739125901) (lf 130303739125901)) (node (lf 127008023060679) (lf 1098963530759962638) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 9076536757075279380502) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12886352046) (lf 139651667968076) (lf 12886352046) (lf 12886352046)) (node (lf 130306960629957) (lf 1130533259848810532) (lf 130306960629957) (lf 130306960629957)) (node (lf 7047094321) (lf 8781695104366632828964) (lf 7047094321) (lf 7047094321))) (node (node (lf 10256777044238822162438) (lf 100066498117686) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076626847213796245654) (lf 7822320292945868685340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 1130538758749208632) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248886969) (lf 9076870042139403075640) (lf 17248886969) (lf 17248886969))) (node (node (lf 30239724216359) (lf 900819991971561526) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091037) (lf 9371810780636921724982) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564942032) (lf 1099009161364930670) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3457357) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349391) (lf 117659287601196) (lf 26941189349391) (lf 26941189349391)) (node (lf 7047028807) (lf 936833944576983060) (lf 7047028807) (lf 7047028807)) (node (lf 7449976939) (lf 1153030366324899862) (lf 7449976939) (lf 7449976939))) (node (node (lf 385039) (lf 1245251) (lf 385039) (lf 385039)) (node (lf 64325255864357) (lf 1008892088639291420) (lf 64325255864357) (lf 64325255864357)) (node (lf 1504262754050555918) (lf 1130512369261789222) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 9224480056519836713138) (lf 7231952430489609371686) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165338640532) (lf 918820090991370268) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639129) (lf 1144009971319816232) (lf 12416639129) (lf 12416639129)) (node (lf 189121772027976) (lf 1107993270875504708) (lf 189121772027976) (lf 189121772027976)) (node (lf 14020088513050675347548) (lf 8781587036667273412678) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 26940786663461) (lf 954875276826345507) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819292335) (lf 9372081008709192351820) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 8707601870102859120652) (lf 1990885) (lf 1990885)) (lf 3391773))) (node (node (node (lf 319495) (lf 3473755) (lf 319495) (lf 319495)) (node (lf 97318524477583) (lf 109963242962996) (lf 97318524477583) (lf 97318524477583)) (node (lf 114362699792580) (lf 792718756635082774) (lf 114362699792580) (lf 114362699792580)) (node (lf 130307900154029) (lf 7231916400593078714404) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161436819) (lf 12215148598) (lf 14161436819) (lf 14161436819)) (node (lf 103915996881045) (lf 1135001674298916908) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 1130504673351368752) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461493) (lf 9076843010646034153510) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8117414155484147122316) (lf 109964249595944) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056381) (lf 1144024264971190312) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 140750777180230) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529086) (lf 9003074085033454960744) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825606697) (lf 1144052852273938499) (lf 3825606697) (lf 3825606697)) (node (lf 1153027620231151800) (lf 1130511268005314572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 7674584203072756809742) (lf 7047258181) (lf 7047258181)) (lf 3162407))) (node (node (node (lf 1188989886728814596) (lf 3375473) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 1450033) (lf 112163071557696) (lf 1450033) (lf 1450033)) (node (lf 59928820162573) (lf 140754333909014) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 7674728330355460833316) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516071190661) (lf 14362894422) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 774704900767809564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 1130538758212337712) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 8781587024572645507120) (lf 16577781975) (lf 16577781975))) (node (node (lf 1466531) (lf 963864884028997667) (lf 1466531) (lf 1466531)) (node (lf 8389140541) (lf 7896161321232462676012) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 1130534363923857512) (lf 15101305037) (lf 15101305037)) (lf 141304224555201)) (node (node (lf 26941055131685) (lf 10469310492) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115941660810297348) (lf 698139315632504846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1153052356020912142) (lf 16443547813) (lf 16443547813)) (lf 3391797)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 103915728511117) (lf 14227767336) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575462789314) (lf 698140415546802196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911015) (lf 6789194535126662774806) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 3441021) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 139652204838996) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 1130537657895387172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260282928) (lf 9003074047650059616292) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 118207768879239) (lf 116558433779779) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558581) (lf 864785690750451752) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 1130512371275055172) (lf 135804116066455) (lf 135804116066455)) (node (lf 135256306679992) (lf 9076689904751377694788) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 88858040197222780681601030) (lf 900825483422752832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592303) (lf 9371864829330008408128) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668560) (lf 140753461534830) (lf 140752589668560) (lf 140752589668560)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3408207) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060943) (lf 98967723868206) (lf 61026184060943) (lf 61026184060943)) (node (lf 7047028805) (lf 1062934734143586324) (lf 7047028805) (lf 7047028805)) (node (lf 16040943787) (lf 9076861016248450646038) (lf 16040943787) (lf 16040943787))) (node (node (lf 11678113930) (lf 13087506460) (lf 11678113930) (lf 11678113930)) (node (lf 93091568025198314593337380) (lf 105563317338152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 663629) (lf 1130531060959739942) (lf 663629) (lf 663629)) (node (lf 13724936101522781798484) (lf 8781478932684030279718) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269907) (lf 1134996726765027356) (lf 1269907) (lf 1269907)) (node (lf 12953526425) (lf 963869282075574312) (lf 12953526425) (lf 12953526425)) (node (lf 680011) (lf 936857584546742342) (lf 680011) (lf 680011)) (node (lf 114852565098911132447113276) (lf 8781713137456840015942) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31339370061863) (lf 1144026468625399884) (lf 31339370061863) (lf 31339370061863)) (node (lf 1581121) (lf 129752774959212) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 8560172032700990390284) (lf 1990887) (lf 1990887)) (lf 3408159))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221903) (lf 123157382692916) (lf 131403519221903) (lf 131403519221903)) (node (lf 127557309112516) (lf 1130511268676403222) (lf 127557309112516) (lf 127557309112516)) (node (lf 139104127393965) (lf 8707655926492527198244) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46731190509587) (lf 13423108168) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 1135002773810544686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 1130512369932877872) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260759) (lf 7231952435987167510576) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 532509) (lf 117660831105064) (lf 532509) (lf 532509)) (node (lf 2056383) (lf 1135023662652096552) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 1062963871671484496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106302) (lf 1153052362329145452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1400875) (lf 11543969836) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 1130517865075179532) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 8560081961807954444302) (lf 7315693605) (lf 7315693605)) (lf 3326247))) (node (node (node (lf 1006739467) (lf 3178869) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622121) (lf 138551351017536) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827885064449117683724) (lf 1130500274499485732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407344877742) (lf 7674737337554715590692) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136348821) (lf 15033983072) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 918820090991149084) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364884) (lf 1130511270958104632) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310421687) (lf 8781713125362212110384) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 55528894341157) (lf 1135014320024813612) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094009373) (lf 7896071250339426730030) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 1130538761970434152) (lf 16980353237) (lf 16980353237)) (lf 3187075)) (node (node (lf 59926672416781) (lf 100066027552796) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377215173) (lf 792718756098211854) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 7674584206371291693076) (lf 7449944167) (lf 7449944167)) (lf 3178809))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 90673421184014633310388236) (lf 117658213859356) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7822338331541218279556) (lf 936833944174329870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 9076861015148939018260) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 3162487) (lf 13624270987) (lf 13624270987)) (node (lf 4362477613) (lf 123158724870216) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871749) (lf 891802896575283236) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976881) (lf 8560226089090658467876) (lf 7449976881) (lf 7449976881))) (node (node (lf 7822230218758660702340) (lf 17046683715) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 7379508363183486566428) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839151175) (lf 1044936279022436408) (lf 5839151175) (lf 5839151175)) (node (lf 16577896633) (lf 1153029269094957112) (lf 16577896633) (lf 16577896633))) (node (node (lf 125906229502117) (lf 1135002774548742190) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 9372080992216517935150) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 1099008061853302892) (lf 15101321431) (lf 15101321431)) (lf 3285391))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 95669054717996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 1130500273425743892) (lf 1646665) (lf 1646665)) (node (lf 7047258153) (lf 9076626829067826954262) (lf 7047258153) (lf 7047258153))) (node (node (lf 774704907278172292) (lf 3383707) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 139653010145376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747527) (lf 792724804284579878) (lf 7449747527) (lf 7449747527)) (node (lf 7852679251) (lf 7231916401692590342182) (lf 7852679251) (lf 7852679251))) (node (node (lf 7896026202252887867526) (lf 139648178307139) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1405158271937331240) (lf 810743593928343592) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1108007568553853078) (lf 1130531062973005892) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007731) (lf 8781695121958818873412) (lf 1007731) (lf 1007731))) (node (node (lf 127005875364007) (lf 1135012667535679552) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341879) (lf 7822338331533634011208) (lf 8523341879) (lf 8523341879)) (node (lf 827427) (lf 140754334679156) (lf 827427) (lf 827427)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3178841) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 116559910174766) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7047094345) (lf 1107970730417373204) (lf 7047094345) (lf 7047094345)) (node (lf 7315693613) (lf 7305658340891777351716) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570207763) (lf 13087637548) (lf 5570207763) (lf 5570207763)) (node (lf 99517816152213) (lf 123155503644712) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 1098969578946330662) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576181) (lf 1153029267886997542) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038557708) (lf 95668450738216) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 516139) (lf 900825483422728232) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 1130533262130511942) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 1153056757825585222) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7046766631) (lf 1144030866671910996) (lf 7046766631) (lf 7046766631)) (node (lf 141300197744817) (lf 698140415009931276) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925283) (lf 9076861010750892507148) (lf 1925283) (lf 1925283)) (lf 3293473))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (node (lf 131404458745999) (lf 112162400469046) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758980235) (lf 1130531059885998102) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 7231952429390097743908) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86321931657363) (lf 13690830915) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 954868684320047168) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704818709) (lf 1062946279485440048) (lf 5704818709) (lf 5704818709)) (node (lf 13798700558169410289718) (lf 9076626843361478115376) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 303139) (lf 878297596391964716) (lf 303139) (lf 303139)) (node (lf 2056363) (lf 9297969755648862617644) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 1130537660848177232) (lf 6241820749) (lf 6241820749)) (lf 141304359002337)) (node (node (lf 11745468587) (lf 13423018056) (lf 11745468587) (lf 11745468587)) (node (lf 1630403) (lf 1071941932861472780) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8781541969884674048014) (lf 16443580645) (lf 16443580645)) (lf 3506477)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 11543085096) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 1071941932995690510) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 7305649325995941199894) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 3342711) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995961004) (lf 117661435084876) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724033677) (lf 1044925283906158628) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 9076734923155465437220) (lf 7315726417) (lf 7315726417))) (node (node (lf 3691175955) (lf 94568939978796) (lf 3691175955) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 9298023790048298139676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1071957876786708536) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985321) (lf 8707908139066776682552) (lf 17248985321) (lf 17248985321))) (node (node (lf 1026919682161262724) (lf 1008905283517022260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16980091061) (lf 7527172400960118521908) (lf 16980091061) (lf 16980091061)) (node (lf 794705) (lf 1130538762238869612) (lf 794705) (lf 794705)) (lf 3350935))) (node (node (node (lf 172037) (lf 3342663) (lf 172037) (lf 172037)) (node (lf 8707709974640019669132) (lf 109962706092076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416071) (lf 1130511268542185492) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 1153029266813255702) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 783712107270357020) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449665551) (lf 882796796832153638) (lf 7449665551) (lf 7449665551)) (node (lf 16577880275) (lf 8707655927592038826022) (lf 16577880275) (lf 16577880275))) (node (node (lf 101165338640532) (lf 864776894858919964) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639157) (lf 963865983540641832) (lf 12416639157) (lf 12416639157)) (node (lf 6510272585) (lf 1130534361507938372) (lf 6510272585) (lf 6510272585)) (node (lf 2056435) (lf 9076861041537218084932) (lf 2056435) (lf 2056435))) (node (node (lf 1035923583015338118) (lf 954873077803057187) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575607) (lf 9371909869724328706120) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 8781325796003048243212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162391))) (node (node (node (lf 1105927) (lf 3342681) (lf 1105927) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 139649654702126) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128107132035271) (lf 738675561106538518) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792233005) (lf 9002758795676143108132) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 12080144436) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 864785696656195628) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734856) (lf 140748629696550) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547861) (lf 8560226090190170095654) (lf 16443547861) (lf 16443547861))) (node (node (lf 990878240020267148) (lf 100059182333987) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 954873077803057192) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1130537660177088582) (lf 2056415) (lf 2056415)) (node (lf 1720444884832141422) (lf 8781713142954398154832) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825541157) (lf 1135030262339436640) (lf 3825541157) (lf 3825541157)) (node (lf 141300197695665) (lf 1130500272888872972) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 9076473702282449567758) (lf 1876069) (lf 1876069)) (lf 3260709))) (node (node (node (lf 4899282949) (lf 3309929) (lf 4899282949) (lf 4899282949)) (node (lf 8781505959783715651726) (lf 138550679928886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 1098963531296833558) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735087) (lf 8781478931584518651940) (lf 8523735087) (lf 8523735087))) (node (node (lf 86321931657349) (lf 14228676692) (lf 86321931657349) (lf 86321931657349)) (node (lf 30239992635415) (lf 963880281621315656) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 1098975076504469552) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 9076689893756261417008) (lf 17114783975) (lf 17114783975))) (node (node (lf 1351843) (lf 878307491996762156) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 7527172396562072010796) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 1062977065811017832) (lf 6241755165) (lf 6241755165)) (lf 141304358772929)) (node (node (lf 15772016811) (lf 15033630816) (lf 15772016811) (lf 15772016811)) (node (lf 46734412161093) (lf 1107970729880502284) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 8781713106670514438158) (lf 15906676933) (lf 15906676933)) (lf 3506479)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 103915728511141) (lf 12885426216) (lf 103915728511141) (lf 103915728511141)) (node (lf 118210990497927) (lf 1107970730014720014) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 6494001593950499291158) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121271134789636) (lf 3375485) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12886352044) (lf 117661971955796) (lf 12886352044) (lf 12886352044)) (node (lf 121509793800333) (lf 1071946881670430756) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385143260479568) (lf 9003056033251550101540) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 100615582834835) (lf 105564056256576) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 9298059818845317169180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 140749837656120) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753999134952) (lf 7674737355146901635140) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 25841275035655) (lf 1008906383028650038) (lf 25841275035655) (lf 25841275035655)) (node (lf 9298023808193998979228) (lf 7896107283534492270646) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709958095056) (lf 1130537662861443182) (lf 123709958095056) (lf 123709958095056)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3490125) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060971) (lf 123156845821996) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436416069) (lf 1130517865612050452) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 8560226081394077073430) (lf 16040960235) (lf 16040960235))) (node (node (lf 95667109314694) (lf 1597592) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864341) (lf 1134992878205894684) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 936839992360697894) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 7674674288259443916838) (lf 2007157) (lf 2007157))) (node (node (lf 12349284502) (lf 963856087935901724) (lf 12349284502) (lf 12349284502)) (node (lf 106115288703129) (lf 900818886352863272) (lf 106115288703129) (lf 106115288703129)) (node (lf 189122443133000) (lf 1130538759554515012) (lf 189122443133000) (lf 189122443133000)) (node (lf 14020088513050675347516) (lf 9076734941847163109446) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 31338833174565) (lf 1008918477656555596) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325175) (lf 9372081013107238862932) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 8560036924712169029644) (lf 1876163) (lf 1876163)) (lf 3490077))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 131403519221927) (lf 112162266251316) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747652) (lf 1130500273559961622) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590605) (lf 7305703376888051138596) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1144008873553674284) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 882802294390292528) (lf 16309199059) (lf 16309199059)) (node (lf 139104664330421) (lf 1153049059096592422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 188431) (lf 112155286634531) (lf 188431) (lf 188431)) (node (lf 1564851) (lf 954875276826345512) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 140754334302278) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 9076861061328427384936) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57728186064937) (lf 1144052856904466556) (lf 57728186064937) (lf 57728186064937)) (node (lf 1153027620231151792) (lf 891797947766325260) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 8560027918612425900046) (lf 7047258149) (lf 7047258149)) (lf 3211559))) (node (node (node (lf 1188989886728814596) (lf 3408241) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 26941189365801) (lf 116561118134336) (lf 26941189365801) (lf 26941189365801)) (node (lf 59928551661581) (lf 747687708499165220) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 8560172045895129923620) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108257235077) (lf 15033172003) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 783712100156768284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 140749300785200) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 8707908134668730171440) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351717) (lf 1008900885470511148) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 7084369475098456277038) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 1099005862830047336) (lf 16980386013) (lf 16980386013)) (lf 17248821441)) (node (node (lf 24741897609229) (lf 94568469331996) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747322053) (lf 698140415144149006) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 8707538824106122330132) (lf 15369543845) (lf 15369543845)) (lf 3424565)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 130304812916909) (lf 14362001448) (lf 130304812916909) (lf 130304812916909)) (node (lf 963880284776317062) (lf 738675560972320788) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781959) (lf 7305703369191469744150) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 1107975678689460260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385142991847472) (lf 9076861023945032040484) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 118209782161559) (lf 117657945423939) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813353) (lf 900814488306286632) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951430) (lf 936856485035114564) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999036600) (lf 1153030369411907652) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 88859811084653856798556166) (lf 918839882200670272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 532543) (lf 9371900858127027437632) (lf 532543) (lf 532543)) (node (lf 140752589652176) (lf 140754334629998) (lf 140752589652176) (lf 140752589652176)) (lf 3260681))) (node (node (node (lf 4630814725) (lf 3457359) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 100067235512366) (lf 25841409253391) (lf 25841409253391)) (node (lf 598085) (lf 1130533258775068692) (lf 598085) (lf 598085)) (node (lf 9224444023324234301610) (lf 9076897045045469675542) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11678113926) (lf 1335336) (lf 11678113926) (lf 11678113926)) (node (lf 93091568025198314593337364) (lf 109961363914792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 663625) (lf 1062940781927301158) (lf 663625) (lf 663625)) (node (lf 13724904574675183108148) (lf 9002839861568947552294) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269899) (lf 1134992876326379548) (lf 1269899) (lf 1269899)) (node (lf 864792845495992472) (lf 900819985864507432) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1558312547454173258) (lf 1130517868967493702) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 141304224719085) (lf 9076861042636729712710) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3288670247) (lf 963886874261880867) (lf 3288670247) (lf 3288670247)) (node (lf 4362543153) (lf 130852286586990) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 9076689873965052117004) (lf 1892547) (lf 1892547)) (lf 3473695))) (node (node (node (lf 4765048839) (lf 3162467) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 138550545711156) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 891797948437413910) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598604) (lf 8781442902787499622436) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 29139004465157) (lf 13422362691) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 864790094702706740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 936845489918836784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975260727) (lf 7305739412282139934768) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 794653) (lf 123156241842216) (lf 794653) (lf 794653)) (node (lf 1466539) (lf 1144031961552699432) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 1130533262801600592) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 9076897092324469669996) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3154485291) (lf 11678187566) (lf 3154485291) (lf 3154485291)) (node (lf 581699) (lf 1044920335097200652) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 8707655914397899292686) (lf 7852564549) (lf 7852564549)) (lf 3375405))) (node (node (node (lf 5033517067) (lf 3195253) (lf 5033517067) (lf 5033517067)) (node (lf 3288719401) (lf 139650862661696) (lf 3288719401) (lf 3288719401)) (node (lf 100344827939109294114947084) (lf 828752501791981604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654017663150) (lf 8560181053094384680996) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 117110136283269) (lf 16912769148) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 7084324429206577840156) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098995421161226388) (lf 891813891691561016) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310192311) (lf 9076861030542101807152) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88253503491431971867082756) (lf 1144008874291871788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107757) (lf 8265006131814288850990) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 140753058881640) (lf 14832803997) (lf 14832803997)) (lf 3195139)) (node (node (lf 33538124849165) (lf 105563585773596) (lf 33538124849165) (lf 33538124849165)) (node (lf 117111478853765) (lf 828747553117241358) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 8781442893991406600212) (lf 7986815079) (lf 7986815079)) (lf 3211577))))))
set_option maxRecDepth 524288 in
private def p36334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8e37886f302490b7e171834f05bd437e2b990dd8b0e165a7ecc06b1fb12e36079857f09f92d862638668825304a45c6837f16c104a61ba836f06e22d9a092c12900320492279c6f309e5436e0b780430311436606681008cd315cc2cb46658cd216cc33250d7913e1f9643d87e4a1ab180431550d39d221c0c74650d183be092a867c5f703214336277855ca1971c943369052a1930ed418750c7819a048a862c5ef093219a27c2c24b0e4a3e1285ec80f10e11f8685e87e0a18717bc7e3418182ce00dc1008180a18303f416e50bf810202da77ac08101553bce7798ef50d063bc283fc34b20fe225a85ec89b115142ee31081b2a1731ddc2ce44818762120285bc0bb03d20204117459f87ca15cc2ba840c8b3b167c2a0859ca16b22c4406c34b10322032859c8ab0ff722443fd40ed87ca17dc81180ed0819054e09d81528eb31d641d8867aa163020405450af827e04ec05450ad905221fe44a887ea157020405c50a98eae19e2853c17303d200a2852c2eb0341428e1d883d0a143006c2e6509f851a420284ec3df00be104a441c8731105426e14e836aa1330d4c1b28226a12f05c430e85cca12b015402b8ec8a1270684848c6810f31423e03a87cb8f96222644a879a8fe722243f9508d8d0221a2845c0752113209c843c8930f3142160f382689ef31c8c7bc50838b9a1cbc357855ca10327d40ae8a16a0ff229c402507d873a0f0283dc3750e6d41e62b28734a0ef0f741f950759126209a839c5490ab61272838c2eb167d41be0b381808e6f1c8c39b506d828627d2835c15d13c91cd63918734a0d327b408989e2a0cf1c8c1bd87368d571cbc355443987ba175421c83f2842308441b546ab8d561572832c2b30bae00ec0c150638baa10f43155061864a1f5444987fca0bf033408140b188c2158c23d40ad815a003c058505d8af60fdc24e505b8e5a162c37f875ea0b30ecc39686e90eda1d7a82bc37f0c9e1cea828c58920a112060f3828d04dd11f623e853b09014156395857d0d961d2a829c56d0c923de2828c72d0ede1d261d9876087b716043a4410b8e561d1c3a486a90bda1732082c1050022042a1ecc3db069a0f62827c049080d1e0600f801901711dfe00587810efd413631d8468890b021424280aaa09301a4824504b8e5a1ba43af854b0d693eb61468faca0930f9c28e861f0849411e1dc8762a08b17a420250438bd618c2820c535207f403c3cf503d8bae060281dc171060206c2279c3b70eb913b627684f30ab940e630b81b0a06f05c430b81ae8f0f1384205477d8ffa20043be8787110e21b481ac6e70b4618aa819c57b094140c6369871ca05f0f9c2278615084540b614e8310a05701240835029809213dc08347ffa02e1ffa425c787109614d2813c0cd024d1d8e3968762a04b21cc400502387ca05bc0258028a04313542ae501f89c214d280ec44d15d93f3e2f784950819221600380011f9d1eae44a87aa8f171e2c4424c139826303c2ae501b8bee012c204501990b6208a7e7c0e31f9e14d280bc8950f9540562828534a027113c576c61520111f4e2738aec8f1f1e3c3e94089827e0222808c25304a20daa807c8731095403604380b8a0170f9c20f500987ce1082803c61b200b188c135500187ce40027c1c01f02551efe3c987be907f3e0c41f50038c6e19e2800c62308413ffe31081b09ffb05c40d94ffb819a04827fcc4c70b2d3dae2bc8f6a9fef0e440a84ff581d603dc01441518afe05427f9c57b09f53fc630f8fef87ce10927f6c3e70c4610927ebc13b1fad3fae0b8862303653fa62ba84c70939207e40f87a791121e9a7f3c38907ad3f962bf80f30a053f5609d8fd49077229c41d4fe390421eb643987ac9fc315d424e4fcf9f9e1eaa7efc80306513f7639587489fb7225440e4fd98c4606c2421c8a710851e4e3c9883e908b226c3f047918f2221127e4c13b1f913f5e2c18fd5870e054a7e9c82310b61f427e8c81d1f9f22544244f6d8b063db27b7c5af1ede206a7e4c5851f911d76396875c9f9b207444a886a9f9704fc05c4fc9872a054a7e3c6370cc13f16452869c9f871fdc448889c9f83186433c4fbf83ce09aa7dec5bd0b8619e27ddc5b10b6619e27dcc66d0e9e3ede34f88a5914a229c43a4fb58e4a19b47d9cf970c96227c7d8c69d10f31e4c43c4f9786fa3e5a7d7cf75112d1d3e392866d0e9d3eb61c283d09f570d7c1394fa982e605d41b54fa783ce08b27d2c35104e53e8e233855c9f171c8c7c54fa182620b1409b4f9f80c202e27c6c39b1f191ed644d87b49f3b3e441e047f591361fd27cdc3e907d6157243bc8e111ba00a2350c8770d413e6632582089f2f15c4325873a9f2b0a747c9c1e707160daa7c8c89910253e3e1c680f11ed13e3614d82f69f1715c439c4f898be6102a7c3c7c90d03224c3ea467f8cfe16ec34040bd817a005c05f481791620f043cbc797102d1fc63cb87f08ea71c943a9485f8efa217c2d74f859efe1d4a7c1c87b11593e0608d81369eff22b43f6c87b0fd91fa645387e89efb03340144f7b89aa13f27bcc69d0e7621de43b8899913622623ddc8a70f753dde45787c190ba1f027bac8a711493dce1c183d09ee30e2c1144f6f9126217a7b6c13b014a3dae1c881528f2b1e543db4151827603cc0a84f69827605427b3c46509353d9631f83650ab9) (ReplayFast.packedGroup 6 0x46960358424a34701540298e491c2246861808fd8a33f180c88f519d80ca3fba8cdc5d321a9452e310914aa3330764000519781861a443458e891d223a2c854c637215146562f691858c6e1cfc32f50bda17a1e8a8c1c0c3086a07648add15b104d3a1e444807681873a1c8c286150186109c21f9182a327424403845138a32144a8c8c615231f109c804518d80ca42aa8c5c3e700d2147421151898af613f28b8c1c300aa18348b8442187ce01ac21051878c2218c28c1d1831ce9461673e84330185460e2f48630a303177c27586bea2fb070c175906100f5201600f80c09003229c402834a8c17182c40051398f62182e439879e81873a1c061804f0c1601ac0348e491c2245f438687131d1e3a34178860d0a1a1a94373888b111e21cc407879f0f6644e28bec06b1c9205a40348e11009e39a40e182e922fa019405a8dd4a2ff05a411c917d800242440ce517b818a450e273803d01c5182e74380c32286182a8b7c4e90a6944a631e867ca23f05a40df91288c1739a473e804f22de182c72481c3221a384473e860f07be013c00087a30f42203c42d882f0fb6104c897850505ca0492886c50b2219182e73480671c2239f4305911ea2f3179403c516f9cd239f409b80671c92070c8b751778b8619f2886c3df03864432305c2ed0c154436307910d22eb0ba4897481d87ba20728b9c1711fb145c603d86a510c31b9c43087dca0731be418a450382e240e227fc4ff0a86140a40ec4e7007a14d4424884d112a216c40e888d07ea168c373516fa23e458602f9160a2db1ecc407884ea2d71be4292440b87ca102a886d10d082545a62bf814ea2cf16cc33e516586be09a28b1c35104d11ebe44987ae9b670ba40d042cd87ca01146d942c5859a0b141b55161a23a443403dc16900f5451e17582e9228e3a3a8acc81d09ce225442485389edf18d47b75145818a0452899c255206d44862df85c10051446e1ef82f10a1e44bc886d10d1059424e1f385e5008a11346d9c4990811125e24b84890ab9144e289855c81873a1c0619093223636cc744511ba126176474687131cd2070c724861722b244cc73e50938b4e168488d8e8f224239248a2805505d6424a8afc7d522b7224c3cc8000a24344848ad8e7ca2bb047c09b515b8c2e173c318844d1d2239d438785df1d19454e243855ca2a318dc8a7c679229b1ba42e6512380ae4472061ce870186448a8a0c44d0c61030e0618db39b664512305c60b229936ce2f281c303aa392472c81710c2e06bc12a86311baa01448998e7d089a453c73a4861901e223a3a0c89510c216ba108c65f0cc61d04108482382e206c2061c0c322a51af601984e50a4e1af43c5c78b1045221e4498886818745446d98e8f0c2a0f9c7448171036206bc17283b522b239a481d82fb1c2214340619140a2b318540b881af03aa396412a8dd500a2453c80e8e74a29f00cc039879b112a2074293914e9b6718541f3870d1cd2070c724817103620fce37c84248187014c6468c8b07ba00cc039879b0f322254449881d0f5e149c1f983f5022a3a3423b84e109ce030c6d98dfd00820b4c0148109010605241b551578a4e45564448072a2a339f48a8861722a739240e19144a2a34514899c1c303aa392472c8171226606ba8a6c05707be142c20988271056224c43987990f6244e603980030229448e7439139229a448a8a7ce8d0e1e3a428a6c0010f36225440e86150bca18c42268e7500663a441ee83f509ca1c3c74650a582d2015403dc60d214901e631b8662800301e4000807aa2970c0c0d851498c6e19f2813c12d204d44ee1df8326a2733a1c891913b1c92451402a861507ce01e43cd87a1112a216c40e87db22920ba41758e111d1e147489c514982d20684306911ea28f1474708513ba276451673491438e2a3a4289dc1711d1244ec7ec513f83de0daa89dc1710c2a0f9c172913b1c220c1c185913f228339d42268420a27f00cc89f807b1113222440e513f991a322c1ee803307ea0fcc273807b09c211dc6fe87a11b66033442d8041100600a4192808305520dac89ec149021144ee172805300f21e6c3d187a1112a203c42d881d109e200c193913b1d1e14340b08536a27718541f386f922731c142118e8d089a39d489bc0330a4d44d60b4860d05e20682891d1231d0d44ce88c825522633a2c2578dd4a25f05a430781a0a25b185c81d512b82d20ba4849d09300f144a611c819ea24f08cc0605125866a2b12891ce7d2243015c03c87a3101e20bc88e911fa2363a3a88ec3df0c161424209511b8e123a4288cc257206d445e708911582ae3752889c25d01794446437862aa21f0874107836aa21b216c3ed510b8ba218aa884d07510d1441e11d819e8a4f0f742ef84e507e91496292854b0a4d44160359000a207135429151018d5217cc2e650ff89ce0fd287ec44921f93e261f28f88a1fb221c3d785ff0a1a1b9c2d1862b10de216c3d090fb80a604540018076a1f30bc487250f7806200b46d94aef8a162bba287c60b0a1e104a87ad0d500ae43ce43790f180ee0c5e42d87a0862b0c541ab8316a0cb059c83250e582d24392313c88d0fb605a42d186270dca067c3a690ef846619fa876c011001a0482875c00d024543a60b481c3033e439e8488076a1cb180c02d81a0883b0f9c20e50e390e61ec2870c0650841)) (q (ReplayFast.packedGroup 6 0x168c3724dd58b16411a646c3bd0651322e282812495df1864447c6370b9921c601e90631f9a14723eac1c500f61ec6846862a8efb003c05d462782e20c347ff44258efe20a2061c0c30c4e076c734842500ae468c73e44258186189c0e38e4902e2076c73484251cb21df48d0806b0c46384443881ae8f4345b408a477d818639f431381c71c9205c40ed8e69084a39643be90871c211df60618627038e39243ea80c31cfa18041ef84350f421414209882b10e61ec431381c71c9205c42128e59111e000c3be488f818639f430083df086a1e842828413104f209c449879900e51e860618e7d0c4e071c724817103b639a42128e59210e030c31381c71c9238443d087d580c644523d9c171060618840d647a19c22030c73e84350c4e071c724817103b639a42128e590c4a116c57783350356095488b41b182e206c40d782fb20211df608a82e50ef91e1e0b8914a8c4f030c22481b38c4e392402a80c30c4e392430187d507ce1e1c3d98dfd0366384428a851b111e465c06141b38366189c72480c30c06109472c91971cea46ac315910b0ba63a247468e9121ee1e8403b47b38f0e06cc28291a50f46203c427916f21f91e863d0885b0fb643e43838e8e8c4f1f540d987870a0a3f6228ec3dd0baa43fa0d9c7870a0a109472c80c30faa1ecc027805500a601447248e111baa05c4311851d04aa3a3c0d982e50c4e203c3d180008f671f541f380c30f0e409c3d985150a3a146c74785ff232e223e73a91ab0092030c6468c8b0c56442c2e785d31d123a3427b840d1f9e454a3d9ce690faa030c3c38e110f663a3c447841700d639248a386f9167d223e3c380c31cd21f5470887b31d1e40a430f84251cb246ac44785fd0c063a2c724825703661bfc33f50299cd205c472491470df22542813ce690faa030c3c385051bfa46943d187a1101e216c3ed90270a3a3a3c03d86271c920b948b950278f0e141473480c31bfa46943d0885b0fb61f542128e591c221ecc6d991391d1e3924172817100d642ec438c25522291f5606187870a0a189473e845b07be180402b8413232e20b44138e7510b6224c43787990c56442c03b85cf1d120b3487b478781861f5486690bd1d1e17fc862812d019a1e1c03491a1204e3924172816900aa06843ee880f10e240a2862d0bd1d1e43343ea8dfd21f639f48d08e4900aa42f47478dfd018617fc3ea91a50f46203c8c14e91a18a1cfc74850fb80ae447484491a4a17b43343ea8305217a37f40968124a17b1f5486680c321f639f430f80690e0e40ec7468e490ba6180c02a862b217a469287dc02f018643d42e990faa19b38443ea90cd1c92000406186030f461e84407885b10e21f6c31590f90ba63a3c87dc7071d1943363ea80c30c4a449473e845b0a162d423fec3df235d1f560618e69219a392430187d5235a3a3a3eac0550186180c2128e5900f60bac3ee87d5101e224c43887990ffa442c03b832721f63a228d6c88f235721bc8d4c85b0f4200028cbc03321e6418a8afc6ab0aba034c26f50c58442431287dd0f7077a088414b47b38a1a1eca869c255217d43363c3903580d63fb24d8c0d10ab913d627a90cc911f030c869862a8f0f030c3128e7d08b6015c87d8e110f0e3a3c4478e49206a00023c3c0570186180488e8509105a209c4d8885b112621bc3cc88470c56418c03b85350b9e39d40158786911f39f4212888f1cb143ee73e850b21f51ece17687b30c4f17fc313515b89d60fd61ee83f4a26305a40d04db382d2180c6d950fb818618041ef805722b6104a843c30100ce1df63be81aaa06b05a406186010f461e84407885b10e21f6c0cf823322163a243388e8b0c324522447c77d00ce05c418690ba8efb095412b91308c4f21c44479034884b10943be90fb1c22030c0ec84490a0a421c73e91a31fb2392428e8e8f0002030c30181d90f461e84407885b10e218ac34586271d1543ee06181d90a0a421c73e8fd91c92468c22480010186180c0ec87a110b61f6c8d590f9232e3a3a7ecc0c3089205c47ec91a105ca457c70887b3901e1e8c3d990faa30721c431585d321f9457e447887101860b941818e8f0bfe40d23bec4250a0a421c73e80c308920764734915f1c221474747877d22e639248a391828efb030c28290871cfa39a48af8e110a3a3a3c2ff844903b20b943be51838bfe1df63be913aa2bf030c22481d900a6457c8da8e48a2bf14148438e7d018611240ec81711fb2000417280c303b21e8442d8803227544e602991a522724512843c0c308920f7c30080572306104a212c0c3089207648d690872346457c70891a11c92180c21287dd0faa203c44988710f3246946fe812d019a40a6831862b1cea174c74682d3205146860b891a0a2bf468c061844903b24494724915f084b030c30183e703b246a48d58424a24b05c47ec83031d1e143489251a5805e01da87ece8d0e223a42843d1ad1cd2421c8d88e10a10f030c22481d9236e39240b88fd9234a0b9474791b3210e43f28dbc053018611240ec91b58c0644aa8d2c61f07ce46928d9d199018546c603483e701861a2c745861b084946be2858412a35b030c312845b2359434e2e990d2a35b030c0ec8449143146ae311861b1c923a2c883c169220d46a6061806b00ca39248cf8dd4a34701548d181711c91469e0b883031fb1) (q (ReplayFast.packedGroup 6 0x16c42d982c30362404400b81ad03e20bf41b542238596088a916c143012148ae2388b4ca4530e340a65227806e07e48375225807a0acc0c1522380b60ba489852218bea063a90fc5410a4548762d89008a4370e2c7d352198232035a90bc5eb031948562a58596a42700fc2f1920f056620943c78182a423404c7a8520f89ce0fd2906c6d309fd088e1118188a4173d4479785e911251f3e3e78e3ca4131a2c7ab52078d163bfa216c50b085a104a902c5e320de3f4c1fa52038c2e17ac900c823035e063c734818ca3ff17dc0c751fd870a0f441ac822c8f071e9c3c151fb895637c28fcc5f7031947de3448f50a3eb08640c6484b8ffa142c212c84b105500d6062807d006a0f7c21287fca0db371c703814d20d947c68f88f3e801700f41ee80c5001645ea8f9c4af1e7d47c62548f508f9f055c6f840bf84aa02fa072c0e510411eb63d687ce81cb1eb40a180e4a3df479440d51ed81e20e342c18f68a3d7175c3154e49807e0fd40c184e11c9147a60ab8e3ca3cf180c0e3819e894b01540e391a4893f127c2a284a4a32f1a048f2908d003e465a8e3c03d238d4796307805f23c71a04893819e95d709945754e158a1638523fec05d0ff9478636085cca3bf1a9429386e710ae208289cc33107a108561b582150c7244e28eec46b0cbd476e1d783d2a3b31a543448e5ea3af0a7416c51d583de17328e9c5ed0e41474628686e6a39f13dc20651cd8b76197a89cc08303e1383e89c8e0e837b06f48b051cb8da613e240fc5db00fa00e40fe8095103e41da8e4c4e70a69471e27383f0a38b0edc1b551c3a01e20aa8b4d11d0a1245a28e0cfbd0e0146fe2bb8742a37b016c6d951bb87620f528acd159103146e630d8feea36f15cc27d51b58ae615728d9c70b1cc946c63818e64a35f04443bf51ad8baa18aa8d1c5750935467e8078538a3373f6c4359062a32f0b94093518b8ba618aa88bc039222d460e2ef83f4a2ff1434731517d8472067a8bac5e9081145c60af8161140229cc8b6c3871ed138562848e14a2d320ac8078536a2bf0a8c06b50e1a1c239ac72181c11ca5454e2c1814ea297168483b51478a9a165a89cc50b0a1a3a0a899d00f0b1e14da7c4c4f71f1144be2338088a25b321c644855ca2571e243ed51259fb60fc2891c47120ed447e2f28630a2370214244904c80b3016411c8603033d3a5634a868d1d29445e2388438a22b17bc204510d8c2218c43b58fbaa2033eec8c350ff8eee0f6287ec611200543ee3b5859ca1ef0b9438050f58af2053a874c54b09f943868708e5b037a392a870c1c503ae3902867c25715d718740d7400b8f5a002a55acaeb02ba2ad2866c70f07b1415e3118422a0a7185421142118bda084281ecf9b22bd02fe03080be9f6706fc8bf46bd887e1af27ccc05521d13e5e21a90f49f1b070c8954f658e46414a748c7231f651f5630187d49d1301548be48a780be4432076c04b01d9226e3988f64912b0dfc7cc489387ca3a42448c4312335222e028919e90f70bac8b8487380aa447a433c3e52201219602f911a8a1f0f7c287486380be45d242ec1672079216e3919056816312ec058473d8e461cf20bfc16702fd060e0b3818287e30f741f84859863a3e320d1c169034506760b4819c88270f7c209419f82d2067a3aac7250ea91d463928750906f1c8c7cb47398e461ce239dc7230e75206621e8e888f8720643e147b990321ee2403c85d100d203e42e88368f1b203c3c647a3901e1e8a3c4c85b0f11213642d884c905b216c41647c790b61f1a41ac87b10691fde44887f68f53226c3d4478591361e12419c89b1065202645388088197229c06547f9914e1fe242bc87311151e9644a87a48ef7224c3bd45af90ce16ba42ac8650b5d214e43185ae8a7f216429f485190aa14fa404c8510a7d201e42b853e8f53214c29f434b90120d2a3c2c8070695032e3d480ca80171e1400547838f06002a3bdc77b00151e263c4800a8f1b1e3400550c58b86198285ec13b22d142ee30d841ca11b017c89750878866448a832c3e721c1416e0b790ce830317740c0504d87d241321edc72b07b5413e0e89064a08f0f948274fad87623eb23a4c72d0e913f3e1f28fcea08b0f94822503b80ce40ea814c61720853dae09d8f6a81af04f406b46b58e5e1ad20f8c17303e11d6e396875a8ebf1cb43af47618e5a1d820d7c171035d06b60b881ac88d30fa4234414d827605320a7c13b029d055609d8154832305bc0c8418f82de063a0c5c16f031506360b7818c835705c40d5440787ca101a206c3e5081918fe398863e8e8f1cac3a347458e561d123a1c72b0e85108e1f38422854f05d415344df87d6137a0c4c16f03111d2e395874a9f170e047c5440987ca1022202c3e50809189e0338626a04f187c8c5501b80ce44b27ffc06322653fae1db905a9fb301ac7f54f9587ca406a748c48f08113a3e1af8359062121c601485bf035d1ec626a851e846310f443841a18c0605a43d881a0845708ac1a882309d1b149c7e88538901714fc1a5880b10ad147621e851c9d17187c804441f87ce141420f43f387ce0fca744c03d0a3939f630d90089ceb18dc32f42cd8bde0b32734c3b51f291ede3db834b101721744054e598c3a19e2724c2a9020d1f7640787dc9b6707146d94e118a86147a6fec46709411b9617d836a8b47) (ReplayFast.packedGroup 6 0x11fc41a8850a4ab495492bc7fd1c79495630b806310460b9480d9253a2763c42928c5e1244d493e8918f2ea20f1824883524b81c63bfc7ad814915861a347a84149829237c2924c5eb24630b3c0c7414981c63bfc0d88f5b2462371c0a4802b006200cc74f8f2f0bd649243cc8001084e11144498f50a4931a0492184af1db23cfc923c06b203905260a48f5aa48718244395205856a4812918cf5b005a052625584af246205247a8523181c63bfc02881b11eb612bc79f8aed00d601c476c87990c121a04439522b80d22bb2905c46b216f178c83b4ac38c2a493a248c609005a482a071c1b101c612447a890b7158617a47ad84a7248d48162f0818295873d446e38f2f093e10ec915449189222b0c79785e9246247a2561c0e31b8e00b456181b11d0e42dc0718dc7005a149c7af85e7246218c285bd0b71d3e48149218f50a40b109c0718dc7005a2b0c0d88f5b00ea1e6c7ed9123240a3cba891c5e32245490e2139242a16f492c85b92318c2a48c285bc5eb0c6242dc7a8924b2487113c918cf3f1eb6181c0718dc7005a2b0c0d880750f3212bc3408df11ffe3b64338819ea16f42dc797924b01c6371c0168ac3036211c403a879b1fb641dc2ef92239ec61c3c7af50b78bd63d6c85b91e91ea218c4902c44d094e3cfa8f4c4510c6142de92581b11eb6185479f84a71ea2114450c509f88ca18fa7c6c29d0625038e071802b006248c474f40e3958606c47ad8f8d1db21824071879900ee109c8f48f3f0c2a41943188df10bd6091474f91fb033d038e7ad860901c63c4456181b10d02488c0cf8e3d046609141488df10432087403090b69f1b038c7888f8d158606c47ad86171ffe37c484f80770f3e40942578f3f089e45cc814863105ca3a7c2f38325056a3d7a84fc617084e47a481486311e7e3a7c2e785e722e63d7c17282b503061ffe3ff8324958701540288ed91ffe37c2071cf8d03621244071802b008a010c0208f2f1d3e381c27385e3240a483c0f98825052e1e8c19e8077157e015c0a4c44f1e7d038e7c684910362052470380e3157e114479784e715861c4c27f4491a49210fc92640e38292381c01781b1067a0a5414b81f30432038c74f82531db20154928807081c70cf414b821d213e3e3424881491c0e00bc0d88295052e07cc10c820f01c63a7c71e901b1db209cc02a9251216201dc2bc8427099d427e0a48e07005e3e340d8833d052a0a5c0f98219041e3a7c0718e3d20363b641398f6900aa49448588077091e1eb621f8f2e81c7086474f81f3005e06c406287131ebe178427482b920de1eb40714149a4a6427c0d8829713b6086474f80311eda07cc0a481b102a204b471e80530e263d7c2f0906f0fa20c5c03b8427087e411c797509f8362276c921833d213e0a52921c33d052d47ee0189192a3e70c5c03851e9a3d210ac0228f2e9f1b3d447ad91f324863d6c8fd8f5b0c1206c47c651e385d22cfa7c6c445010201547888f8d000238f43cc806123c547ce8f99253879e3d8a8f9cf5b1b1e362c14b821d24a63b6430b8fff23e5494e7a89253052e086474f803103e606c402a807524a300c43cd901720de1784928525388764924926c5e91e5d490e76c8fff23f5484630480552417091403a902fa122067a0f8c4a71eb506c67ad8d8f1b1607c4006920b1eae49348178dc700863a7c0dc81cb039e3b6477f8f110c2e06c41e4821d052d40be9058f57005600349088eff037e07540e58ed91e223a7c30b901b0096011c4118e3d1e5e381c1728053018a01cc3cd87991fb61ebc08a850524863d44817850b1e7d490e25392431e7d48469058f57005600349088ed90372070c74f8f1100963cbc9088ed900aa01cc3cd8fdb0a4e49463898f5ea49f113c8325243a0263d44920c471238d48467ff8df1095e484479f520b8056003400781c703b2074c76c8eff1d3e012c0238f2f1c0e482c79f84af1be248e612a80baa417175422081d31d3e076477f81db1e22071c76c8d8f1b1648e43118df10362014410b82cb00e6062c3cd85f51fb6456e8ad8f5e83e33d6c6c78d8b03e2371c90592411d3e49347ab81c703b6076421a8ed91e223bfc9218f3ea49b490474f924b8bd649262138433248f3cfc922c6150c61490621381d303723d5c76c84331e7e01ac576523580ce480a905c02d1b1e362c91a8f3f241637c402880730f361e949208f57038e076c0ec81d31db23c4477f8e9f248701ac31181b1042e0b2c0c4524180fa490474f81b91db201ac908c4ab2421490630a802d0bd606340f9809508d648f479784711ea248fe2278630a47b1134204520ba472482c7ab523b8e2a3d8a91cc065038e076476c8eff04aa48de31181aea46b363c6c584af1be2482c7ab81c703b607640e98ed91e223bfc74f806304aa06ac0d782fb05fa16c4919c18f031a0b2c106836aa417363c6c5920b1dfe3ffc76c81b903863a7c78885eb031e063410b820d05860dac12c83c30529482e6c78d8b037e072c76c8e9f00c6480a8f4c427085e10ac90541f183e23a7c0dc8ed903963bfc0e98f571ffe37c40e78f11203647a28f9c1b11be201ac8f941f1a46a3c440f88ed9038e06fc919523583aa076c919ceff1eae48c610c921683e33d6c6c78d8b03e23bfc0ec8f57240601ac031922f9e7e088e2578df083e3088c10c818d21b6)))) (q (q (ReplayFast.packedGroup 6 0x1443cc83170d0221bc6d98e3d23ee3e5c79f51f78176186c034918f0c5547c68f88f511c923bfc7038f631e22038c76c81c3005e37c490087990d020a5411991f6a403014403851f781c63b640e18df100a247dc0cf4e499c0e3d8c78880e31db2070c0178df100a208e472480711eae1e64340917d23ef067430782e91e7e38f4227922aa3e311147b18f1101c63b640e18e07005e37c402880710f3647c47ab80bb0c223f6c2548f3f241e3cbc8a0c5e9228147c6703802f01c63b647b18f11038637c40288071062e21bc30184470c553d8e70380e31db237c4028923b1eae392477f8449094a1e6434091e704663d8c1e78294a3cb18ac89ec5cf0bae174c74f8f5f0096481a89dc5f723c939260718ed9038e00bc6f88051232601623e7c1cb0bc20ae403887cb03051086023924881c710847ab80e31e22406c3e742618bc63922071c0e31dfe075413089da9fd73cfc2928feb1c7909862108f571be2098479785e90176187431890f1889a11448f8426188423d5c6f880e31dfe014405d803304c23d7c8788f1122763a7c0e580710f363f6c21f8526a27718742f583350676208c894c00d031d43c601981d500e21e6c7ed9017240a3a7c81484270a4d098613084211eae1c4c09b426181761874033826110451ab635682a684c3038c77f84211eae406c78881d500ce37c40288d8f1b160b9413091291d3e480c01590f0a253014401890f180e21e7c812832484c30c1c18580bb0c3a363c6c590f106d6098489450f1822e0b940718eff08423d5c80d8f1103aa37c402890f11e5e00cc038879f204a406c78881d5227543c61a882a908423d5c80d8f1100ce05c46c78d8b07ca17a49308e9f056a0acc7af8e07009213dc89e8029225e1032210cdf101c63bfc05d861d03b21084000879f204a43c441182e502ae38f481d9252a27b010489e515b8bee012c90050f18842038c77f81d900021e6483a806b00ce3cfc71e90d38c021ff2826c5cf0bee17d48ad8f2e884302ec30e84209eb7011c2fa82d7031d0c9e022840685fb146c7f742fb8bae489a147c5f700961032042c0852099038e07180bb04ae18748b380bb04ae18740d7800d035a363c6c5828f1eae076c0e98f111d3e0bf417d9232851f02ec6c78d8b24763c440e78e9f031a063c10b820d053a0dac1db867e81c702ec12b861d1be2038c7ab911900d6019c0d68f3f1c7a3d6c147879f204a0c9c78883350a4a3fae2858ac4864f0b9419383bd05293d6e213842b249a18c2071c0bb0c3a37c4071828f0843109c21a84211e7d0a3e02880bf1b8e0a3c74f803100e90a3e10c8043031a17dc79781b1806601da071c0bb04ae18746c78d8b01c63a7c0d781ad001a19fc33e83b70b6618f40c6818f042e426a071c0bb0c3a175c0d88f3f00d6463c05d82570c3a175c018879b202e060c15480e31e2248147af81b11e7e3f64035879f201e02ec7f7867d0cfe14142e185b31fd614d427087650db106c618b886f086a4352071c79b202e00c442e81f30176095c30e8d8f1b1606b417e82fb0cfa0a3c31e83c906d502ee05d90d3036246aa05dcf5b0362434c0718f5701763a7c2eb90b18bfa18aa076c0ed017d107e12a8290817f00b4028807481773d6c05d8ed900aa42c43cc868101c63d5c33891e6817742c405d8e3d01c63d5c7ad80670d123d4405f841f245d02fe05d8e3d01c63d5c7ad868b017e3bfa858d0d30362000205dd0d30176371c01681b100a601dc7ad80e31eae47dc3cc90750d0243c474f805321a63d6c0718f570bfa1ff479f90b1083f4824797844b083d482618b886f1eb6038c7ab85fd0362418a20fc79f201e17dc025841f0815481e168818e883f1384869841f0a694796025840aa31b1e6483a87fca1e3038c7ab85d700a6434c05d8dc7005a4632869c0e308923d5a858c0e31eae3d6c03580651db243c46f840bb81c63d5c22480e31eae3d6c90380bb00a237c402a8ed9009e434a05dc0e31eae02ec74f85d7216246367ad85fd036203b403b511188d641da076c317222102ee05d8f3f01da46346f840eda3ca03b477f51e59eb6038c90440ed80a242c40d8807500860c5c43780eca1e309148f350b19eb6038c7ab80bb1e7e00cc79780311d3e17dc8fb82238896224a05dc0bb0056011402180411e5e3a7c70381b100ae43c40718f571eb63d8c3458eff0baa06c43e8922510ba3c440f981f1879e0a5a05dcf5b0176088a076cf5b01c63d5c2fe81b1043206342e7862a81773d6c0718f570bfa02040f88f5124aa02ec0188033005e3a7c7978e07091e42c4076806124ad02ee92a808100ae3d6c0718f570bfa06c43fe80771c7a1e6403080bb23ca3b6412a9206a4ab07c47a88057036220bc41687a310de01dc0718f57036200c4019802f1d3e3cbc70385f7091e103427b88911ebd492e2f1920e829317a4228889281c7492c79f84331eb6492c79f860700ae038c77f81b124aa3cbc2f481491db208ec253819f1ea21f6c2288317112601d40168dc6829349547978f5b24963cfc0a480e30362363c6c5806324c2497c2538f50a4c3012c901525f8bd211444498dc71dfe3a7c11581f9163d49760248f889127011444952559eb6492c79f860700ae05240718eff036200cc03a87990f3e1a0483a9025220e495476c525b87ea41dc2b384d324b3) (ReplayFast.packedGroup 6 0x363c7038065217e371c3be80ed1db2015407180d31d3e00c403a879b1fb60b9c227844d249e3d42724c77d017602440768ed900aa038c0698e9f006201d43cd90171b1e0b9c7248dc7244e0bec2f18f57089a3cba724ce070122363c03290be9c0f1df405d809101da3b6402a80e301a63a7c01880750f321a043cd90171fb6363c173823304ba479c0cf8eff1eae1684913844d20de371c79781f30102051483b8e0708d638f602080aa9b1f3cfc6c780bb012203b476c860f0efa034c74f803100aa038c059866b1b1a01d43cd8799202e1a048378183211a067c1bb829b0746077c3c287eb04f6092a6c7c0d31d3e175c7ab85e12445218e2c4875e8efb024405d842705ce10cc79f42e780ca39f2069c0bb05ce034c2138e7d1e7e10d47ab82ff8c22410a069c2ff1c0e3d6c7af80bb012203b476c805501a63cfc1738e7d0efa3d5c2e98603008e038c315886b1fb644dc79785f7031e0b3c38e477d81c61134797863d80663a1c29342ff85ce034c79f80bb0c3602447f7850501da3b6402a80e3005e0bfc797807709ce410228ec02f234a222428e42ff85ce034c79f80bb0c3602447f785051cfa03b476c805501c6112c7a891a522661e7a069c2e7017602440768ed91b1e362c3be8f570bd63924703802f10c6034c31e8e3d1f060b0c16882cb1ebe3c440c68f891ec63cbc1f290a706d60bfc19d81209f1300bc02a80e31d0d3c4601780e30122003c0258f111e5d3e0e4318e491c0e00bc3be8f570bd60b9c05d809101da3b64071818f001e012c79787131ebe3c468f78f628c7b3924703802f017602440768ed90c1e0154071863c81a7218c7248e07005e1df47ab85eb0176184404880ed1db2183c173816f00aa038c6c78d8b0022063c16182d10596034c71e863da31a01da069c027003e034c35a85cd0c7a0dac13380c090c73924703802f017602440768ed90c1e0b9c7888f990466201405d809101da3b6430780551c92381c01780e300ee1e6483a84130a0a1a0484682e510c60b9c09c81269ec713ac8c14e498efa3d5c05d82e7012203b476c805501c6011c9248863019a39243cc8f6300ed392606680bb012203b476c860f00aa038c3409075211a104c172850502551df60718f830efa381c0238f5b059e3d7c0c785d31c911df67c180bb012203b476c860f00aa038c01780770f361e64340819f04661df41688f5f0ba63e5a3bec02f1fb6413417380910efa063a7c1c0bb012203b476c860f05ce01540718f1110c63e24703802f00ee3e643cc82330d0241d4846841305ca14147c180c101213e2617380e301223d6c0668f5f0ba63e5c7b1c033005a3cbc6e38081204539262fb8f2f00663e5a6f8c11308252bae3c9885085cf02ec04880ed1db2019479f860f00aa038c0308e3d05ce3d5c21a8aeb0fb6067c11980bc95d720b43fe4863817602440768ed91c7a229c78842e7817602440768ed900ca3cfc0308e3d001a038c2f5818f05520b9c788886305d24182173c00d0bd6063c048806100ca038c19d8fea81c7024405d80ed01c63b62076c06315d5038e0e181c71e2248ec7ab409181c63b6404880ed03720b9c0238e9e9b670c5c437880b8c0618aa239d0ef033d03b60718ed901da3cbc2398df100a200cc03a831710de1fcc7ab879b1fb6149c91147f38c06418a3d6c0b513bd11ce07687ac8487043c3bf40ed8122012417380ec847f175c018860300a21e6c3cc90170d0221740c1888b23ce44c414d8377047e090c236c8010fbe0822173c09101c63b640dc81c3038e3a7c78892491ead03b60768dc708da3d5c0a48f51088a0b9a236c44905cf00040718ed91be201443cc83170d0221bc2368f570c0611241739131227a11cc788446d8f3e403c0768dc7012201246f880bb0c2217a40a48f51088a12a479f844d0816138480a841c85cf0c5c43780e31db2180c224862a81db024402480e31db237c41738f57038e180c2368f891ebe174c22480ec88db038c76c82e71eae180c6f881c7084e02fc3cc868100a244c418b886f08e611b478845a58b7a45da239c0e31db2180c0e3809100920ba471e862b019a173c2eb85d31d3e3d7c16b84f703220a3c7b6810888db038c76c8df105ce3d5c30181c7017e0c5c43791e485cf37c487885e9230e02ea0a2c02f087e483a063c0430319024670380c701220ef47b18f1101c63b640e1802f1be20144038879f204a051474f832905520adc7af828b8bea062a0a2c79f204a0acc19440c783e602441de8e071ec63c440718ed9038600bc6f8805100e21e743f980c71dfe08e414540c79c0e00bc7b18f1101c63b640e181f31be20144038879b202e05fc74f8091070a086483640919c0e3d8c78880e31db2070c0178df100a236cc2d085a51c923d44038879b0f32405c340917d033e44c477f8233047e090c173829303e602440bf8e9e8123381c01780e31db23d8c78881c31be20144038879b0f4a05a46c681f30432371c03e809501221dfc2368473028a031c4054e499b6616847038f631e22038c76c81c3005e37c40288e491dfe47c403b8f990f3608cc3d29017052607cc0bf8e9f0432371c03e922c82ff0acc0bf51f19b66173c05d84270892461c7ab4db39c0e3d8c78880e31db2070c0178df100a201c40718ed923e23d5c3018e071ec63c440e1802f1be2)) (q (ReplayFast.packedGroup 6 0xe243ba8330a58b299433692c4a6270ec4988c387261f0cf43bb83d4a61b0cf495d52c591ba279c98692c4a5db0e247ee52c5945e4c3c98088a9108a1fd444c8a43258a28041c385791db23da404592ed01b203c452a92cf14314b161d8837d106e2a241c485770eea3f743a383d5260e190435b831b14aa4b1450c530f84ea43fa986c8dd145e4c3405a92df15094c3613d83ad0b0e4c343ba9301151222a4325837f11323f1439d84b70abe165a986c5990b3a15e42bb84b714023a44544530b875a3e1296fc3ad0dc64b7a984c5790ede4bfa983c383066e0f52982c1df016a092a981c66f26030eb43a952ff8b12166297ec3b30ed20f5297dc0f102994be632484c51f894bd632692f4a5ef17c40c652f5898a4b9a3dfc3a90ce2118405a87be9ea30ea40ef867108c202d4259c24b1ea212ca979c37d1ee61aec3dc88a325654bc605a8de0a5df1dd47ee52ed8af20e1c517864b25a21dd454452eb8ada1cea974c1df08d91abe35784dea5cf09ec91652e58d621df2971c38307a94b868598754a5bf044c3aa8f779eee056a961c08b25854b7640087df04094b6e1bf856525b3192c96bc3ad253d4b561d480b50ce2118425e87bea5a70ce41ea52d18c82192c7ee8a88a59f0ddc14d831f02f20aec3f1820aa59b17c40c552cb8de61d7a964c7c10fdd3f0e7e182bca58f15cc7be52c5850a05e4102834905794b0e06c814ca58320dc95fc8971eea4af61d39262a5770e1c1ea52b9868e498a3f3c7e70f2a051a95bc5f50be21d2a95ac1df04f60822959c64f0ada1cf2958c3951fb94abe32592a0a55b16243b5859890b715b442d52ab872a05423f1c7f70fc54aa6230847ea54f161c2cd52a58ee241b2951c5ed00f14a861d09286a53f1cec940d281112d4a7606c9274a1930694864529b864641f294cc6370bda197a89cc3af227143fe19e90fea52f0dec35d8738a52b0e1483c922295f70e143b9907891bb2bec46e8a72a527047409b5291912e3dd4946528f88c22022946c3ad24c523760ae88dd14014a161919284a5130f0440892819eea498a936c54d09414936250849d22db17bc2054b07900e228246ec15d072249fc2bc89e71ed24a24078928111ba299414d831d22da493454448dd960e49fc4f383910af22374470926d1f02279a940c6b7250249f4544528585120f0293fc161150d2c1e93f8161160e2a1a934c29b24e92c1e4f3927f02ba49a4942829b25120cec583528b8f3601ca944c3910af23da40788a54a50b0cec9424f9187823e4439d5285a4fe05749428a0115120e4492652878cda3f12942c31b250245b2941c6490e6d45b65008a5507223db47fb85791ed22a0454180d90ace45b2940ca0114aa3fdc35d8a82a4ff2bec539527d87261dc42bb8746a4f71cec93ccf3f08f10bde37182f70ea342cc3a8524d8ee2493293bc46108f149d635d916c914b229434b52738af249b2938c5890ece1662937c64908f149b67b58f69008202640738028a2db0dec8b687389077225c41d84b2a4d7018c137526993ce0cd453252679eea1d4a26cc4d901ad49960dc8eaca4c719b43a95261876616241ea87070ebd2bee4f38afb1516497e1d9876d24a70e14927c33d07a93ec61d983850ed241e41eb4afb93ce0e1492792531f5a2bec13a8fb10ee641e492bca8702be280283ccfc90b0a08847ee4fb1950e0eb40af8a43151228043378f6d0ea62a0445684c50c923ec257dcfad14860f643b983ad0cde1d4c4548899150e057c92b8afb20f22a243248a80a0f30f643b98a8715120e141e883570aca41e439d86b706f6495452a4b178be2063a57dc66f162e2c4c262864915f63f1292bc15f1eda280292ac0f105b9494e19e89e6a0830e14146904085eb065417a524f93ce1ddc1d6833d070a0cc41ec8fad04ea290c50c8a650cde06543a988ad0fda02d4126524d8aee3f7432e9208a49315dc7be523b88c212ca919d147094148be07c82dca45b19bc7e25223867a0f62904c4c90b392bee13f8afaa3ef02d40ad4ffb80d23fea7e2cfc50ea5470630c91c0a3e30ebc19983d0a3df0ebc19983d4a3cb187c20e483f907e12c28c1c77707ad45de230913c8f7f1efc259516d9f860afa89ec753107e12ca899c4d509f143c63bb90f0a22b03f47b450f186720f62844cfaf0e71203e40788aea0db1b343a35061900e22ba826c6cb0e8d41061d883d69fd715e48b64f898dc61d427c1c7771ead3df62c385989ee70ddc2b3808f1ebf03840a34f578ae616623dfc7bf02b53d463f888409e7f203c4504f2f913e20d423f4f2d80924452788c3af06563dca6ddc047031136d66da81cf1b753bfe2f5818a9db315e47ea4e9f8af2054a743c06920150cc61d7833107a91b961da86e504e5392602a84330c1e01dc84484129c0f178c91347ffa40a0ad43ff4dc78bce17a479647cb8f9600026c7c0611ef9034606880289b1b183c0cf4805a11e489a3bec0cf054d07fe1198061100a04aa05dc5d700621e6c3cc90170d0221740c191e706ee077c05d40e38062423c17d40d384ca030205dc60300aa479c77f91308123038c04880b3017619ac6c680ed1db201540698e9f00621df46c7806500ea1e6c3cc90170d02381c72490bf1b8e3a1c7ab86030bae21748f39131030607fc0fb8eff85360e8c1a5c24b0fda0d2a743c0bb0122) (q (ReplayFast.packedGroup 6 0x11dc2758b72a6cf2c843248b2492e307f46558cfb037e25c264fc1fd06a60d8418d81d526cd2c060fe87c903f60d4c1b2822d0ab604f42a48361027e327c18d81d51602408c0238eff09464d9e16e8b2126c71c3c23b8d389603184441180ed17f201f45805359827e034a580c1d503fa00ac1728b010f361e7c3d29025012a11dc6418049183e0c9415b8c9b99461c3c64d4c9f8f9218440fe835306ca08b409e813f01da208c64f90231dfe40a4197842717fe33ec40fc477103d327e308882306a60d9411685510aae31fc80d8787189e327c291850d066a2b4a9a9c3610aae1e1c9a586b492cf0c0487647c983f60d4c1b2822d0f921a1c4b34b0180024d3c015855b0aa215242ab8427240201c45fc805700a644b46278ac320ae047c25080c308ea2b4257ac0532289259e9a78c9717ce156c09d854903962bd44b38c410092128c696897188ee2c824b3c14317cd21c60608c128f9307ec1a98365045a156c09e813b0a9204fc811804709461a1c6968be7188211dc0fe8143160107ee1a98365045a24b43e4835306ca08b409e835b027e25c40fd887104d605c4014934f118d21c69a7813d027e259c9a98d83047632fc0b88870a6a7259c09f80c1027a04fc8f4817100520f949b1534fa6a64d3c5f141fb92e21f241a98365045a156c09e835b0a9204fc25183e5005205c4135897d23d2259c9a981fb17c54d4e0fc81fd192547a68f4823d0472330a8f4c55b0aa215242ab8bfb0476304a4bec13f018125c63e4835306ca08b42ad813d06b6152409f8ce7179a33ac63d89710402128c1f2802902e209ac6538967048a25be0608bfc8f930d4c1b2822d0ab604f42a4813f0f92339c5e6896f18f608044b884a109460f940148171194e17042dc8943037647a4671497198f6080409e813f12e211dc66b83e5005205c465381b9128525be1a98365045a24b20fdcbcb17822f2411c81fb12cd24b609e813f12dd1f263e4835306ca08b409e813f125a07ec0fe896f179125e63498bda92df06340b785b7005124b61a98365045a1f249a985490ab6128c4b8813d06a604ec2a4813f26b200a42df85c5125a19e4324897d1fba1da43b3896f02c625e29acc353027615242e085c7125619e4324897b1fba1da43b3935912d925c609e813f12e225cc0145365a6ca11d42378bd2a6cb2f6c23b8d1ea6c725cc05a8c0108ee2f029afc1cb037e31da9a9c35306ca08b49a9935ea6c3057c4bb535f827e04f41f280290b8e17049aec36506b619f49adcfcb04d14d660b189768f930d4c1b2822d26a604f409f8be3197e1f24014816f192607e40da8942a6af1c3c3af47c986a60d941169353197e2f8c09f83e507ce34a46a280390c1e017c9ac8c9303f2178c0da906f26ae1f229acc5b703194d5e3409127a2fa067c8938c0ca6a704f409f8171005216dc9a98be326ae06346495357839607e44a253538a92156c1f284a326a607ec4b9935926a215242ad83e5094607ec4b9935906a619249ab8bf0a6b307ec1f283530a9211dc3488d250c9234e49abc97d0e1e1d2a9a9c5b707ca4d4c0fe897308ee063464153558d2234929a9c18d17914d463488bde92cf04f409f896712ca00a29a7c1fb17914d3609f920101722f02212c509084a44728adc62300d6456a9a5c2d1031548362f785ed09f103fe07f920ca6933f24020931ca68f058c4ec533385ae4cca9a2c1ed04dd4d0e1f283e909351b562b192a88d8f1b1c36a85cca683117422a86151fdd3e161d58f84a67f17cc92e840b01420552105c5530a9a148a103c20b068a081a99ec15f13fd279e2bf933c899f133c4f3533d8ee21b2c99c4a838e462a0a99dc5790b314ce61ca8746a4ff09ec7bbc66f1df923761d68f76899f133c46e927f14e54ac62c292b0a63b161498e531b86e209e498d53379d26071c72653358bda19842e186d8a66717d40c853218b0a4c82998c3b904e31bc42c5875e84db09c41ac826ca65f03cc85e52fb871a4bea98dc1df0411237626788dd14e54bbe40388a1252d2a262698461100d237626792ef11ba15e49568a8a88ff159c23f4a83960e1cea46ec4cf11ba28bc5448a82a55f03cc27d4a89896e0a1c957931b15112a0e46e8a2f264629541cf85790b2e16742a587711512192c93188a91132419c35b86bb171a2a0a271c4e310114cb6325828725414cae143864d265312f495053278b121dac992c3b90ec14c8e2bc8f8ea64303c498e531f8ee216722cdc5770b121d9c2cd531d872a3da298dc77125de482498cc3951f92124c1ed5317901e11fa125c67304954bbe500815d14e54b462bb92eea58b0ecc98752578c4206b2267c9e711ba4b142674f858cde3e128b8c3d91e1b0ec41484a65867a28663b983d4899f133c92b8387145e2a242c28a190ee64b4250cd257150e16148b880f114aa03647e4808b070e286414292cf14ca1dcc19844cfa4ae0e1c3918733067a2a1c51785650c960dfc39d8897113e1f9498b8a43075209ec0ef92b510020814045814d1fae03c426786651502295426282ab1e194c5e5438565145e0dfc325873b112e3dd419e9257070e0ec41ea876d251a2a2a962d2c50ede4ab42ce8575099149863b783890aee49843a352c5a58a2a2a988c3af261d4b164f392c5075e4c444f392c5262e23745178a01252220da98bca89262b) (ReplayFast.packedGroup 6 0x2bc62f68af11b3246146d44af18bda1aa43818d9d199e223e31b90968f570f9c6a88d55226e1c0c6a6417f800a2f340bf8ce315e2334c01681db089200043cd83171fb6405c43787ab07ca0f9c66b8cdb0fe7180483147ab8f56335c2ea85270fe6418c40f8cef194e17ec2fe8cf30bda1aa40b8888f19d51eae09e813f20461eac63d80290bae05c43158603194d2bc6002817f19c62bc458a84cf027a04fc5b3802902fe338c0b88ca702de31ec0dd88be96cf0f941f3845895e305fc67185510aae2bc4653878719e62d9c62a852316ea109c218905719b52dd62868b7512de04f409f81d318f6408c0238cd7184a05147e891c896eb25bc8d5881e96cf04f42a8855716cb0c0409591a10a3d2c56213843d08862c0e66b8cdf085317bc2144af18892071c301896f235618aa569c78715a3148c7f749b58b76198a4b7c5d50bae335c0258c7a903f17fc31547ab8096012463d904f184910a6246840882ff2f3409f813d02fe1eac21480288f9b015c0e7807688530f9c66d805707ca335c21480390d7a01ca3e4c1c300ed1eae0b78c7b02e2329c0dc88be83f704f409f912082ff001400a801303f605fa35ec43f0f361e647ed9075226e421c677870519e507ee2f2855106b60d842ab81fb0c62113c66d8fcb0c6618dc33c85cd0d471ba49ab86b48c672ff42578cea82ff05fc66b843f0056004c00a80050bca2f3466f907308e21eac31986370b9a197c35187330d8233bc2ef86bc8c67335c1ee85e50a920d842ab8ceb19ee1c3c3848cef09f21ad467985df09ca149c35285cd0c0a26d440d863310bd1eae30a87c90f56336a3e4c36506b604fc308861704d603020bfc00506ca0d4c025822702fd1eae66f84a917f907ee1b2835b027e184430b861519d609ac66d84af12dd05fe0fd817e85c3142472441fb8bca0fec228844d19be336c253807919d505fe02485490aae05fc24690450cca1b2c27e417f99be013622284ce800b0d941a9822d03f600146738bcd009a335c1708427086611240bf42e1809230940258c7b040204ec2a885570f56074c0e781b905c2338c6698ca70f0e406c30b8cf30a463154411850d16062b4c5ba80e1065a2d923d5c7cb03010b860258c7b009215242ab83ff09fa2c7c0e981cf19c61c4c669404d800a2f3467381fb0056156c2a4855707da176c23b84a3009a080463d8047184a13ec21f814509ce2bc44128ba70f4601cc02b805500a6336c6538c551fda105408f882282ff1eac671404d8a92156c1f684a3000a2f34673847703f60d4c1b2822d009a011c61283ed0a92155c170404d8a92156c1f684a3000a2f3467381fb00560d4c1b2822d009a05fc63d847719a6073c59047ab95da336a0bfc4770bb605fc0968c55087e014c2eed15520ed05fe23b8ad0800f3f2c60640059f9600141a98365045a07ec0bf8d2900562f8c3e48c93008e001c6b7844103b230f460680510a39001e69487c919261774003842708562bb46a245dd8bd606fc0ea818b197e342c30b832f1045001e69487c9192617ac61e85dd0f361e643cf8fdb0f561a048128f631b0e001c3e68d45103e32fc30b818b2696208c1548d0b12f30b94192481f827e183c89347cd987a34a409d85490aae13ec8e384e708e235742278b71011e2c52003c5eb000e062c15491428f93072c70387d1062e1f346b787c91a8a015c21580748f9b072c70387d1062e110405f80750d16303402a8d8312fa099465f47c98396381c3e89019062e464405f9123181a2b0c6ae417f8056012c024934f192630f40e5817f0bbb00049008433088a11246068d451aba2b0c6b7417f97c6072c3cd901720de0bec0bf85e11ade342c3898d8688eb01f404a42e189f6139c5b94005800a4d4400282e117ae404c4bc42e1800a1f240fd869117be184423a84330056015c03a879b1fb6405c3e68bc90bba0b823e6c13d027e408c0238bd31786176c0a2447597be0d4c1b2822d037e072c0ea8bcb17922f4441185eb065e062a170d34f20de2f22002c7c903f600141708475103e1f325b1cfcb1811207e02b802b0d22207c692804b191e072c0c08971a3e61f4240fc42b103d11d623a86911a8111d630d9009084e112c23a87cd9f961a446044475903e4d52170c00505c211d43488d5885c3156c2a484a103fa0d4c1b2822d146100163e481fb005625c42ee81cb244e1f4418b82e1000a015c03840058396177491387d1062e1f343d381fd00562d8c2138071000a014404a847518952d8e0e585dd244e1f4418b87cd0f4e07f440280bf000a025423a9365180e34f422682e685c325c40e585dd244e1f4418b87c903f600ac09f901305c2201405f805700aa034e60280d319650b865b3843306a607f41b2822d1a9a05dc1a9854906c2155c21f8d1b00920b8461884fd057213a45b14b678396177491387d1062e1f343d381fd00562d9c04a800500e1345e21984451a792d9e0e585dd00560d4c1b2822d08ea4d8c0248b67084e1144226880500ae34f25b3c1fd16cd312e60382e71a792d9e235904506a61c3c38986d320aa2d9c68b82b31895327e3878d3896cf19245b34b018e2a328a4b8cb0103fa0d4c1b2822d12e24d7c507497183fa07ec1a98365045a156c09e85490aae04fc81180470bd63bfc2518c9f12e24d2c3a5850126ce06fc6578c21198e))))) (q (q (q (ReplayFast.packedGroup 6 0x156c1b283530a920d842ab897d093a2b0c31b86630cbe089c0b785cd165b1b0435a87090e8d2b0e01683e7027a04fc561816f0052011c596805500ea1e6c3cc8fdb0d02441c6b08d2d24823102596cac3027e04f41f3816f0052011c65b8caf184211c4000879b1fb6471a561c02d158632dc6578c771c0e2c9e7e99122958700b402a80750f361e6480b8681220e325c7038d2c92fb407437d494b8c2a450237dc23d05f605fc1b2813d06a604fc5ef8d59197606fc37d8d252046089c64781f9141d1bee02a81bf005a11c421d80750f361e647ed868120ee1684439819f1996302211ec2fb02fe1bec4a58bdf1ae600b4561823d164e32ec0df8055220e1f5c3ed9017062e01d42138da5181225f40fd8049008e34948908c8e964f0f9c09e813f02e2188c0148049008e349464781cb1c0e1f4418b897d18123694568c427000125f68c780be847b2b0c17d894b02fe2f7c37d8d7306ca04f41a9835b027e25f46d2826f181208f45689023044e323c0fc8a2695a305fc17d894b15860d9437d835b12fa36941378ad117be30246b98d25164e400465d4b2780a210fc2484ad1837e48dc65d497d987205fc2a885490aae112c27d897d037e07548a78cbb1a0e188c8d08ad092fb109c2258d2509ce00043cf900f084e35cc0bf8b2712fa302411e8b2c964f0d941ad826b0c4640547f74ac385f6252c0bf8bdf005a1bec1b2813d06b604fc6a08b2704d605c49a883e5204600a4647804903962b0c219908b1af61c0c6bf53519a8234942159198a47f07546834b2785f6252c37d8d73027e12bc0608c08958730e46478057005a1f3c6bb494b82fe2b0c1b286fb06b609bc09f813d06a64d54113902326ba156c2a885490aae252c2fd86170c2a184c8f493690ec606fc9a88b350cda304a4a5d36302fe2b0c1b286fb06b609bc09f813d06a64d54113902326ba05bc00285e5027615242ab923f035e47a44a58029030a011c27d9369037e015457b8b2700ea2cb43cc80e10d0231049218bf4929747a44a581bf26d3330c6599367895e2fea9b1c13f027a0d4c1b29355044e408c00285e5084e491482a4ac386a60d949aa82270df60d6c561842720523686135897c95872b0c09f813d06a60d949aa822720464d7437d817f06b625f4135861726c6368402b80531a36353462f91372076209467f87a326cb07540004da180e61e6483a8da11a5a346c303911d0ffa34d43138c5a9b4301cc3cc90750f363f6c89b8d4d226e44746ca8da10c0e189c3fe8c6ea6c7185c411813d0aa20d6c1b085570e261c147ad83130a3e04e4091535d805a00cc5e9535789ce10929aac6fb26a92dae5b5815f15fd4d567e5817f06ca0d6c1379355206e47a29aaca27050a28429a9c1cb03aa31fa9a8c05110e61f6c18b901320aa01d29a7cfcb269b09bc0d7533386a60d8477f892d008e0b72913c35306c2185c77f892d10461b340239145865e0b7284acf87033d1bee00286370df6451484a51f3806200b45e451458bca198430883530aa20d6c2a486790eca1d1c382875ea243072c7035095800a1bec3e582fb02fe2f7c692802d228a42546478e070bc61f4418b9121100a02fc02a8c0926b232ea890c427085639f46a05095a28a44848f985fb0c36187484a8cbb00ea1e647e59184a3e718dc9ae91f300a24d6460451f38be201e423591450f96349403a879b1fb641dc2ef8d772392471c61c51c9808e4cca8c2c68110e630228a2c637037e072c0ea8cbb191e341c0b8861d0be224b49a98af1802a173237dc00505f605fc1b2813d06a604fc113902322422bc45ef8d25005a1bec0df81d5229e32ec6838d7b0c3a03b4411903b18120b9463280510a1a01cc3cd87991fb61ebc29391451aee3d6c61c46fb8c6e17c4890813f027a408c016816f230a1bec8ccc459099d1bee30c83e71fde173437d8678a30b04fc09e90231a4a05bc2a485571af6422c6a083e70052011c27d8c3909ce2872845c0572116421a8a7c1bf03aa32ec3c38d06a287184433c4af18c22001431b855106b62bc43d585570c220d4c1b28227000a17c40b7863706c21c3c35a85cd0cf205fc3b688c10512236a578c611000a18dc1a98365044e17c409f813d204615241b085570e1a1c1427c9143031e0b745788679026e1bc4379812aa28718440b78015229d449e272895aa24304fc09e9023084e39f482ac43f0866346a17dc44905f540160478a269b531a2c6964da586ca0d6c09f80c1200a419269cc68b1a9133be5e987cb8bde1f2a665c23312f92dd634a868b1ac1221e1e883bf02862be23d5c75f0cf1168e1fd802885f71eac0bf800503b20bec5ba868b1a5a34e431b80010f3241d44438ccb1a36186c7f790a90cf2141469a874d0bfe168c40f4ccba10e224469a87031a612dd60ec91aa85f705fc0ec800506ca04f41a9813f2046089c17d8bc900622dd443783172699312e02490d896eb04fc09e90231792175c34590d50d2a2f9c5eb8bdb089639f217dc2fb027e04f481185ef0d161a5464b80c30f97123403c42fb83b21f2c17d47ab82fe1eac0024b6796ce187430c8cca96cf36643108cc2962b015c20947ab83b246643cd83171fb621bc3d5906295e304f409d804702050b5e16b81088f57180c30085ff0bfa17ec2ea87ab006644dc83b846b15e236546d090a91b49) (ReplayFast.packedGroup 6 0x18346b780910e1a0c3c8a08b4108e234a20cdc4b70ab6152404584a105d2066c1788d0b01221c346b791171a524dd48f58c92a6eb15242ab804b0bee0a3c9b9d207031e0b3c27e4d91997e364405a80510956360c2548d4500d2412430d90090122109c306902f017d364665f81c326d6364468553718c2218c49b7c42700e5364638a8d908b5705a4340819f033a16ac087877aa6db08e4522536b997e071c6b740c1827e018c060536599be35848838cb6a6c73524596cc6d165a330a9afc57107021cea9aaccf7037e333a9a8cceb037e330a9a7cce3086a336a920d193202947260359236902b1f9440a51938956463e2548d48a29f15442ab905380d6188c8d08ad2a03b325c0e98d72a02b156c2a885490aae301c60984a7180940068008ca703b232ea800c1bf038e338a7e9c55b06ca15441ad85490aae09bc50880b517fa301c60991e9094e01ac6024e0783aa32aa6d0d0a9021535fe0ae89fc9a9b006c00e861112f92e3e30d914896c718dc30e835b06c217946b590970dda0c4a453c433114d2cb62858e48963f04ec45e815d11b52b0e64b84af17f12a0621e84ce945f1dcc1eb49ad8d162f9a0fccbdf03f2323a11ec23d17a5269630b911e928b0cd4496c11f0f071be418946fb82be26922d3c55b0aa215242ab8bd703f244b22d1cc09047232ea23aca811402023c51742fb86ca0d6c6d0423d83f2320a0bfc4a91801037633c87150ebd02361b2835b027e08f437d808d1a7a03746b0817f04d603042578c0682ff05fc11e82fb0df61e0c30b80dd06ca0d6c9a740dd800a18dc0bf82fb047a1bec3c186110cfa0d941ad935b000a05fc17d823d0df61e0c1b2835301ba26b411340dd8c6e17948bc86610b4e41ca046c4bd047a1bec68b86fb011a2f5c2548fcb1781023611e808d02fe03740e5835306ca05dc113813d027e250c5908945163e168c83940dd8df6156c2a885490aae03740bf823d05f61bec3c1855b027a152409f9023093a11d409f813d20461eac09f813d204606fc4968cb288eb156c11e8549027e04f4811849d011a05fc17d86fb0f06001423a81d50ab608f42a4849d0df61eae22a8b4c88eb11d44d6855106b6129c25488710c6e184438a870d0f5521c62ad83650aa20d6c2a48557027e09ac43849ad827e04f4811892d88aa40a223ac057005a24b40df8cab25161e9423a8bff01da129c687492d827e04f48118cfb02de04ec03a8b2115fa25643cd80291fb6011c0c283f11852038459c408d805a05fc11e800505f61bec3c185e50ab604f42a4813f03e607e44d6879b1fb602345619023093a45e409f813d204624b40238b13094e33fc68d8c3126963d8c6a64b139a5a26ac6878f6326963652561c55b0aa215242ab80dd962644b2046c9ad0f3605fc0fc802d047a001417d86fb0f06075456180dd011a2c4e2548fcb17f1169e1f283530a920d842ab8b2d212d023625383df1fb607cc016855b027a04ec2a4813f204612748bc8d2d20ee169c2ef8d952392023462040dd9fb607e40f9855b027a04ec2a4813f190e408c24e8d1b07ba41dc2d385df1a9a4724618808d95fa023406e4ac382fe075411e86fb0ab604f42a4813f00ae321c811849d143526b60bf823d05f61bec3c189ad00ae01540298cb318be406c9b28cfe935b00b403a828502fd26ae64b8d0f084231023c1c55b027a04ec2a4813f17be35646a0802d085e0f7c02b84bd0f0607e4647816f2046127422b8d25162626ac4d6808d0052011c61c928b01bb3f6c3bf80dd07e11e0e5ef8d591a8212f402b842f005a156c09e813b0a9204fc3c18c8f02de408c24e84571a4a2c4c5b789ad0052011c0c28c39171e0384039888907e11e0e25e8057085e00b40e580750f361e9423a8b628df708f417d817f1586356437d868d1ae51bee0bf823d05f62b0c6ac8bdf027e04f41f386fb02e200a4015855b027615243c1849d1a4a11c44628c8f008e30e40a18a02964f1b043a348c588762c9c8904783800a18dc17d8ac317be04fc09e83e70df605c4014817f06ca0d4c2f79023044e323c0b381f90cc6012461c8bdf005604ec23583fb08060b9c6048a3313ee2314028807d08ea03743c14ac38df608f40028d7f1585367636086b49aff17941f38637212e188c2ad854906c2155c8b991410dda127435a86c10cbd35ae0b8897c95871bec11e85510aae407456191a10f0e148c9a09052958746445614d65887e111468f4ac382fe08f45618d6b0d1a3672561d01d027e04f41f386fb02e200a4015817f15862f445e981d500021e6c7ed85270e1e2faa561d01d027e04f41f386fb02e200a4015823d02fe2b0c68f8d0303aa00043cd8fdb0a4e1c3c6b24ac382fe407409f813d07ce1bec0b8802915861a346964ac388e200ac0bf868d1a1e0754000879b1fb6448c8e38c97008e31024bec5e506c2155c31b85cd0e261c3435a46fb8df608f40bf855b027a15242ab813f12fa06fc0ea935f179632dc65590230842127465784fb184211c42738a8c92fb05fc11e86fb0c2a00142f283e70ab60d941a9854915862f2c02a8d7f12fa12749ae8bd300ea1e6c3cc8fdb0d02441c5f386370cc6197c113816f0a4e17343608bea9b4b01d484891069aff2b0c11e844517b52b0e37d91911585332e02a9193220d2b0e0bf823d0df6185400285e507ce)) (q (ReplayFast.packedGroup 6 0x41d489b9087016d001e01a8d29000a324c01f8093084e025c6ae844f1ade074c003807705ae30f40028c93012e3574049844f1ade074c01a8d290bc600fc213813b0f360c5c7ed901710de44dc1fa8183103e361c27082a91b1604148248707026d0b5e0028c93012e3574049844f1ade074c01a8d29084e1474003c04f00a2001a002c0351a52024c21380971aba0b5c006802b0086011c0028c3d10ee35142278d6f103220943d184a500e632fc028923704aa303243bc2d700ae00ac049842700e60b5c049840f006a11646948047187a139c02b802b084e1e6c7ed8f63137e361a16bc8771eb6024c21382d71ade025c6ae844f1a8a015c43b8c3d006a34a427389bf8e0a10940484877812e357404982d71ade113c6a280351a5217ac213835306c2361c89b881b20ea421c6c58877031e1c3416e48778126025c6ae844f1a8a109c01a8d291b0e44dc40d9075210e362c41287a31042403c27280570066108468587c90a6a32fc285862718d10b5e01a8d290baa18940b78093084e04f409d813f006621dc6a283e7118a00a49b5804f0a3a30f403b879b1fb60fd489b84e105ae361a43bc0350c4a024c20784588f3b17d490345ab846616aa27bc057006601d43cd8799095a3f6c83a925b162900d604b8d5d006a2cbc5f14035812e3574049844b1a8a015c2288d6f0c02109c09e85510a92155c09f879d1926408c02585f709ee30f443b936b03b6018c0338d0b181a31a429092070a1600d46c384fd09d226fa43bc0971aba024c27b879d192617dc025813f027a408c016844b1a8a015c2288d6f0c02109c03b8799062e1a0483a886f162a1ff4448850518d2361c0338cbf211a0b949038139024913de3ce8c930096025c6ae8093005a112c6a2805708a235bc213813d027621dc03b831710de22446c384f705ad21de2fb804b012e357404984511ade076c0c782cf1a151e7604b8d5d012600b42288d6f03a6175c2258f971a89024e04984cf10ee3034032879c90ef133c049815718d201a43cec4331a8916ae340819e88eb00b405f807d087716ac3cc419d837e08e4174920121220672049c43b1ade2a0421d8d6f027a04fc1f2809300523f2c23a8e7d1a8a10c443b4475981a05c465f836506b6360c13982451191024e6738be3027e04f48118c93006e10ec6b78049187a074c23a846b1f96303403e8051028601c404987a70f3911d61b28ce706a604fc09e9023045e2f8c21d8d6f0276112423a4ce7887635bc04b8d5d165e2a065408d28977b3e1c8374b2f808a123c857443b812e35748098d4503f710cc267419b84e60a4205bcd870e0a362a04bc44508760f9404b8be3008a2cbc4628cbf03f602dc60680510336324c0188bbd00ea484411f8d831ade186c8a04b2f816e37c2462c13d027e05c40358028887702dc606843b1b2107ee0cd81fb192510ee25b8d29016e30340cd8c93012e2f8c0ff81f30876014405d81fb8372074c0e78cbf1ade2b4c68540bb8bc600fc847906e816f066c649809717c612dc09f88c519ce07fc0f980bb00ca07ec05b8d290466097412a803f0bc6360c65f86090372015484a906e817723146739113017635120fdc09717c601144628ce7027e019405b81fb04ba360c8a086891add23160cd809717c612dc1b2835304ea10b611481ff8ab604ec2a4813f015a029c022849a8337025c5f184b70ab604f42a4813f0086066c8118b2e833723146a2842d012e2f8c021813b027e066c6738219014d066e0cd8cbf088a06fc00084cf033632fc22281bf1f66013c3cc868120ea07fc34a8d6e9f67025c5f18043096e15242ad8b2f893642ba462c06918d20194606804f088a066c65f809717c612dc1b2835b118a08646738269047206fc5948417165e044c7d9419b8336018c0358df19b223032462c0430ab604ec2a4813f015e47e424d419b812e2f8c021816f027a04fc01483e71a8a066c216c4a91819066e04b8be3027e010c09e816f00520f9c6a280ed0177129c6c140978116066c6068445012e231465f409780aa064c016819b181a10b40e1936b1a16025c03280611a8a31a4039879920ea143c3868d8a812f02ec2108c3d0bd600b409e813f204634a4238814300e61e6c7ed87a51ec6025c6c381f3269510b605d816f0336303425b855b0a92022c250813d027604fc21690231a5211c44ac8afd0052011c872442d805a015403a879920ea1a0403280611a8a31a43078df1211902ee016819b177a324c2168d6f088e074c7ff8cbf00aa1a2403a80e301753ffe0cd8c0d01162316031800501830954060442d83363034045842d197e3ffc031808c885b324c4628d29088a06e402a802d0336303403a87990d0241d426781ff889a3514307908d085a104c0cf82e518d214140ff48c5805a066c606843b118a448c67388251ffe1e8c65f8055037201d2872c1431879066e045819b21ca02340358d9095a7406c30b85510aae01ac56950e58336445c12b91c91b2312a46a2419b805a014403e84b70ab6152404584a1197e05a46c88c690336070c9b581b91a16324c21085eb187a0314872877f0f364dc488bc4ab1b0543961ee93751a51066e22280bf212201f40288cbf0956360c6c88c69005a12dc2ad8549011612841ad8361017e1e6c3cc83171fb616ac43784a91a8a186c0cd913121ca) (q (ReplayFast.packedGroup 6 0x400440e8159011a018c2f8800d031a07cc1f9818f05a20b3c027801d06a615241b08557269e336c5fe8c25179a01f4257802f19d601cc31b861d212e1e6c35a90a90f4a1d1c8ee8094903b207467181d318f520760ec81cb191d0fce1f981db03b2334a1f9d23f19c503962f280e502de0564046801d07e6184c8a8881d104e33ac0ea8d0e904f03940ac881d011a066c035882b00c612bc413482b99b6075467f482797fe07545fe481d8e1a0fce1f980e502b20234033806900c2066c6a69351103a12bc66d81bf196520765fe81bf17f512ae197833b02490fce1f9861703361c549aa43f381ca0564046800d0bca063c1f987151a9a0cbc9aa841f86ca0d6c031826f03590fce2f280e502b20234006818f003a05bc1b2835b06c2155c189819b00c606b413786370b9a1b1435a419b8336381c653419b837e070c6694159808624ea072c0e518f62c049a940e5839e072c66980dd8e2a33da060c36506b61ecc93587868017001400580c101ba32ac38a8ca281bb039406e866b0182086c003800d06ca0d6c7e5819a81cb03043868cab0e0a001c02380e481bb03042a8835b02b218dc30883f301ba32aa1f9c6110c6e17941a9836102de001c10d8047002a062c330897d0d8e0b720acc0c10bca330c6678d990372070c003821b021e343c4d5802b031634b49a582a9087e365461e8b128183156c2a489a502b220741f980c107ce01ac226844f118a2b4c68781cf192e010c24e8d4487e720740ac86db0e1a1c1420f80070436003499940c182b220746a489a51396156c06085490aa2155c609842707e647cc255481d8c2e433c12b801d00ce2d8c0d644ab80a23664413911c87e7269421380c10ab615442a48557000e011c087800d2232304c6a48d99188234b4028935682b305642f28617134a109c06083f3000e086c0238043021e0034015818b10463514197846b20e64ccc22787050956305c6028c0117ea1814284881c8957014425780731862346c3cd84e722490fce30b80c109561c34415806b07e645ca415c55b0aa215242ab897489572694060855b0aa215242ab882b17f224dc5fc844f0956030a415c5510c2e26940608557039e20ac1f3806b22e6113c7f788c50a46047c4b38bff0956340a415c1cf018220ac38a8d550182073c4158715095e30624e5c13b04422f8c0568045092611520acc61701820b948b98823035a003412b800702b2107c4e58c17095e35424e5c61705ca06b412b8823001a001c0ac841f0aa2155c8b980c10ab6152438689759056073c5fc8937895e44b2415cbff095e33fa20fcc971b32073c3868d0e82b3030417291730c2e06b412b8823001a001c02789a5084e056464b8d49210e00c441341598c2e0b94411806722e60564176841f095e2ffc38a8c18883f33fc38a8d5482b32fdc2578c5e821f012c00340e586a60d8465582dd04363bfa005c005083e20ac2f880070436011c021934b0056012c0c582a90016043c61c8bdf1aee349427385df01ca0512087c1c708922f2c6108cc7195e357489b400b800a20ac2f8821b03160aa420f934b000e012c023802b001a010c0bb82750aa20d6c2ab8b6501821e1c86787630a4605640058c0917ea30546008449021e44da0accc6518b630746388c6918dd002e005850d1af634d462385d5028a043e7f1917a801704ec005816b02da25d449b89cb06fa056439292dc8017043c623800b17dd043e0288bd3187231146168bc3089217fc89b91df07ba01f4412810f0f192f4e0058bdf17d62f4c634c449226e30f6352878a8017014403e800b1a4a34c4224916f207e01ca415c41f19ce2d94685882b187a01ac6a080631a5130f620f8ce716ca342c4158c8f0062014c2a885570f0e35ec2918c3d0f3201cc213843320ae350261ed075210e3fb46a04c298442124c0564b65827a15442ab80670c4e2d92415c1d319ce107c415800d219e4074614914f190d30a62578c3d17f120ae02981d319ce107c614882b183e00bc1f284490ab615442a48557118a44b430088270ff920ae2f783e5089205c42ad813d0aa215242ab813f00922314014912d00ce1804627850b0ffa20ac807901f22da1034246845a9853112467385510aae414c8cc441f883e31a4683441f992617c4003821b008e00ac025818b083e30a26aec4e701c930a66ae80511852349461c843f00e61e8c41291c708d635bc3324c2980a211240ed8c2919f6455440c4d6f86a60d8436682dc9abb30240ed8bfe9a8b086c913866497c704ec09f8be2999f330c0dc8c969947328c0dc8cce8f171e2c8c04d299a5240742578c0903a62fe2694c61d04ae4522685cc6503a6313a65fc629099d324e6498cbe995732ac0e781c318ed32ae65581b918fd341e68381d318fd31a60ed8c6899cf339c65d81b9191d339e0e381d318ed32fe68381c71955324e0ed81c3197531a60e78c8e987b04fc91c4c0d958644b25f1c221014d2cbe3099150927717c4112818c926340548c984af1ac11bee37d815d02c224ea37dc6fb12612a0624990ae937f0cd441148778862133a16bc5e5248902de83589d8812f0d4c2a486650cc617b43a34093827a04fc2e285c7005100d630c867c800f086c97b4005800e351402b80351a520014649803f0126109c0398093000e00d422c8d451a52109c3cd87991fb6) (ReplayFast.packedGroup 6 0x1e6c03a40d3827e015c02a805101a51c9e09d80ac8b5717541ee800b00ae180403a879920ea104c2d587270e522eec0b3885e88eb002c002813b027e336c02b83f300ea1e6c18b8fdb202e21bc23a8439015e25bc86a443988d6124c24c8cdf0872335a23ac00b000a07cc112885d18f50fce09d813f08e908fe3c7885c80b300d402c83f31a72022c0058005027604fc02b860100ea1e6c3cc8fdb202e41d4209868b177e1dec2d58d2d047e126442e87a583e602ba2d5c5d50d2a16ac83b477b977e022c02280431a5a325c2ea90b70d2a16ae230925a8b4f42bc287c4930932347a1f9c005005600cc018868b047f04ec09f8d2d047e325a02cc0590a1e0fca23ac02b08e9143e0318fca80b30d941ad826b00b2336c67584af017a2ff223ac0330062335c63d823f893207e611280ae80db00347e5405980b2015401a808b00161a2c5df806d001a00ac0218075192e08fc438406d800a2a045ba4059926e329a01ac08d00b2018c01a806d1276329a036c00b011a01640318035000a07e403684750a1e00b44d68bcc8a1f0234027800b00ea1e6434091e70ce20234005806300c24d8a23ac08d009e338c5ef8cbb1ae600b46d2403583f2001401a806d88ea10cc2878d40806b01640028637011a018403181f9009e002c2d3806d17ae32cc62f802d00ea1e6434091e721f208cc01a8d5080db002c046804f03f201640318061000a18dc2d385ab00da1864319d0a917e116ae0028637001600b403a87990d0241d48698c5323ce08cc01a908b18e1169e6a08bdf19763194016860f10ca01d46bd87990b5600d2071c695194d01b65ef8bc717962fbc21a886480b307e4071806d00b2350227bc0bf09ee042a05fc55106b60d842ab86b50e7e1d7a02ccc0519b6002c5eb80050a1e02fc3cc868100b232cc3cd87a5005a01f42f8808d0036003400e83610aae34e431b861d212e19e40c7818d03e60254235865f0c663552287c4471a7a109c22080e51a3501b607181f9011a013c005806d086a143c03385a7005a01d43cd87990f4a41d43bd806721a62fda3bdc08d00ce00142f8801b001a00741b0855700fa12bc8698c6d0c6e187484b8679031e06340f9809508d6197c63986338d8e1d5c35a45a78c0210d40058bc7231a0002287c601086a0234027800506ca0d6c134850f005a2f345e08bcb111612bc3ed8be7105a18dc20980350a122fba287c35b06ca09a40468435009e002c002855b0aa215242ab80750f321a042878bfd17f6441c6098637211600d460b450f886a0234027800b00ea1e64340835b06ca09a400284af0a1e33ac31b8035211633ca287c00b086a001402c93690c6e19f48458b66847b175483b406d811a013c0058ce317be3024016843300ea1e64340806d18ca019c65d860f10e501b66048bdf011a038c0fc810d047a01b227bc6370eae19ea11ec005001a10cc2578d730c3a013c2f8801b003a08f40f9818c847b001431b807d005a002c1a9854900ea1e6c3cc87a520ea0254287846b1af6368432f40e383f20234027800b000a0d941ad91f308ea01d43cd8799202e41d42d383df047a09a40d2826f00ce038c6718c8f17be30246328167100a01f43bf85a10222104a071c3df011a013c00591f300ea1e6483a90990c02104c0718bf91792313c03e81110226253c3bd40e3811a013c00580750f3241d4300841307be1e6c0b380e317fa2f3462a807d235d038e2eb800b0c020014071869517722f0427b8cef17b5169e6a08cdb0b4e21746434475a1324d3c2198d41088e110469e8d1b0f9634e211ed09903f2002c11e83f308ea10cc2d38c05016a2c6a23ac00b03f208f42ad85510a92155c5088c0d011a013c8f980750f36405c1f9867104f621746b943f38c66336a11ec1f907e647cc84c808d009e002c00286370f9608f49a78ce319ae01d42ea879b1fb641dc33e846b0b6201e211ec00b1422426411e43f38016284405a8bfd18121a5460341f9811a002c1b2835b00d601941348475213207e41f98a11047b09ec50741f9811a01ac23a835b00ca0d94134804f001a002c0028b8f0b4607e465d8c77194e2f2c11e8cae8b47112c21441f9811a013c0fc8ceb1ae6325c5f38d2d047b110407141f9a3e64264046804f0c121f6c18b80750b46091458d8827047a11040fc482799c6110466b46098c12441c0cf824517f911d61ad808d00ca0d940358269009e002c0028475171e20ac4138ceb19ae329c5fe8ce3179a110424848278016209c4b38c0f0d1630224b3c0010f321a0449d888b248635ca49dccbb126f1a2c661482b88960392413c005084e0394224881d887e34922d1cc090882300223ac08d07e611d422484451ab111d6032806900d6013c005881d17be31946048cbb0b4611d240ec00b009e01ac03480650d2a10ee6038c6317b632dc000802d00fa08e421d43f386b60234032836500d609a4034800b000a329c5fe8ce3179a315466f802d088e484405f8ceb0f3218dc30d868121f233cc33d875719ed03962468f948017001400580e5200220740ac808d00d6039440e85f102b20234006818d03e60fcc0c782d1059e4004031804f003a209c0ec8c3917be3024017807d1a8217c41a9854906c2155c25784a91ae6356431b861d212e1ad485487470cbe11ac246809520aa1e94945482781ca)))) (q (q (ReplayFast.packedGroup 6 0xd6c2a4855705f609bc0a2861700ce0fcc2d085ad0c0e2f9c6098c6d100a01f4561877f031e03140d682a912f226aa1f9c05700ea1e6483a841307e6142c63643f3895e142c5fb42fb80ae01d43cc90750d020234031806105f6104c1f991070a16314a1f9c08d00c6018459642fb8c0e183c6614145881e4da48f48d8c81bb006c00e85e50c6e18442e6867901a715441ad83610aae1a8a03cc005028a0bec66f80050056034c66d80dd006a1794005845507ca01e40468bcd003600b4253908b19d62cbc6794079800a00ac03c42fb800a00ac0698cdb01ba00d400580e319ae00cc66d80570d7a01d20a2c02b01a6336c06e84ce81c7114421440dd884e10ac2178b0281a700ac00280d3088a10fc66f85a319ad034e069806517fa0d6c1f3802b118a0d941348ca700aa00d430a800b000a038c5e6849101b9038e069835b07ce00ac462836500ca09a46538055006a1854002800b07e601dc3cc86810c1203768a48cea81a70f9c01588c5194e015401a800b000a04f409d813f011a00a41f9909302de335c63d85e3087e034a02cc46b0f4900ae006808d008a00ac66b843f001a0234020802b184a010c63d804519ae00d400580dd2426334a015c00d006a0d941ad802b0c2e01649a6800d21560232060c455099d016601a802b0c2e00340468015000a179431b80c1212d00ae0158059001a02340098015000a00d42f280e3001a32cc66182fb26cd00ae02c800d011a011401a800b000a064c02a9055028a0bec8f4802b0f321a04883819f0c1e3522015c02b00e90516006808d002600542f280e38c6e18442e680c1818218dc0098015017f0d4c2a48679012f368405f406d80aa064c03a87990d02441c8c7936480b300340468035000a016403680550c2a010c02080450056004c0068015000a17940058d65012e038c60f807501761e6c3cc81f31fb61a0485b910708d645e462040e3808a359402a800b234a1e6c3cc8fdb0d02441c0a28043001600142d085e3033e325c1198013002a17941a985490c6e173433d84f70183197c0518660812f359402a800b000a30b464191a519961f3c3cc8d2d1a621a0431b85cd0d5234d430688731f96300202cc035001a404c01a800d011a010c02c8097008a00ac00580e3018200043cd8fdb202e115c67d924b18fd115e006808d008a010c015845719063d8c64d44578016115c9028c9f1a61115e2f192248873278407089d88183155c0068615002a00142a880c081c7016407140c1a03635ac06085231fd9038e006808d0086010460f8045185a178c61a802b006a002c00280010f363f6c80b90b720de11ac0f99179001a0234020868d1881025e02c800d011a010c02080450056002c6578c2118ee178c21c800080db1854227911e80b300348c8803580b2112402c8035000a109c166881c80b300d4005805919c6025c692803308ae32ec23a8d4101c6183c02a807500da46143cc40e380b2115c65d8055006a00140718159191d11d602c84571976015401a8ce3012e3494019800b000a04ec09f8475001a01940718c0900ea323c3cd8799044a3f6c34080af22fa143e235914a88eb0f9c02c8035027a04fc23a8c8f02de010c0144475806a115c02c8cbb0016015404b8d25006601d43cd8fdb0bc6038c020920f1871115e02c8035012e3494005845707ce231402080431872323c2f180010f363f6c0a24457812e001409d813f1a8211d46478225008602bc249845688eb015c04b8d2501c6010461c85e300ae00cc005807508731e6c7ed920e81c7025c69285e30066002c09d813f01a701d405d879b03e63f6c88880ae812f00140228079893242ba02cc0350016001409d813f00b2038c03c802b006600c428780d3015e1c9c11281b280f3038c02c8035012e10e423a851d0872001428783e7001623149ac80450082010c6008cd7185a320c02880750f361f3c80b80791a6111d601a8059012e0f9c23a88c5008a36a466b4475806a016407180970872002c00284750e4e35843458cde88eb335c657847500aa169c03a47278bde088a2d3ccd723d2169a21cc0050a1e0034857409781c6016401a800b000a025c21c800d009e01945408cdf0e4e32da21cc09700b2147421c4727980e439c445451d800a0d941ad935b171d10e604b80e3006a002c21c8ca719be01542d580410a3a30922d5ca81000910e623a91e90872014403a85a78f321a048f3893a88eb02cc21cc68b0871025e01a805907ce231402180410c4601ac2ea80e3001600148d58475184a307c61a868b0926310431b935917ea014440f80bb188e07cc854809688eb002c000879b1fb6206203cc85d0bda07cc03c44398ab615442a485571f96304a071c0e3006a011425b823f88ba133a071c035047e11d402c83e7118a002c21c80e300e910e6002879b1fb61a5421c40e380aa038a23ad0af006908fe01a80050d2a0fca069c1591905016601a800500b211d4069802b006600c411f84b70b4e126422b45a7827604fc05782251906116c166423f8b4e0012069c00b000a04ec09f80d30d2a02a454080a70b5607cc1128825047e06ca2d5c46b047a143a22bc457099d034e002800b001a16ac393846b01a63f6c11e86950a1d16ae0218045001a022c005855b0aa215242ab81f301a63f6c80b885d225a16ac64140d381a6) (ReplayFast.packedGroup 6 0x25e25b1c38d21812cbe01180b8965b208c1394b1b8c6e08a2589c08b26352c0e2d8916686bf0d7c1a8836514852c0622d848d08b10a8615086b48f171e2c33e4aef85b60b74023818c95a71bc46ea4ac3853e00a2540c58302a907fe2a4855b03fe1282532cf691c7a054a521cfa923aa0daa4e5c043242d26b603188229357054c7b480411de92696022840c92fb124c265497987ee126a161c2c306d525d607e815492df0dd447149678cee17324a7c3f71fc924ee0f5909e926f07ac31f4931808647d2319c38d0c65238e32492ea918b03e427f488b83ce3dc2439c3f709fd069e2e68865034e0c42438c22b045e079c14a48658dda1bdc2e6485d87564b9a3e9c43f0fa51f2602a87c88f9b10cc3e6482d8866422a413c43d22b1115e3698456885f17cc21740af8bc202ba40ec38914c9201626a92ae8dab12ec36a47cf871a49523e5c39320f1129622484a48f4b00f4907478f874e3e22130c38f04c11dee01f90b68e93017c6c647298bea4d2a393c5e51b8d1af62b492968d530e2497e46a3887e44da33ec03d1ec50bf630d82fc8cd30dfc95946338afe4452304c57724e116b67ce906685930e1c0a8419d8be20672067c2c9019d034e2f980d28b570f9c46245a7809647e22d1c38925a116862c293388a3b01ac82b450f8096416a27bc3b30e922bbc3af449189824a1a23ac153269202aa22bc29d01fa451221dc589076e1d7a217c4050b064cfa214c6d309f9107e1c8927285f70e8433782811f890986366874484871bc438d41f98cba0f6a0d9c6ef229906760218225032105fe24384950ab9051601985d51f2d038e01885d71f2d033e06786ac81bb3f6c80b826081a701248e740c1818207640e38dd8818337740df8dda817f18dc05dc61b0cf102be15c8182812f003480440938b1a1de203cc3f708b901b617481a080b3123432f4035825604ca015c00500560164036803520aa038c68b406d80b2109c00282d70069016601a805900da113c267406d800a00d40158059028a038c03680790bca002c68d85ab011a007400d804f00ea1e6c3cc8fdb0d02024c0318cb3220e352431b86110cf2173433e80970466197c287819e8127154403685490ab6155c0028035005601640718d1b0b562f5c03c81450016023402780750f36405c890912d0f3e40943cc86810bca0bec6a486091966185c0c7841f05520b94197832519fd01660368079012634f402c868d1a910166049806d000a00d406980590c2e05c42f28637015e346c1f284990b9a02fc32f40af87da030202cc0d3000a0564049806d1966015403c80d30056001401a85e50016321c01880750f321a048838d490c6e184402c8d1b0932197c1f280bf015e173202cc03100ea1e6c7ed813b027e02ec02c90b6815f34f40158005006a179400585510932103433480ae812703747e58092815f163c4af409387ce00ac462809300aa01445fd409386b60f9c01588c506ca09a403c813f027a0374014816f0126034c01a800521261854005867d015d03760698035000a424c1f3802b118a01e4005836506b6013c032826901ba056405740dd8c2a4522057c0af0d1a347c9b2803321cd02be09d813f192e34b401880bb00ea07cc3cd80af1fb6482a069c17f001600ac03c806d011a0374069804f0036007400280350bca2f5c01680750f321a040ce80631966441c6a486370c2207e20cec2fb248105fe005802b00f201b404680dd01a6013c00e8005006a17941b2835b0c2a23140348065247a09a49ae80750f3610bc0bf8bcb178e2f040ce8bd082ff0d841ad830f02fe32bc6298bfb07ba11c403e88e30486299a0bfc42902fe316c0d98bf6885f023400d801d001600144be8fd2885333ec5ff81b388e24db20bfc35b06c20c6c174819d061e30042388a6681bb013c00e8d3d118a01a4032843a81a7023400d801d00f200ac00280350bca0d941ad81b301ba1854462806504d2290c8f486370cf6034c2e640dd811a013c0368079006a002c0028bd701ba00b403a87990d0205fa0d9d073011a013c0368079005600d40058005089a2f5c01680750f321a0417d817f809e35248838cb300c64902036c02b006a002c002805700da00b40a2817f17b600043cc9075223a2fbc30984a70c662f9a0bfc005006a00ac0368145006200cc2f2800b02fe030c6418499081a13840d941f98cf2197c04b85cc8367163c000919f0f3d05fe0028035005601b40a2840f027604fc11280af093203020a2c031006604ec09f80e326ba320c24981f880db00ac0028145150205fc20780790056002c036893100c604fc09e817100520f9420780c080db0d941ad826b017a103c80a924100da32da0bfc145000a00d42f2800b0c6e1844214865f0cc2124c0f982250366001424c84930c2218dc02b800b0cfa08cc2178265017605fc68f442f800a1264005805700ea02ec3cc8caf0d0236320d9c057036601d43cc8681095219f45fc823304ca363463b4429800a0514015813b027e02a432e80a687e7007485040bf8c2218dc2e485cb017d025e31b83530a92025a0a2c005006a00ac0a282fb811a006c2f28611003a18dc2e683610aae0bec35a86c50d82063c84c866085f7006c2f28611003a45420a2c057001601d43cf90250f321a043cd808d07be01e40158005006a17942ad83650aa2)) (q (ReplayFast.packedGroup 6 0x194484f505b8e4a077c85a9302a0af0eb40ad5055835a06ac2d8912898ef06240c5800d0b62208a2bfc57f255d038e0e980e28f9b00c43e646c587261b1222bc3a518ed02be1c68456807700ec05742fd80d20bf2637c061232d2a0e1ba8a8296ef0e9c5bb40ff839a06d476740d18da631bc07f91cb01a213fa5bcc3a1073a0e6c5bc505386fe1ce2826c161122d40fe08f916a97930cec5e4429f81d20a7a76ec1d5037e3ad2753cea703863b72810c067218d407e42d8a2c884701a4211501d802e003405350158c4617324d2c49913493ffe313851e8bf3074c0dc8ece830f1b440c385f89ffb204c1e04ff386ae0d3416d4fed803e00440554fcb82de3f2a7f2c5850e953f8e5fc82c319ca381e0e38ca897c7381c5f14fd38706428a4bac38d12e9381e0ea81d91a112fae5f58e069f9705cc1144fc78be2199a7d9c64100550a7e26e829e9f2f158c2b08a8c9f2716147e4808108e93e260e18eaa9f0f179c2f582da95d317a42054751874e1d4417c4ae795ce14ac5744f7f82be2762363c38f0d8e1d2a14fc29f2431058e0b189f495f3058457c4b0982c2057c5844af982be2be25b7c5ef080926962f789a48dfb0edc37e8cd6859711dc5b742c385960b0a786c72d053a4712735ce6b1ee2074c7864f7183b639aa786c1c71c8539ae73581cf03723ae2735ce6b0386392a756d34713c9381e7038ea503b63ab2703c1c703863b8a6f8c16126792c767038b1c95873ea4561836a963b29046f88f0d16393d8e03081349ebf058450b4f0d84ee285a747c16113c9381e7038a270506284271ec37106ea28e2703c27904fa283a6f8c2771459377600c800d021131de089815a8d871b0c63b47e1a56a1f849814dd58b424a8c9584dc78bda198a6d4cff5027136960bc82851cc93686326808f040d36669818d959f5e238a6c8cfaf0e75363614d8d029b17046c0d283149b0f436c6dd814c8fc71f8c15d4d838bca17b438c4d7b8bca3f1a402c57f100935de2bf815297a70e1c5e9412380c2048a6b9c0671ff935be28781910be2126a6b5c09f01de0532578c00f001a02e23a2c79d0bea2bc2362c6590d921d12358c6b1054d0bd61d386e30d8a42cc17a41a982360cd459388650b9a06a418a4d6586f215ac7af4d6186ee0a6c2364d5d8bda1b62696c58301de34b26aac8170f1d35367bf82489a9322a49814d458226037a540c391150135060e38eb29a7b42ac60e4d39874e1b1239bcf0d07a907de1bb81f7056a0aac39b4d35893213fa1e9c389075e0f4a698c3890af90afe1b782be9a5b02840a74d2984420a4a68fc8111a373dd462f4d1786ea1cea685cfc9269211d477a93449a0f187c8414d0383be0ddc3c24cff86f61cf267dd31d2692041a157c8450f0a0abc1024cf79f7639d2671c6ab0db107e61c981f8964f0e4c5934087810e15ec2518ce3094133ce113863719df17c432f4ceb8de61d8a671c3f70999337e08d830e99b71acc26e82a699af0a9418842bd85360af2669c3a725c20be2367c4fb09fa1b3c2044ccf8b82171c33c4c0d981a3e2a665c37b11c50f4e3b9833307a515f62be904c970b19b43388b8489e313c40824cc785460c4a42cc6e310b1329e1ef8ca6997710cc3078f98996f160465b46cb8d961c6a65bc6570d921d0a37fc3b70dfd0f6e2c083db0e8e194432b91e0996718542e64caf9eea4c0a653c05f22561d22651c3b70de61db43af4c9f832602cc13441f583ea200217bc1df1129037e1d382f681b7036c06f878c8e6f20344518736868f17ac0c7424d84a23a3a124c24d068e092264dc6f9023e40e48e48524991f1b3c3618966990f15c407092749907012c8ff4c7f87620a341e94c778d9e1732639c31f1d8131c6116822900864882637c3eb07ca13e2636c38f20d931a6021804105b12fee1c78bfb07a931961c783391431318e1d8881c98bf0e8493149678cea259a62dc017001a02aa62ac38f0dae15f43a540c7871a03c406392fa98a711f479f885a989f15a494f4c47882a116a622c1ed013644ba620c5eb0bce0b7a61ec3f71fe530e62f68660986b019c1364c31a1ae1cda3aac5f10cc11b163718754834f0a7436886c5034d30b6398913e984b16ec3304c219eea4c0260fcc1d00ce09a260ec26f04d218744114c198af640825fdcbfb0b41305e36687650b41305626e855c81fb1b4c2bf80fc818f303c06382d898270edc9654c0f85b217d416e4c0d8d6e1c82604c37f0412301e86b873c81fb03f47bd4c0585b617c45774c018be23f1a125c3ab04952ffe0e88eac97fb15542a384fa97f70b4c98e4bf997f2499472d4bf9838e074c7204bf7823643225faceb3037239925f8c5bf0b8a19e25f7c61d0cf52fae0ea81d9037e3ae2150c4db0dd61b1415040fb871603ec04f814c97cf225c7ba878e97c733540ed8ce497bf33540e18ca897b7137c2ae42c7858e0daa5ebcec1039e39425e9c3b307a92f2e213862a92eb15fc4ba4bb9853a2ee4734872f17952f461ba87388dff1bfc3b14bcd8db61d3a5e5c29d1cd20ed439881a697931b4c07c82de978f0d641174bc3823a105c2924bc182ea2b0a5dfc54124d92eee39881eb06d52ee61c581870da20b6a540c0a515012e3626a8b8c971f04f414f8f9296eb18bc368871c96cf061407a82de96cb42fc0068ef4835f019c0d749798af6) (q (ReplayFast.packedGroup 6 0x3422049c093038e07646588cd918ae1d5469786831a55024e0ed80d10e5e1cac8ea80930a6b17d47ad82d117fa1b62049c0d1081e11640ed91d50a8e155427c85350be21d544e3872b0e5a076461387d3067a209c0498cf88a6b15542a384f901a2103c22c860103b647541ef80090a6a26bc0ec8cf0935f2dc439584e5135e2eac2ea81d90d4633e4321881b0e16217c3528cf496e3076467445358aaa151c27c80d1081e1164004872d0a6a362427281c7175a330462b866d1b0914d62aa854709f20344207845903b647548d58535001215642a3872b09ca2eac325864916e231645d351ab8d06315c6cf870b235547565f18755038e182c656868318ae34428c5cd271876139c8c588858a12221421251cf83b62afa4aac621038632f23a4c6810e621cbc396895516aa17343108619196234bc3398748a38f2d4c5a786bb166d471618881c320e146be02f87d498b308642514c578e621cb45f7c25717dd271e02392308c17076c6864535838e3322068d19701a217ac398872f02de18b42e6854f081e155436d851f0a1223d2068c9c7232e17ac00487310e5e151c0b7862d0b9a0fcc0118015068e034429a8cd91a6e1c348d78cfc8a6b0aa4019860b0e0a1c3429a862718ae23048d781bf1959315e6788bdf224d14d662c91af19e214d462b51af83aa230262ccd1318b214d62ef84e50a69182e154805719ea46bc41182e5065e34540ea83250c1601da8d7ccf5199a06fc46051ad8bb6176469950a5838642928d5c0091a5e36146cd80330bb6421c4148fdb0a4e1e948d2cd971eb6310a4e3c49d0eaa09d48cb85eb0c4a12dc398872f0a8e05bc31685cd07e6008c00a834701a2271c8cfc66d18431a7c610887493af240c32488e8938f1cac39689bd13ae271c3248d2b09ce139461f8f5b1b11465e00484cea28318b42e644298e621cac32f4009a282465c89986130c2e320c1548427227600242148421086646666a98cb51d1234028cbc009229912762ac85470eaa3cc4251449b8ab2151c24e8159093510a62a38555085145062248009194f10cc6a148939efe27ba440ce8f13dd21f63d38f94812b05a46534009887e464c1f384270e6215641b4854f0a8e05bc2248d270bee320c7ca90151a0e32f46be882b021e1e9c6b880090bb202546bc482ba32645042d347a78ab2151c08790e5094100262249193087e349c899861b1aea153c1f3816f0a8e1cc42ac83690bee341c6be9015197a17ec2d381f3084e44ec7ca8c831056224c6b88be10c6a02540048d78812b0aa41688e891a110026016816909c211ac15486a50d7e21f4440885f0f4e002404a519382de17ac65951918e621cb4341867919d9463e34a8cdca02b1cc439783e7202946363968678a31735f43818d8080b31cc4395910b230a462c3458d6300b236128c5c7310e5633a402c8ce0a30b1a543448ceca3031cbc3968621061a1c028becfcd1015459e3858d80a28344cc672861b1aea459c5f082252281459e899861b1aea33941b38355011608b4415868d1ab5408e2578c0b00c20334811808117c200b43388cba98df12bc6058055187646943cc813918dd32ce398872f07ce32ca12ec25d0cfd2f9689985f707ca1cc42ac83690a9e151c0b78d070c362f946cd868301212f96899861b17ca361466285d100aa11243ea4be58bee0fb4341868922ce357c85282230fb62f9418b802d08921f228bdc435235511ce2fd872d0eaa34343418d11221621a43408472a2f31cb45f8516f8d0634428b6c47720ed459e65c8cb1196a20ac660515980aa1f523aac7310e561d528aac7310e5a02ea3aac21b0ea906c622081b0a2a310fc693514f885634ea8a6c43f08663472756cdf114f605745044ab59d5a2ad2895d12b19b1452e3458d62a2931bd428f5145817a02228a0c6871ae144fe680805f195944de65c805f1a7d44ce398872f02de0f942fb85cca24b0f9c398872f02de44942e685fb0c3646b4895c68b1a5d44a63458d84a24b17c42fa91250c061a4466051258d22462c6c451238c02180c65a51218baa174c699511fa276131c14750938712424a88cc5f31ef5040e0819307021142d6326864b15253d7e1c3814c9e0f42d4783487f871e15dc95245a99ebe288229ac84b0a1616a429a86bf10fe2122888c4332221146628c91e4a22f109c88ace2f1e0d2f5e0e18bd6a22310fc78f50e788ca1282872c2190b4d43560168072a167142c29a509d80aa06fc03a4f318432272a783c6130c613b1e02a80769cf70ec4971460f8c1e4272738c2330e9138be73890b50bd217ac317870d0e0a1c24219843f1e0e3c7c7988e7b204e00c471787ff05ca0ba48b98ec69ce342d42f485eb0e1a1c2421f90b29ccf39c42728e66a1a712dc7dc50c98aea3df2863c575255935de1c38d76a183152c2ca50bfa17e073c0e18e4ca17f39b40dc8ebaa16f07540e78e5ca16b18bc26750b39cf6073c78350af8a3a1be48b94e8d89ca3a32854c531099d428e1c18ff307a942862b99132a13315cc84c4b258c9a2c9284cc4f90a9616622d6c36f050e192c2d650958ee21682849c7750e8d3dee2b98f7a9b53003c0068da8a1230e243ba83d6a11f0a74196922ea1171dcc9765083850e0f0283cc31d078134c63b98d308ebb0ee43ae507382f2030a836c615083941ae3168452a0cf) (ReplayFast.packedGroup 6 0x5146c48f5b046230fa0a2d19b0a4d03463aa803300121cc4397816f0c16071c660862322e640ec3a282e5060631ac6c480910a1a477a049c16f0126034480a85f116e103460ec8e06812744ac004816f0126034489485f1202a4492068c5d5001242c46764093801221ac7ed809319d205645e78039047a11ac3a4409390d63f6c004868b1b0a05645f480391032149c8d240738e621cac24d8325007a34fc8c98d5b09d601cc682803d1a7e464c6ad80931a46175400487310e5a186c0ed86910cf6338410c825717ba32e48be895c80e700f469f91931ab601cc65c806b0d06358c86787f280e700f469f80d11ace348c0a291931ab61cb43418072828b464c6ad860302d217541ee83e700121cc42ac872f06d2153c2a3816f1a0e271c2e68d69186e186c352867d1ede358a068c03d1a7e464c6ad83e70e621cbc0b785f50b9a186c27540939a4600f469f91931ab6126c395809317ba05146af847701a2359c12e8b590c962c820a2c7310e563f1a068cd2308ee034435b8d230a8e1cac2aa84f909ca2eca068cd2308ee1adc2a3855509f213943258b728127348c004804321b6063415485f51ace024c1678c370f161a946b4870b1ad9024e01e8d3f2326356c021818d0bea05646af849b028a359c69185470e56155427c84e516ae2c8c3278b5c80e73eec6b1403d8126126c01e807301a210a46ad44eb8d06358a214c7310e5a076467081631abe1a0c6b18bef038e32e212ec729028b076c68240d18126126c2f584290bd601cc068803d0126103c00487310e5e05bc6af81450b9a184c30b8d69197244dc12e8bdd139608640df8ce084bb176c4ae881b20ea44720a2c0730126357c0a28d6301a217ac24d872d04ba24c45ee84770cda26f212ec0730126357c0a28d630d0e33820a2c7310c224632039c7310e5a01cc8a180730126126c3a484eb1ae205143498ce4828b1cb412e814489d701cc2758c570126126c3a4803d0d1e071c66044eb80e613ac398836706ba1cb433c867f0c3a09a2275c03d01da13ac0ec8ca889d7071c01e41458952302a039c4a70126034424d87491b0a05146ba80730d2633b2039c5eb0e9236142ed800912622fa401c895d104a1e8c02b8072828b129c049849b0e921a3c6c240d18126126c398872b028a349c2f580d1028a349c0498d230e621cb434291431a5d058e398872b0be2086c33341458126348c01e84a7095234bc60180ed196207048898cd881a3197c695403d812600f424d87310e5603446778d2a81a3024c01e8d2301a21a3c69340d18bd6024c01e8d230e621cbc0b786851a5e18448bc85cc807b024c24d80090e621cbc0b780d1007a17ac0a2846f16be2d320a2c03d0bd603440a280d90126126c004816f02c62ff4397872b0db21c141548d6909ce22120b1c0d90e621cbc2a3872b0aaa14046b38b4109d62d7c3248b5c807b03440a280d90126126c2a3872b0aaa00f42fa850102c61a3c6b384eb135d058e6ad8d7908de13ac5ab403d81a2176c0a2803d0126126c1ef80090e621cbc395872d02de058c6ad846f16b225644ab8b5b20ee190c2e6881b0d0a17ec3408d7510be425c30c8cbd1afa1b7c846416381a21a3c06885db01260024443893117ba058c4ae488781a2024c3f9c69119c10346049849b0e621cac068832599de357a068c14501b2024c20780090e621cbc0b78bfd064a17d42738b4f12b60342192c14501b22ff4049840f00120c94312845309ce2d3a192c14501b22ff4049849b081e00241928ba709d62d3c2298749110d0c9606c83550a8e022c238815516ae2bf427580e11af22ce4560833b0649058e7ed886b0fe505162a38555028a3d6c27c8162974f36240ac8bec96bf25648a04b4189ca2d3a0b1c163028a024c24d87491abe3d6c6b3872b09ca26be5ae864916ad257601c916c8e931cc43958cee82c705147ad809309361cc4395816308de1d242f5865f110f17ac398872f02de362489385cd0c221f4e2538d848f57129c5f44749a32e024c2078452864b344c4ac87310e5e0d741b1816f0bd6173430b8613062233246d182eb1681058e049849b12b200245a6840f0e621cbc0b784530bd645020a2c0930936103c0048c370f5611bc2388c3f02b22f12068d06b0b99024e004872f0e56024c3e9860101a217d47ad8bfd0db20b440a285d5046230ac0b18c490e0631320b1c40f0e621cbc2a7872d0aaa1b6c28491af0a3e25745af8c23212e19b4621414581a217d4397872b1eb62ff436c82d106aa00240498c2f19fa0aa43e986010a8e3da40a28d2b221621b4812900f0652058c69d85370e06142469b414599fa0d541ae81590eaa2f544438cd881a31f4c300809301a2103c004872f0a8e1cac396855502de13e489081451a6618ac434886d20ea40944d784e9185e11648e39087162a0aa41678d370a0a33f43a483250b6243da4d7c5550a8e13e44d741458fa6024c0a249af801226ba3e9c09301a2103c00485470aaa349c3e984f91af213944d7c459169d1f4e06880090e5e1cac2fa8f5b17fa1b64154918a8127034420780090e5e1cac22c80931a4e015c4d785f51eb62ff461d86d90fa6139c1688135084a34246be81c30c4e32f24d7c0d10126349c01980091af21394351881b1042209483a900f0f46421c8598d7d18ce189c65e87c922ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c89d423d81a23d6c01e8c8305a230ac01785f707ca0024398872f00ae08f468a9087084a20bc27087a3051e129403b848d195a182c84b916e847b015c068803d19060b4489980090c3218846888cad038e1a2c2398cd481cb00f464180d10da6447a068c03d1906169c06885f7138e151c2aa84fd223e0a3c540833906762ad2068c03d226617ec64182a90b4e00241b3835501a244ec1478451091e123411680e51a122f84016823d197a070c3e48f990f3e08cc8128c8d052908f6310871c81cb002401e913301a2447c89d8451051e123407281db19060aa4395872d0e421de41de83292352200a072cd0d04ba1c72068c03d2266320c154800909c20344228844b01ca34246898d010ba6015c03a8d150c4232b40e3917b1121039601e80d107ee112c228835519060d8c16e80f916c6138489980e5047a076c395872d15822b2c5558ac90dee1bd41c08abb158a36543c7423d807a44cc310861906aa320c1b182dd0bf600246a18d75197a212c8118c6681cb00f4068845108ed034601e8c8306aa0d8c16e80f922660024072823d01a20c9400491ce864b0344686903104bb18648b7423d807a320c1aa836305ba03e407284e1226617ec00491930c22184c30b823d1a0234346888d15195a0f7c31a908702d220a468985d90d4a1d0211ecabf0c2e184c12a81c300ae109466640d186aa0d8c16e80f91a122afc4aa90308127352c2848d9a80eb1a9488e90ad0d7d01ce11e803d0bee01cc03a89c7012603448c9882b021e35c2068c03d226617ec0048d471a8630cc08786110c2e00bc66e8d4b04ba32d2049c03d00e608f40498d47021e463a049c075096e00f404987a708520a3a03ac07500e600f489980d11056350c66e86110d1a352a068c07500e6463c049c03d2266186c8c2407580e608f401e85f702de043c6a38d0d232640546b881db17c901ce11e84b7007a44cc207807310fa043c3e9861108b501ce398803d07ca1cbc2fb8073212e44cc30b9185012501ce11e803d226601cc34a868d00ea35d46c2846f0c2605643d58d9b005a20b203ac03d226617ec004872d0c2235c465e815917c200b4068407380ae08f401e9133190600243968ce9195205645e7802d00e633948c2832500ea1e643408e710cfd01ce308807281a343bc0684477a062320a237cced037e331211ec03d22661a3c11e86930d0a33943088cec847b12dc01e8c83055244cc43e87a7051e10a4342846f08b6186c11e446f8c22184c30b8d9b1a223a246624429807a17dc02585470aaa4dca192c36706d20d745f181d91fc508f634786851ae9058e6a18093894e35d2039c4a719d900f601e80932326058c66e8073096e126c34987491a8d058e049803d232601cc25b849b0e621cb40b18d470d0a10a2049c073007a024c6a1846f0d1e351a049c23d01260c92237c073096e126c3a44325847a0f9c03984b709361cc41b3872f06ba05bc6b88d2702b217c40b18be1202a17346728471197a186c6ba826b0476291211ec3e700e612dc24d87310e5e151c2aa816f047a0c946938d7508de186c2e685f51af213e427284b70a9e151c2cb858f17610c963478072847b1a14039c4eb007a01cc6a1823d0e2a355a11ec03d064a18b401e8d010bd608f4398872f0e5a05bc2e6850108ee337434386791a9511de2f5803d1a3a1274498895908ee2f62280c16f0e5e1cc42f585cd007a34740ea8cdd093a24c45ec847711d10c96004904304ab34041ae83630c26185c6a991c5196901ce27591931a4e140403983251a12070c65e919323920954605805102de40542fa8d79006600248ab43258a02464c2758d2700120c946bc86a309ca20848078d810e561cb41e787790b1a14e2039c50109d6464c6938073047a002429383251af2349c2a3872b0e5a155427c84e5169e2d746c083cf0ef219242638b568a4f00cc2ed9193001234242938cbd00aa1f2431e879b1af23f6c2fa8f5b12ba1e944988dac8a4f464c004816f2392405412a85f5181635e4028863c8a03464c27591551aea08f43438ce489d700f427585011a3a4554697450189d600f42808d4b006608f42e8803d00121cc4396869119ba315c65a9123038e01542938d010faa354c30c867b04663e62293c03d00120c940a28d4e8a0300cc275823d00121cac3968501064a45546cb86911b3e33b41e787790b1a3a32280c3e709d608f42e880090e621cbc2a3855502de14048aa8d110a4e17342fa84f903b60024688803302de1cbc39883e70ba2149c2e685f51b2e3a342c684e50e561cb46cf814516ba180c3258cc50ef22c8c14691c88a4f188c30f8cc522b2366a280c4eb047a14042fd8691232114063128be3047a00242808fdb10d6442a280c23d0d220f9c398872f02de33b430d86a30b9a17d467844eb8d0608f2192c72f0e5614d211ec03d064a34746a3815917b200e42758d430eaa337400487310e5a1a2c6a587491cb211ac65a823d11124272275c75519ba17c400487310e5e1cb40b784eb196a185c2e68bf1121219b46a544eb8e621cb40df8055213a1e6434091070853450c6a5432580121cc4397816f07ce464c0498d271ae205642f8875517c240542e68ce5007232f42fd861b1aea097611d80d1837e0154817909c81271cc439680bb01261d546958d850bfa00cc0688d2b0012) (ReplayFast.packedGroup 6 0x17323e6c00901c632923d5c2e51a32002465281cf06ba0d8c6688311061e409c6ab908d0f561f6a3e4cd19001232940e7835506c6179c2f48f871b4e453c15a8b368f570c5c3e647a78c321cbc39687010a0a104c21891171b011e2e1ae83630db60c448384755801232943aa81cf1a311d5600a8009194a1cc4397854f0a8e15540e981b91b0233440b8901b0c2e31d42e687130bd2369c69d84f9222a139421f8dab0a4614345d442cb9a76364c0048ca506ce15641aa854717e608bc251820105951bf602585a7243647fa0ebc1d716d6057458246d382f2081a33ec01121d5120600a86fd12cd075e0af816115fd009e1b79284802b005401386d311f9008e2c4875a803b1dcc9114015802a009c47e81d7003a008c26080b90902232c3aa86711bd6132c33e8583014a1e2a3a2c77303f119f6013867d11f917161d785c48beb0cac81645c987620a347df42618ee609822e2c32b1f1916de2db8e5d03aa39b22dbd0b703963b92212c1b903a63b5a00ac015116d0f9687083e5039207340da8eb887cb1d140db8bfe802b009c47e867d0bea009c47e867d07ca0b2448188c70b6e172436c8015031a171446088ef11a205e435d8661084a3a722fac015004617d239bc73707b10f961f2801500463f242c280ab0926422a3d2c3ab20b513ae40e833d0ee645c21f3c38722710f9627583e707ca11523c5c02711fa3f5433e477b801232142728c9c8eab02d446547499c8606fc72947459d4a06ec7714473870611ca394c37f0df7364498045bf8ed23f9a1a0c3410e75075e2e285bf03ae19e2369c16111b5126e146849a8d071dcc8f7467d82be22f2333c38707a1075e01388fd116e05840eb88db08ef0ecc33341d78e9a163423b86fb0eda075a333c76d2619075e0af88db067a075a31ec08b0da917d68f680ab25f5176e25e84611e5d176636687730b4114d636988c4850705e41418e528a4f022c254c4bd255111f613f8bf882ab0e540aa44738656476a194c38306510fd64718649113e20d423e43eb871e0b721f4c37b1f3a1af2194c29d06560b7212ec29d06560ebc18741d7917a2f4c484416d8aa21662013c0270e560ca40eb8775163e05b20ebc0270aee075c1a98fdd0c82002c46041d788e60ca429a8023003a009c05c84b70aee1cac29386250b8a16fc1f483eb03ae157433c89090b0e19b41fa88db08ee317c95888ad0c8209721fac8f5121219b429385c50b6e0f9c2d180590cc61c1424088cb016a379c2848df286534c7c013c32921f60ca4863832907ea17142db865f002a149c4eb872d000a05b40eb85730b12009c23b88db116e0ecc081875f0e1a04e21fac13b0af2075a194c9031212149c2e285bf0cf20ca41fa85b70cbe17d433685db0b2217644eb84a9000a3e6a2fac593121219b42edc9d71eb912a60048367096e189423983e707ca19b46a58d2f1b0a32642ed864904521dec13a881b1f7241d484343f58bea0ca648185c50b7e19e42db863d07ea0ca432f83e70cce275c7a78f3d095237ba194c5c50b6e0ca47b686608c7b18f41948641117a4d7c44b8f75251a2422333c66d121118f685c88c111b60a24474890913ae4ca2305c5870a3d17d626384ea8bb7192432589728bb30d4c1aa816c8a6b131c470452787ce0f9422c84ea8a03161c29044eb88e6133a24ec3371fa5126e1d8908488ef057445e4473884e16fc2db83e707ca18c4237c433089210fc78c44298b161572212c9030c96231a1fac01d165d0ca62ba934282db0fa41f585910b2615720b5c16b02da1e12192c57124f24d7a12ec8790d2d08f61c183d683af1cb42c48f9a837b3b7475340e58b6226d2068c37f0c96159439d407584fe48b2039c03f07e901662bb9092807b012c00485ab22b500260b7872f0e62002401e83e50bee320c89982a900e6034403a8d0500b2138414787a719c203946ad81bd212e452a0dec3e50e6215641b4854f0a8e32e40de8d071d1235a20deccb903ae34fc8b0868b1ad218646b140e581a201cc01e805909c20a3c3d38ce100ea341489980092326184c30b8d3f1ad206f465c405981a201cc01e9133001201646ad91930c26185c072405981a201cc01e9133001201646b1861b0c3a1864072cd3f226e10946b4405980e6034403a8d05007a44cc2fd8c83055217dc004872b0e5a19ac0728ce103ae01644369025201e0ca429c83bd0b1a1de46b640e580e6034401e810f0d06357a03ac07301a200f464182a9226617dc00485470aaa0b444e38d6709fa30dc14784e90f4e33840728d5b0ba6452c30d861d0c3234fc89b80751ad1039601e8c8305a217dc4e385470aaa13f489d862d2265034601e825d08960c9411e80e5007a320c06882d11eb644cc2a785550da645240ed8a1d143e14ac09c8ac684bb034401e825d19050c9611e803d1906034416882a9226617dc1f280090e6215641b4854f0a8e05bc1928429232640546838cbd1d1235f2214cd4308a20952192c23d007a320c06882d11eb60aa48998009064a44ec1478451091e2f8402b8429197a18846be9087105e1e8c86a4429987600bc45381c31d12319c7248d7d0a0a18646378d74864b00f464186d301a108f601e8c8301a20b448998009047a34248c986130c2e114412a8d15227e44ec2708424847b00f464180d105a208f4680844b04bb)) (q (ReplayFast.packedGroup 6 0x1aac27686d88a53161c3d844f7871228ba257d0e91ead10f602289a5081a17cc3a54015802a363a21bc0151b5110c600a86c6883f00545e043f3802a2b0a1edc0150d8506a600a81a886bf00541ed41a7802a069a18cc01512cd0c3e00a8c8e860b00545214303802a0d7a170c015177106ce00a81b2859b005444742cb802a107a15ac01510c90ace00a84f684ab00547fa423b802a429a0cfc015212d042e00a810a82cf00542e64029802a00a20a2d0090b7611a2049c58b0de21d6a03dc5ff0bfa366a039c0090a0a14242858ca12302314202fccaf112d00ee0e680730076017c004807b099e10fc2198c851296322203dc70f222a00c403d85e91296461c3188617028a024c0e781b9195905160a284331a0105162198d4f056a4662049c36306ba185c18885550a9e147c3968b5504aa2d4459f86e3012634546668145197501ee0b381cf00f6133a0b3c5550e1e151c27c800906c60d5416d911502ce067c69981c9887e133a0cfc03106ba1cac1b182b5240a471c59d87d1229a4064351852d157234dc59e887b125a45cc65841678aaa151c27c872b1a2601ec8e340dd8012072c0ea8c8080f710fc67e407380be00ec039807b001232446848ce503920d541ae8ca707a20efc5a3407b86ba0d8c03d910502ce0c4203dd17302ce32f46be8ce500aa00246488d09039247ec03d4073802a0024648805f1a1200ec398872f06ba1cb41b181cf0062037465e805500e6329c0b38d7d06220bac03d8951168a1f5c80b92051af2067c2e6861b0cda35d20cfc72b1686002464880310b9e17b4837864b1ae1059e65e8009192200c468481cf204e319c17487030ffe35e2039c03b00be037465e80091a1232440e7835d06c61e2c6be8073204e319c18791e280e7017c684803b01ba32f40048c91039e1e2c6be872d16aa09d486987310e5a3f0403940dd899e0374653915102e240546848c6700a600246488031039e17cc6bc8971240903760b880dd204e4054267843f1a4e17cc38e40dd801232440188d09039e350c02b8ca700ee1e6c3cc901720ea48146bc8703223a35f202fc1cd00be00ec0048c910e561cb4018816719ca0f3c3bc87110e1616346bc8d7d0bc208c46a191551aea181406e8cbd00aa06e4038879b0f32405c340906f033e07cc119829281bb153c2aa80dc8463015c219916882cf059c3858d7d220a350c0048c91039600c44164167997a1c443858d791afa1a943068231001232442f08cbd00aa09d40e5816706ce0d741358d750476441c59489490fae10fc80b87411a4e494431a8be1059a35c2118d15503f6350a0e6c449099d068600481c703a631e20c1c0090bae174c64e40dda34203720b1c1cd036a32f206ec5230a3901ce0b18d5a80db10dc267405f8e2a00ea02ec009195206e463e403f8ce219b45c1403b8eaa03746ab84330076360406e8d5700da00fc38685091b5500fe01d8d8101ba355c0368b51007e367c303805d105e1f740398cd100be067c0a2c72d0ce62d52039c54f0aaa406c290405d8c1e104c668805d203631d201fc01516a200ec6c080dd1aae01b40048ca50e621cbc2a7872b0aaa18444a98b530e2617346d385cf0bd234ec01f88290c1e334480d8e2f0a5100fe01f8fdb202e01cc35d8182807703746ab854f0e5a155421881451b3e00ec6d5851f0a1219b45d7403b801232940e981451b3e03746ab806d086218040048ca50bae1c1c3158da710d621a480b907500761ff42578c4d18ea306c09680cd060a018409385051629051606e8d57086218040368009194a1cbc396814519a218740d083030e0e1c046d3850503a62c548848890834303746ab84310a9e15546d5851f0a121d545a841458862002465285d70376017c0a28dab103e442488e414580be002465281bb086218042eb880b034221a417290750f4d03763aa82b31b56153c1ae83630aaa0b8469d80dd18ea148c286851d19a20c64178843f172d037617082b31b5603749158d8081bb00246528d3b0bc600fc036872f0e5617fc21e81450462418c6d38c4d10d60b4c066812d1fb60374039804109c2357416542e185c218546c0844905660b8431186150e323342170c2b31b560024652854f0aaa0b846c085d707e6207c43486810f0631d429190f90a3a33423c1c2b305c20fcc03687192076334238cc009194a36ac6c085d7103e00c443783171d8d0fce17084491b010b86398872f0bd20fcc80442b3899e0acc6c0861f1d161cc439783f30bd210fc69d42b3a04e31d40048ca5006211240e9805300ee0c5c43785d710164414668406d8012329468c81cf056636042eb82e10f9a355c8138c750892014c03690af19a10b860048ca505663604170910501c6355a170c2b31b561c646c08d19001232940e78cd1214a1e2c3eb8441202e34ec827925d18990ace3d5871b002a1eac6d58d19001232940e780310e621cbc2f382b30b9a32cc30b8d5705c23342159c7ab1b5634643c18009194a05c466882eb1d122654159843f189a497469d47ab802a34640048ca50e621cbc1aa83630c2638bc38291170b9a369c16d82b513191e0e3e987ab0f92355c28e835d06c61e0c813871e8fa71eac0b887c91aae405468c8009194a073c01885e70bd2369c69d92050fa2406435147c9802a1eac0b887310e5e1f346c086170f92) (q (ReplayFast.packedGroup 6 0x1cb466747b787720daa3d2c275004a25b414489428ec30a6c6a246ab82e205bc1e8c1cb0e910f2e417802485d70f2c45c82eb02be23e21e5c3d107960bac47c43cb91661aac3ee83b111920ecc4829303115219bc392872b0faa23541cc85852642233414d8d0311863db447284c507951aae13a801d11650f461758236857f0c7414d82be87971aac7e243c587620a3441742ed8b121d82175c87f04d508de47c816111ad05b605a8671097a37aa0b1c335193505563b58270824315240b6408d8b0a0552012c16306720f64012808d069a058c0ba816f06720b6c1d881710e1e0f943e6827b128d009604683af02c60d340ba816f06720b6c16c8025046e05c4175870307b1009619c8171003600940b7812121fe03c4911870f07ca217c3fe42eb878a0bb41758e1c85db0bc41768ea4878b3b9c1768e22846f02340b183af12a20d340b8817502de0ce416d90cd07c9058e1e5872302c602341d883b3073209ac3ed83d112fe25a44b2897712860dec14d8565032a1ce41e288971eea200411b875287a31f6c04683b107660f443d2899287a30f2c1bf87db04d6058c04683b107a226044a38985053605e418f8fc310c90f463ed87b7032a09dc1e2c08d02e23acc1e283d08f6f1f6c3db894c87a31f6c1e58163011a0ec41d983990b8e170433d83d08fb7058c04683b1075e05c40b7896b1316260c4a8827702f2399473083c50e1e0f921e8c5c70b721ccc330886907a21f6c7bb43d185360f42434c7cd0cde3c143878f0287a31c8c1e847b787961edc04648658aca414a1e5c08d07620ebc1d983cb132625fc4cd87a59312258c0b8816f04ee06540bc8e40879702341d883cb130e007443443cb9a921c941e547598ce602d496f43cb811a0ebc1cc83cb0eb2488c3b9897b1b1a26623acc9151b1a243a1e5c9910ee621920b1c08d07620ebc1d98163079625ec4e989911332261c1bb87a4879702341d983cb0eb2488c4924759879602343ac922310d30ec44884759a6060f2c3ac8865a446244a3acc723011a0ebc46a88a9011a0e6414d8d032446243a1e5c8c30b8e16e40b186610b8202343ac83cb07620ecc432899313021f6c93f4865811a0ec41d783b30732219443447a585361e92434c37f0e46266c4c4829b01a2077c83f48658b8e16e433085c1011a1d641d883af10ca21ac93f898290cb4afc06847b785361c8c1cc83d19a0635221e5c16304d602341d883af076625dc4e88997130a263c4e7829b06f61e920b1c26b0d6e02341d883af07660e641a687731a621d1c2d0858102c625dc4e88997130a263c49c89c1136e1c9414d81df06ee1edc7b941638d6e1dcc2d0815f2446242a046c08d06aa0f5c1e5833d011a1c540b1890c879702341aa83d082c705c40b7816319ca31f40dd8ca882c705c40b781d902c63242046c17302ea02341c4836b0a921aac015408d90ca02341c183cb10d2219404683cb244502360b98175011a0daa432c3d1070e21941ec892b0eee4d823e6c17102de1f32432c3d110ca0e1c1ec864b127a1ddc0af89ce90d7192c4cc486580563ea41c3838310ca0f2c91188699226243c0b78da5121921960b8817502de0f6446688bf10ca0f9418f88d50e120c42432c8650b8e16e40b8816f0cc239b475d81b51dc92196494826b10bf057c4af484b8e92029e0dc8ea4811b004c00d80210276029c046482f82e605d41c28fcb1f660daa1fac33302410fbe1f783f484d709ac459482da222133a415c33d070e1cda2fec57524650bee2e385b91eda0e4432f8fca84d722fc13588d7217212dc87f8275067a0bec47f88cd06f617042dc817102de04e473585fd0c624ab42638905219623922fec013004a17f2135c26b05f626441b7839f12c20c8c144882b0af2057449e482ba55a4a244e945fd8ae615e4084426b84d6233419188be84d70ef446688250af24ab4482839f06ea05c4009817302ea008445f8289250a0fa440888eb1eea0544997930126060d341aa85fd0cd609ac46445cb8ae64ab223ac5730b290bee3b885770b960e54958882b255a16740a984b709260e542bb8771256219040b8801b004202e423a8ccf0f9609b491188d7120a0bec464482b8b96279c0128cfa8b9722cc2e593151049172e3b885771efa4ab42e5833d104920a620884ce8d97385470745cb8b82004c00d80250b9604ac38081330d960422412c8d71043057445c481b823e40e240cc5671017118492c4803915e498a3ffc77124911ff60b8816f1cd624a23f9c4c70b391f7609d872b072a3ea23edc64b13211f5609d83af070e3ea23e9c4bd24751f4685a8a310c9228e23e6c3e5128502a600b800d01511f2614e832d05b91ec639185690f5112d620884b483df07bc83347ab84f241f23d3c76b0c691e2e2c387838ee216623b7c4d3251d1d7e02f86bc8eb70abc67f4755867604ca38cc5890ede0ecc3af46c789fa312c27c46c38b0a4ac42d085e31b8d1aae320908a821716242bb875f02161d8231ac57925fd18ae01881b900aa2ef4898460f8b1219fa176c2ed05d23ac2175ce2305d6385a303c4bd1ec917f61a9910f052e0e1c05341b18baa01540e38db30361005604080410029178e1c98b270d8a3f743298166821718647ee8637021510ee379843a8bc3079c7df834d0451175e032900a8b9f18dc30d81668b9b) (ReplayFast.packedGroup 6 0x27543d388f4885f23d41ca88ff0afe0f741ef877113ce425436092b1085e17b478f83cb1206008c04991e4920715e44e2852d1efa273247fc57f099d23361ee83e1119923d623588f4907f0f7c1f084bd107e498a192c649064923d647f890302ba24fc47a86091281240e0ae893491ff23441ba857f07ba0f840ae8933126a238c32484c324f10c961ee83e109860c9247ec8e31a36225a475c28106ea12f43388f64919b0dd42b6864924f522e625e913c8aff15fc45c8609120d22e62bf87711172167426388e6917323f42ce857f08d61ccc1ee83e1096e23ac2d188cd1172190441e8567106611e247ec7710afd23ae1ef83e111b223ac47cc83f18bd23d61ef83e1097a23be946883f8cda20fa461c91913424aac49748518af2165a2bfc9011186214426390b91202230c42888e50b1211ac39183e307c224644d483ad24c622a43d8888d134215c42bf485190a223ae25e88e690a30f8c1f088eb133e246c42888cd11da1ec441e48eb8e460f741f183e10ada23a6404883124dd230e48088c30fe60f8c1f088e70ada192454148e58aea3fe2461c76b120e22d40ae890106ea0f8c1f08c5f115222643d888e3118523863b587f291af19ac569485185922144468c5710ada24d2428c72307c60f844288793119b0f7c1f084b10cd641443368906919319249af4803875a201c401457f8afe24d4164899e8aff131c5b083f72172152c2bf892e918722ec47688e701e62d842a58c3c82170edc08548bf896e167245cc9011a6223b2459c383213518ae178862a8157084c05543eb853a0faa452c483136240aa446c3e107c61ea2433c3950b0a342a42fc48d16dd20961b8908290430e547c947499e2a070c76d46c38a1a1424712467b85123ba22f1c047068d173e1c881528b8f079c13945b986ae3eaa240c76b0045111e9338874886f12f462f866d114910c6426888c87e718b426743e59c4a14247134001888e00021edc6a523a1004e00988d0802b004c00a43cb8026173a1e2c0130bc50d7e00986c28217004c085431980261202187c013086d0bee0098cb285c3004c21842cb80260f6a15ac01306bd069e00981a68567004c18c426b80260c3a12ac01305c106ce00981b2846f004c15a417580260aca0b9c01304a905c600982ca82df004c43341678026059a014c0130051016e02d913481bb012c3ce40a794ea00960ae8a0280271d240128715117e05bc0b88013078a2fe2012c3f3046e22fc009817102ea009418880a702e603741e54025802605c445f816f07ca1d2438782371fe609ac2dc801302e222fc0b783e50e921c3c7f9826b046e009417d8892814f004c05388be87e7004c0b888bf02de0f943848748846f171c1f982368b8f171c33d88d68b8f004c41290ff0b8d08de1de82368e931d241e2c8bf050a0f120b9c8bf02e6245a3edc7131cc11d2645f801302e205bc5fa46ab8af2437233dc01305f600922e3c74911f1170699b81d303723b422dcd04d1241109632584c10aca3de21f9c26b264620821e4ce6f03723af21e0c3210781092e05a81df04950f1e5eb88e085db109472881c71d350bae3258f7882e70c8448a4021898e42e200dc3b905d9004e009801b11ae0f0c1e483cf117e00847d485490aa204ec45c815f0b3223e2010c17119a206e43ed401b80260c6c1758275073e23fc1ba83bd0782204c44c882511fe0dd447188e51eda230c32580d11a2e23e42b488eb0c6609aa009c0130d562092009c2eb11660f341e38013119a22fc00d828d119200843b689048043171c2e0817102de1d3433d866f00423ea46878cc3036e325a010c85f1a2206dc662401b91fe171c2dc86611186192c0bc800510d23ea2009c3c7079a0bac47f85c70b7205c400981730036008447486611186192c00283f310d2343466081b7117d23a61e383cd0b8e170400981730036008414688c90eda241433d866f11d2343c68883f291d3232445f85c70b821d34337867b038605c40098173003600846618cc507e522ce45f817102de22cc470cec1037239ca459c17102de2f5a3a4c15f11711aae11b826b264622ca053c17102de1d2435580a691b7169c02384fe91ab45cc7ff48d18ee60e241af48cb8b021d2a40bc3a124c60a2440b430b8ee246fa183c30b060e0daa463c44d24b90676168819c8b87170c331488780d6221a462c5f7138d2306225906486271bb415283128a7f15b4230853e917b193c62948b78e36445c39048a7872a3f9240fc05321e6207a093c011001a049a447c56d0c92176c39d419f9f76067a0d3c32f034d1aae13a86aa85f70bac17d40dd81ba2f7a444c0092469221e0049202910b15cc953481b866a206a43ec38518fd17d61d785f486070d64181443b8ed610ea43dc171202921b632a893a90d7002463c486980123252432c0091911217e0048c98905f002464847fd801232823eec00918f91f6e0048ca4855f0ddc15741a9803606a20fbc20103ed069e1da81a685c30cbc17042c380120b0a3eac31b1ee10c0e1b383028f9b0a9435a47a58eca15f2138c3b30eda09c22e4cbc90b4e14d2085c76702150f1617585c90f4a09d417d8825078a23222e4c7a50b920a0446b45c9870a09d47e586410056172417582fb11fe22e49af88971eea4c0c48245c982e605d439683b306d50f160b885c9078a)))) (q (q (ReplayFast.packedGroup 6 0x1aa41cc83b114d62a8c52481e10e4a077c54f815f140e4c847e492b114b6022c3208d6083c305f44f6833d0d522a8c392881d076229241d2843d04ea21fc52d829b1a061fac125417d93da10f413a8aa102fa2a8c0f085f514f205840ae839f153e281c9918ff714b62a5c3a583e88beb0784550817d154627b41c292c5153e057c2fa41e1954205f455181e114f205840ae8a9f0f4e281a0f0caa1146a05f455183b313da11dc3b68a07260e057c0f08a5a8beb11dc50341e1953e16247c192ad152e15d49798a8e82fb27b421e8275075a17d40be8a7902c22a7c9918a5b03c23fdc54b88ed07d107860be8297087905f62fa89ed087a0b2454b88bb153e4c8c52d86bd112e3dd40be8a35051a204a0bec0b113da17d41648a9711762a7c9918a5b0d7a225c7ba93010e9e181444e87f711461aec1bd8feb01b205041de81650f8a0e1c1d6872311e24c44535829b0dbe203416081e102fa1d0245dc5f5075a10f413a88bb051a3db45248a8f0cde4be245dca35075a10f413a864b092122360bc831f1ce5204e9818a488beb27b4503815d14f2057c54f8381087a09d485c833d096e17d47d68a1f149219bc6108f650c522a3c2638a848beb281c0ae8a7902be2a7c85c84b7087a09d47da8a348b8b171481085f4887b10f445d8a7902ba281c7e4808b13da4aac54b839f111a1dc495886350b3a190455184b709262a3c931856708c24c5a21ec8bb14f222344f688df2646296c4748aa3087a1d2e18e874a887b2a844f6888d11be4c8c52d8579087a29ac14d88e7117629e41cf8812887b2234474843c91e73dd45e648e993da223446f932314b622ec53c88e911db0c8c50f48e9917629e41d08aa113da223446f932314b615e44748a6b0536204c473cf6d07223fdc5478f69152e15b494e4813954227b444688df2646296c45d8a79146a0a1c325882507d2204c50f8a97108a239c36948e9954227b444688df2646296c45d8a79066a23a47fb8a9707d20a2450f48e9954227b444688df2646296c45d8a79146a0a1c32585ad07d23b9435b8a970cca4cbc0798d3491bf22ec53c815d140d236e94088e291b30e8411047e18c961f8245dc88d21fe27b2446ca9f111a22ea2dfc3b30b7d223644689ed0eda488a446ca9f111a22ea467c6bb0b5922fe327885b1e7e1b52446c88d14922a8c54f88d9146a233c55088bf070e47c450f8a6b0c960a141d38490919f22344678a4891b32a8c4678aa1117e3db454785630762199c7b68a8f070e0ce48f88a5b14d619241bd8d912579233e1d884f6917f057c503488d953e223445dc16114f122d633984bb22ed223655183ab153e057c5039303115222644468aa101a228d47b68a8f0c92131403a8a1e911b1dcc91189ec8e9710ec535458f883211622bfc1890516236a23dc28d06723f4a21ec43b15450c963bb91ee816302c40af8324854b0a946ce442f8dea1bac0b343e38cb21d2a1f0c67107524c121efc11b014102c60588325864a23ea1eec50d1e39088668f8824816322ec21e8901116a02c41ca85851f922364845801d0ee60cf41108736816310bc2bf843d117e11ec4e285310a56249c4d989cd01620f7c0b0888c8163105c26089c50ac20c941ee83e307c24c747e480e70116028405883eb099620c4690880888f710f42bf88bf119e11ec1afc76501264ac430d835e88f7058423d858e86bf0e543b28093056a18dc1af48cf8eca0f7a23dc47b119d0f7e95883dd07be3f244d28f1e918704747e480a18136028401448bf93aa270c2958161117d15fe21e88c311be15fc49148e781164cba2bfc2c90afd237e1ca87a52556249a461c4e1087a237c698842f1185237e49182c9085e269a467c927123a09c4295891e88f7163c23b89cd0a56271221ec47b119e22d4164843c919f23cc29588ec8b1f268c29589a088f722d42b2872307c60f8423d8151171a0db435b8b070e7111ee45a88ed0aca1c8c1ee83e307c2233c8f692fb011620242c7883108f6239a467c5650e460f8c1f092ef119d22fe4e48271134d22363b98765135102c61ee80b1137515fe0b089a6887b058446c442f8982237a1f5c3950b0a10f4046804901a610342f788a6865f0cbc1f543258afe0c94217888d139a49844e490510cd622fc47483e307be0f843d8883d096115fe474857f11df14b426748bf885e1ddc45f442f91d20c9421789a30afe14b44ce48e991d210bc44689a90b962682474c88d11da241c468c5891f052236468842f0afe22344ce48d18eee167425b83df07c223ba446c3df07c212fc477481f8eee4cea3b3c449103d130e2328166864b1d9c2c383250af2165c2bf84c8864b161c3b388d1085e15fc1ee83e307c22234192899d133e26a42618609134e1c8c47443258b0e1d9c446827113762504192890513a90c962bf8325136522362c38767111924162bb87750b312236468857f111923462af88d10b312236336872507be0f84446883d009a12c2468c42f11a21dd4497856f133d2346468893f0ade26e23b3c5870aea1664217877711b1166e2cd8767263105ce0b98029080613ea481c03b0ab923e63b881f891bf0f7c1f088f8885f15fc46f842f07be0f844738575255a241c25f88f891ff107480585b1001a102247ac409214123360349008907f003490e442f873e20fc25e88cd085e) (ReplayFast.packedGroup 6 0x3a3c138897101f627747bf89f31f92193404586d492e303ec4ee89f325b627c22bec28502f23972083c3950b0a3f249a4931d0afa041a4b6d01f14f925ae1da909a92c319c44b0496983be19bc13d892d816a4c2a48cc64d0da9203e48c80288dab4a3440786d4925709ec7a8492987023662461c6490c9a2b52459c35718091a4e80289f883770e440dd4691925624a211dc23b125914fe391853e85ab1a4c34842c785aa0b1a3bfc3370efd221e08c88c28d8b0ebc45942a58dda0a920f0c38303c116ae2d588868b9b17cc2e641a98d8a06a20fbc72303ed01d61d58074895f15cc257496781f628c2358c6f90d6125963b2809292c7023c51648c9955e232456e47ab86e21eaa083cc6d1fda041a4b0c27b0495257e1c08d94897712ec53a495d85421b440b341918322011c021808c92b71c2c29241b1888206c2497c70b0a4510a6497842892b302d4527495783a639924aad30314e103fe07f80c28c571834315495383b206fc76b493583b2072c74d41bb9502029449a40ff81fe3aac0dd8ef092a307ac58d44298e5a10a237fc58b0dfd02260f48088922b24540ea8f88929b04e406984589293030c0e781b91d6d251e4a381cf0386393c2728e44928f399c0dc8ebf09ca3ad24a1c5410a9a128a4a0c5b1239924fe2ab892e927b1c7449dc5b50b7a18c2345cef30d223d243458f4e8d231a1c3488f4a87fb0ff422c49398a86196c7fd851e926b089c4e38933845a17c4113492f8aaa336c1b5492d8052027c044490183d22402358c42f0d622eea495d1c90c2e06bc8b549299fb21c2430b8d730a49249e26a91ca924b0a045084923a1da417a490c61f0c26116a48fc4d50a3e01a488142e18b020b8248ec5230a3e047473e491b9bba04d21b9c37506e6282a48cc13d1829245e024813087c70d34113439387261b241f146b58d6a02740144439887227aa3dbc72d03ce1eda47dc91711f6284a48bc3230642294248aceb7037e3b82474c11d0232027c7e446f58b0a1bd447483c4922740fc882881a922329dc53e86bd14a5196e2a1921e8cab196c32a81668d6b1ad4014490f8aca158454d4217962e085a1a3c34719061162169c71705a61c7a163c009058d24361d083ab16ed241e316862f02cd23a637587031175136e26d8522914f05142ae46b5847644ba173d10505ce3efa32cc8a70cb2194c21786b502cd22ee45d88a68d6b136c35a48db81320a7e08e829e813f026404f477d97362e6435e8b8a81f7163407d8ead04e2163407d8ead11261e343be483b866e31943668261003a086c7f9477d81f6057c4fc858d1126058c05a877c88bf117c0458088833b065463940fb9eda03ec4f4819d1d1e0a341d8827108f613dc4f984e393c20eb44f8837b11b503ee0ce878d072205447b68f970f8a03ec0b08a7714ea294c2718a7d0b0a4c747e480e7013242a447887cb00521d1c3838bc289c7131439186490d7a225c44f883508f3118427184788f9700a45e1870b11e10a7e08c8028833b20ec14f89df033a3db44f482710bb227cc1d589f1098a192403a89da833b0a7c4ef89e11eda27a441d839104e227cc48387731a62161498e8fc923de1d1c3e592b107b223a4389819d03560bb44ed4907920e27c245ac3a9016a22d214fc83b067a242c41d874b053e0264478490b8232039c099429f8e963d7c2e780e70a8a23c40f4914481f703ec14f49098ee64a52478d293005120ee74787c5053e3a3c478890902c220ea484c7c5121120ee7b683911d1e05445208671107523c60b08e8f0f8a0e440a88f6d148229dc5298a7f11e24c0c53988a911321af453e931d1f920fac0738099005204745e18417026e1c3422c483b948229d453e8a7714a61af405a84bb08c220ea14fc0f1053e4bec04c8029023a1d52484d31d1f92039c04c8029023a0d7e378835f0a49241e1bd8d989203026404485450b9d23ee18e8a1491e314c453b48ed839639423bec9f913ea27f4506819504fe4c0c3378d4c8b87033c3be88a70b6a170a474c019001a041a377c5850ddd239e955817107d615dc3b883c52412163e316858e91bf4c642ce475d898e0fdc22a41b383661d7204fc09f00511bbe46f83b9072a04ec3958c170eca1bbc2d092b10d821b2407282b3060a13cc06782a71fda0232377c3950eca168465b82b50d821bba46fc7650d8a0f1459386ef85661bbc3ae46e98dd20aca45dc6590ca6059a44ac6710fa5220e2da90c490ab15d42c884c71205214e38d88b71e0e1c82409c29b190d2036336824a8f8b0e446b5478d867a3eb23c4d0d711291cd67d786bc893b0a3424e46058c0a1cd210bcc8309450836106821706d51dfe07881328e9703bc04f8f5e8dbf15a468b46bf8cd64c9a06dc6bf11061b7a058c0b101b51d06058878c8e6b02c442a45af816216ba36fc0b110a5181605887888beb02c43bf443d8ad21aec67f44258d6e1cd2157c8990e460abc83d424b86fe10920fcc76d208107861d9876d25a505f60be81e114f2058454f815d140e10f413a8771256218d42ce864115464c649948a8e83c305f421e81e103f22a7c0af8afb140d07e621e81e1051a292450f89ed02fa4c54535819524c22a8c337877503f215dc19e887f078a296c48292090c5a0c7c307871f24ae3af20f0ca3502fa0e244f6843d04ea1dcc19e881d23de)) (q (ReplayFast.packedGroup 6 0x24d44ab8efa8f13254c6a08efa8e0313144f445b5942a1e3c512407580ea3dfc319852b13d514fe29f881e887316d42d8870080eb05f441989210872057c1d4897101f609c43c4932125f6022c07d846b0fa2131442e827b147601d4507485d94722174554478993ee4bd45064439906624843c4815f04e2259c50193210871259e8f6815f01f628344b489f688732a4c5018967087209ea4cbc64b0df51e26419892101f609c44ee896913e509ee0ef827b0f12034210ad303115222b445787ed0f820852419c17d02c220ca4c6cf870e3920ce419892093133a3c8f68df0906703ec7478df1163a4c8441949738c960dfc4cc4921947a20ee4ef892101560b24523883b125b03ec494c52b02f920ee49080ab01e23d7c04591ed148a0784527883b0fa21b5241dc92110761ca2490c16114810fce1f9871c87cf3e3c2a380f102760cdc1c183af053a0f9c10691d68157057c4fc408398d2020c05549058f1e28fa283c7930a0d1ace35982a691a32ab44b08ab691932c3c4b08afe9173282c12589f6906729f44198a2c916724843804841941603444fb45078a0e12c241ec3751ec907a60f4912e906719c412542ab86ee0ea4155475182261b8c3a8481f875247da0b9c57b02e51fc60df81d91b6d1fae60382048d4f19c432581df21a21a9c3f546f3838e37421dbc3b70de60cd43adc117198d1a9e1bd872311321d6a156c56925ad0aae0ef864b0e460ab415581f70d4d0ab639192dd055a30c410244c3893e40cc20084c28fa71f4c74b81c71c9d0046008800d02551f4e0e981b91da51f0e3e181d1036e3b423e1ce93038a39323c1c78303b6070c768443f888a112421f47839e1e071c75d4743809210222d2c5a516061b62339c5b108390bbe2c0908a85c70b8c5bf827f1691049e09390d8849f019c09b4215875a1c940ef8673016a1e14177824e819f033c10a44d9931a4022151c2a301d61362394c3390712319436688b2869702d41a546c7866a4572356c335026d1a9e13d92e88bbf0a142ef468389aa1b1a32bc58112e512d625f84b4856b02d43388457259243420f7c3b90eca32dc0d982b5069e195c15981ef02cd195e3b286c1209506ce2dd867703650b8632b82e086e30dc43944191872a161495b81908c0b0cb406342af86ea0c741578ffc8bbf05e472f44b38e4a134c8308d38868b0e846aa41e585360c746a2415b8cde0a0478240c9816a09fc33884bd08c219242b6872307521f4c259883d10820d140f181e5106622643d487c30fe212a493b928302b6092401c85df0d4e03240cb81990c090a963b282a48cc70edc67546219a2e0a241908f9c87830a241e044e3897a49da063c29d018d11fe6dd81388873022c97d43c381d203d4014435989e61bcc19a826b0e350a9660986f309e60cd42a585410cee19d415281670d92360c3a142e385120a04598421193de11fc083c9e90422041c171890513e219242b689d907024b5a171c10704e227ca108c10702eb161c40f410793d205d408382e306b227c43248777042241044644359820e05d4171863309c50b8e46889f282eb041c0ba877705c627c432482112082276449489de85c7041c0be81750e4a3b6404589f10ada192425e88b913d505d60838777044e27cc4f589f10b121c64651905903c21924171810520d210e41ac81751bed0d66082906913c210e46fb86bb0bda37e2113d30913e5084633280ad13123722083c9e91a62168c320877500b249841c4810713e61b3434181050cc641044f58783097a02f433f866d042242441ec83590e26276c49689970116089c82a87ad018108462a885770eea0f142d1865320820e24341805924c227cc395821b13b608443ba86212411084618d83c304220a640be89e305ea277a310c62d0e3e1884735466387121a0c092810700b21b3408286c124c227cc2d185ed01ca198c05689890e0218e431b87830aa21ab4148866d1b5e372c286892c8d5b0ec461686ad00321e0459641078b4619043ba926107123b640be808b020e1a0c820859d096e27cc4cb8ad90eb22b924cbc4d30ace1c94405499587020dfc55649058b0e2412496cab315b62b84562899715e5232633683ad260222a444c892d1191230e2b692d69173134c40545db8ada176a0c2c1850051223e0ef82791f0920560ef827910291afe5f3885a88ff27bc23f86be8f0715dc3c147ab88c219b445c447f93ca27a405b8f6b011611fc4f88375111d11fe05b8f6b011618244f984bd08c2317c45488330ee2279c95889eb0c8211fa394c7ab25691afe4f7899513d22794399866513220dd44ee872913be12f49968f650d7e27ca394c733118608cc394829313e61dac78049998cde1bea394c56d0e66230c33789990e522b3a4ccc3751b3126564f789f1020e02da496c461097a265240ac67312591eae40a87aa88db0ac423642ef85de415a4cbc27f01c237fa4cac0b5227924ae25e892a932715cc27e453f8f8614fa0f6c35103da29924c7c98f0839041e3b8810693230a1c4ee443f887e3c824c7c5d7131b186c882826c9317277c14089e49313276404789dc930f1dac99849858de212024afc95f2519260e04589818c96034486b86d292ff0e0c8f748b3916609824b5c1ed12d50cbe366832e92f70e2434146d3850a1b4a4bbc97113d125ce3b98c6c92e3) (q (ReplayFast.packedGroup 6 0x29f40c8c6b30b7e1b240be80fb03ae064411a89e10ee64c6425d89da8d9316fc2958d3113d51ace74785dd81a23fdc07d892914ed16fe48480d08a831e34068448b810e27ca196c391013e3e9a0fcca6f12de299a0c2c38b065a25ac2a0829d23ae2fdc0c24087891607e46f8408183d20204043448b82c207e424580fb01a23a3a245c1f902fa3a3c0688ff70a5629da11ac97701f603420fcc23503f2122c260c0d103ae2782245c23509161da482080d10dde3dfa25dc3d7098241ca245c2a9046a16343b6904101a23dfc4f884c1070e276c6c383d7130205e404580c31fae132a1ebc0d113b908d611a85bf0e660ecc2ee84ba846b1acc4ef83d70d9203ec0be86b300ea0e144f88f6d091627a4324872313c20dec6658897113e1db443c91ef046a278a364cf7f0d67497c1eb457f87661db4927427b81a227c44ee827b01163f5c6bb86cd13d50f5e3b683b30afe0e1c14883d68aff03440af857e8d3b307c48d46478eb2299a31ec0b5149917767d8829089773dfc40e84ba8b9302d452043bba1b636ec0a740cf8776033a2e1c897087915fe4688aae8383383470581c11c25158e08b915e8ac314f425843a391321ed41c0935f028e190404591fc84fb24345c083a31729024e378891d012509061b7827d253508d63dd83a90536115c400823504821a72298c649063a3e4217ac29b05e905ce29881728a830cb44cf44fb8ad249a2083c46b020d0af61b782bc841b0024106448b8e02084203ac2a900e90e3e06a86b283d302740f442a589162292121c5411271034612180d1054a0b241c7424382be0344121876d244609d406882430eda0a9416481d713f60cf469888b90cd613cc4fe89f50afe2232121c2a501a234c4164824289233e04014446f88de133a152c2a5146613ec152849101a211dc2b08a3b08f228e227dc4fb092115860eb8a2889230a941c74479a5221af21c7c15f13ed0a96152838f01a211e40eb8a591536243c23b8a9d06ee4b6223cc38f02be28121c7c38f0922034419e85c30a5605f448585630c961af444f8835112e3dd439184770ac2172426284788b934a3454a45c386fe034423b856103ae4b645304491871e0a940688477067a2aa41d6852b02fa242c2b187d115264bd452683b10cce09d424845639a5a3f5c04d88f0871f03441c7827112510e3e0eb82a5071e0ddc2b084bb02be192c96b8a0c89f703443b9882a8977057c5054305854e0c121c7c15f13f50a9627580d080c7018c4d041b3867a04da068c161145a06cc27d816101a237c453e82a5071e29dc0798805217a0fb404584bb11790e3e068816109f606cc53e864f10b6227c41a88970e46158c25d8478854b13ec0b081b314fa216c44f88350c9e37c449482a514ed06ce6f88fc9011613ec0b081b301a219341c786d514fd06ce6f88fc90116034495581d709f6058448c85c3036617244958b7c8b9324ac2958b7a8b872e7c2958ba089f705840688a7484970ddc0bc824a899b45cc5fc438f92ca1d946ea42a581e618f485e41b38b0a1d941ca87470d921b04396813b054a0ee40d983050b864c7215ec39b20f10346068838e84970c7c15e41f5891e13ea068c16103ae294c6f8858d099a29f4068864b113e1f940fa808b0da616a20fac9611482034444b8f75251a29fc1dc889d0fee1c8c1bb8583265e454c0a98a7701b20d3c35d852b02fa2b4c4a2866b14c6092c1d2829b03ea0b02266c1610982075c5298df10b1a06447e4931d01ce0284027846b052e16a41428179018613344be848f084e397472a864700661772151c117054514c609f853085070c8c141413d821204f44d8457b866a362c1da875b005114c62bd855d08ce05ca1a2c0f7080613fa17ac31f05e90cde1b7831d068900d68f692fb18b63fb4078833b085e19dc01a40f581ea04e2175d1a120361162170c37f05d5075e0af8161066e075c55889890f55075e0eb82e1066e058429892fb0116262445f8a748a630cdc1c7c1611459075e19b81d702c229f2170c16102be0cdc2e48b0b06760b8429884cf071e268c4ae438f82c2057c19b81d7119220ea19bc1e105c305841c78337131218cc1708337071e075c97d808b1312058453e8a75117e28b21c7c1d705520ce41c780751fa627c44f989dd04ea2032366c9771251031e28280c6871f0cdc078833902710cde0eb815f04872834948884083af075c60b81d7066e0e3c0b0815f0b1a2ad436687a50eca0cec585824312bb14ac586433787661aa43b4833717f63dfa0ebc1610e52075c4c493210f5718cc170c97715cd075e0b0815f0e52163455a85c91616075c588852b02c2057c585858d156a0cec58687ab0a620b823d5c3ad1612193457c828509211dfe08989fc8ca30e9c3d5442f81e20e3409d829d076a21743e440c7867603c47af91ed18b63fb4063812b0efd0fce483871c85c30a84366838f05c2232c3288167085e0fca33bc33b05421bc456986770cea0acc4ae8c410e39268e15086f115a62dd415949a1a2e6208c30b845a933f0a745fb896b078526760308c3492d704fc4b5499b904609b24ccd2fb23da3fb462d812a92e30a5c60e44398e3a10e4206496988ca241a170c5b10b660b82091c7810245259e14482851459255e32484a892a7103422a493588721c5a42ecc2d034d06ee0f381ba9067) (ReplayFast.packedGroup 6 0xd243fb87e505824b0c1034087819e0584043807514da0e6c18e829b06f6020c11a8a910b0602340898aa707723db451b82870c9616b441283e9055e1adc4088a9903ba1eec3fc80f308ae0bcc27f84fd0166064c20084d7056609ca11ac0750736020c2b6864912de3e4444b8275050e1eec7ba87f9146e1e3c0f38aa70772044c22b8c9f05e5033e0b08087019e01d419a80830e663db451b82350d6e1aec54c80f310e613fc8c48a870802152c26b88b70ef20acc331423580ea0e7c2d6814186462882067c161010e01d4548896f073e033c451408d80ea07945364087810e05040b04043831e010c077808c828301d41d08c5f1162033e3cb80271441021e03a8aa5010601d43778aa68107021c0419323147a020c9918087046a0e1c98783af019e020c11a90ff04ea0e1c98783af1db2022c16481410f4e4c8c0438b9317122564269811308ae14fc3de8b91108a3db417b8b68846b08d40a080832646021c5298375016a223c514814101064c8c0438f6d1b32295a11ac0830f4e021c9918a6083af0cd40d4cf8102e105963b883c48283020c3d39323010e297c53092ab0ee23f243928a592562237c2ce808b09a619040d48a56819f1d64528408380ea292c0438083019e11dc1de8141026617648f6815b00ea29b45538a9102261b8c6cc866f0686334c0b28d45032a1f1c7ef419197ce1ce2067c075010e020c09980cf0a0a29ec5368113032228dc13c8075146e1ccc149864b23da26643328e20832301d4089838d1eda2a440a88a9909a614fa067d32102b5020e0438083026602be1f386048107021c099838d01e202bc3e4832f0d6e056c041807514f62a9c54c8375019d020e1c680f1066a0a748eb813b1e1a4bec8f68082826701d452e40fb8d7a2a62068c075073a0dec5488a6d050215b42984077884e01da043c0d1077a06440eb8ff705262c7407990f50f4e03ec04387330a0a293c19b8a3f026608e20ebc075149603ee0c8808701a208d47fb83bd05262c7407990f50f4e0e7c3998505047204cc0eb881501f504ce079813321e908e633287d11fda2d9462d8ddf02ae38840958335027104ce19a8132846b01d41408ff7265e28dc04582ab0c960dc20c8c087046a06445278479148d064611c823501a2021c1bd8241153a06447b688151465090604386bd112e3dd4068839f077a090458e83e926060aac51d42418d7a22743fb88971eea1aec2bc839f072205c43e28f69002e006406c82bf04820c6c248895484830a041f4423980ea08d40438a9914961d7c553423580ea034404387a71532292c03a87a70d7a08e4451413385460f7c09940d1846a021c0688a41070e0b249848a47149e1af43bb889706623dd448240d1846a021c1bd83a901a20e1c76c9309011643fc3bb833d04ea0cc412081d70fc203ea120c38706624c241648f6d0322134c09b810d048214fc32342418a7e2a520c8ca9d1b322a32068c235010e0dec0688d99032229d211ac075010e0dec53d8a4b059211dc54c8aa70d76033e2b490892605021e0678a4d010e033c0ad87a7155219bc98088b10f2e0904511415b80ea2a92067c0cf02b506a625b881882b7042c3d38a4f0e4a0e5474f808b2556291c269877111be16749588a45096e190440c410b80ea292a067c087046a0e5474f83bd019e1dc49588d292676183c0ad40cfa63a0e5474f872b077a04ec08587710b424ac43d380ce82170e5474f808b06de042c1408771256219040d48a3b256a1f7c3f483e083534ac42c281710ca606a211ac087046a01d498188b104731e5c1208a20846b021c03a8281154e0ef47e48765256234a405e80b51bc503ee3ac8a2a810f021c07d8239046a0e1c526866f0eee0cc453782f5144508e603a80fb010e2a941c3807514961dcc198875914d903ee04380fb03233db458e8293017a1d3433f8a410cda4bc207dc08702c229f47e492ab0ee24ac4320808b0e4a29dc53a84d30ace167425b880a810f064407d8477010e057c3ba93192171075e51d8a4f056a29c207dc07501f6064453f859b02c106460eb819103ae08d648484ea83230b2405e8477170e2ed40c88bb683af01d407d92ab017a05843048b81173e2e740c8c9590cfe19c4269856708c222546088aea82c301d453d415f80ea2a9a07dcba30f4e2e92068c7a714fd021e03a8aa926122a9203ac16100e9020623084b080eb057c0408f7f0102064403a808713b603ec0688f6d1fae260c1eb40fb898211ec4f040d193d2192411a817d0aca332c295889f13d620d42938d7680eb02040c88075010d02ae18f876080eb01d439989df04f63db44f4848b1b320dec4f040879d1e02060c881d7047203443c680ab010e28341d58a0301a203ec0be85650b1a0cf498188a9113214ac2978a0514020fdc187853513f60dec39c873b0d6e1904439808101d612443ac89fc8757021c45a8a0c8473075c2a0823901a23db47fb80fb02fa13141d5423981a23db47fb80fb02fa08e41d5c52b151908e60688ff703ae064407d817d010e12ec49085bf153a29643248d990cde0eac1f3922d068629a43a8823925bd16fe49680d08977034407d817d010e0dec2958a9d1b32291a0ebc5dd13fd06460c88a0b0322075c4ec80d101f605f42958d311409075e4ff81918322075c4f880d1059203ec4948a9a83af))))) (q (q (q (ReplayFast.packedGroup 6 0x5f41388f6d008b02f40304043806a05f47b687c5010600d40be839102a2010c36d86f10dea01d452e8aa5154e2a6439a874e808700d40be8043011a0e440a880c7008a027c055c7c507223da40a688db0cb5027e06c807514ba29ec536831d019d011604688e9263a3f24292820b01ce027c0558044818f00d40be8043011a079c3e283910dde162c1dc8ad3127e24742918bc3053e031c480408d8f8a0e4437c811f0af6196c04c8152808700d40be80430df21bd43e28f6d011a020e2bc90dd02e2005c00c85870b321f2c2644043817a00d40be87c50722240414f85250416196c7b480831786106c0358042819f01d452e8aa514da13ec54c4043806a05f44898f6d09924374046807505c60a541c980430c622fe42d440c783ce0e4401a817d02760ee456987812156403433a911304ca0cb4499881b0cbe160c21440ab823a0194292408d80ea29745258a7b01a22a92043c07514ba03ec55240618cfe132c030408381de039c11d40458b0a0e4c00c841b00d60f1404185b9008a1962041c58503ce0e4c395839102763ef480188bb060a096c638406180ea292c0b68a90808b1b0439f893702cd00d60418045006a1274063403580ea021c0308045010610bc9918a3714da00d455386bf23da2a4201ac045010600d4043c075008a03c4540808300c20cec217932314f62a4453683750ada044c0438aa703221adc3e78a2105320c8406f408780ea0114991808314f610bc536806101e22a045488375071a04ec3db829914420c8411a406180c20114991815a80c34c84022c083010e4c4c022808700c23db404681290f4e294c52f8a611452021432584bf251a19b452a88a90df622642b4907b14b21adc4a7408d8ee2237a030c0ab011a011403080870f4e298452b932b1451018604380451ed6022c52f8a570c920182055c0870ee2239c12080e4811b0114529408594be29849968a2880c3297c52b85db12dd011604380832626021c3d3808d008a4cec2ce854b01563db498c8165010a033c03041658af203cc0fa932e8157021c2bc808d010602ac0f681e5010e023402280ab01ca075c3d381a500c102ae0eb8045010e15e4904808d0f4e0e440b88ff71ed203640b280ab045107960a8932f069a316c14b8d3c81cb020c7e492b11baa208462d80e5052e266a0b2c57902ca0fac2c74045810e15e402281e501e64cbc0fc8711027107e68c484ff0a96123c2cb41e5810e01147b68771011a1e9c03081e5019f021c06783a10f4e08e20f2c0870f4e02343b880451eda02160308a6317ce2442030c1f914fd011604680870af2020c030871103ca07b414b808501e6054499784ff069a316c0228ef518390216043857903ca0eec3b8808d0f4e09e404283a10472033a042c0870f4e02343b8808484f30a5c0fc8665174a09e45a541e5810e1dc40468ff70156079211cc2bf0f1e16d41448238815702ac0d2c39f0cda06920f2c0870af20e447b480d91fee1dc404687a7045229fa030c0870af2020c03081ed0ee202343d381e5010a0a5c13d8083027204dc07383a10a0a0694095866b133909ee04387a7011a1dc403080830af207b40f2808503f32aa40d4ca71153a28ec18e839b119d021653f8a7d03523ebc04241e582a24cbc187834d18b63bd44b841a98f1e298a0d2c753057e033a042cccb0ef901860438ff700c215e41c88f6901b23dac045817101061dc404687a7026e075c1cf808504ea09ea042c39f021a267433581a9034a02120ebc087011a1e9c0eb41a98ea622a445588990ff621640fc41a5951612e454a40cf83ca29ba042c36f15162a5455483ef1539018604387c51fee05c404687a70a0a04dc03481a5035218bc4a98505010e1e9c0468ff70f8a05c409b806901061dc41c88067068e033c13a80610af23da406c8f6b0032079c09d8591010a0e640eb827b84520cdc11cca6f14d223ec1f4422994e223ec55484fb1539075e0558a7e835310e422c41a58e1e2532042c27323823ef40428fbb054e338c61683f28157298c0558a16819f079c1148cf71339023619a8239010e033c99d854d0b3a0cd42bc8083011a3db498c87f3052e069409c8137002a214c92e93350945023604380cf066a1e9c2bc81a904820eec0eb82970506023213ccb6d173a19242be424181060ed46ea829710cd033e0678335047303cc09c41d78cca1f4413d40cf810e1dc419a85790106141409d81d71eda34b40678297034a1e0409c813702360054806924d007609e20d2c3350f4e0694157824106a23a7a067c08703ae34b47b680cf0ee20cd42bc88e5098e08e42a68d6f01363fa45df90c3052e0ad4141c3a10506317c15fc8a9116222643cb86bd004e2872141ca390506288a15ac297145a285c33685de83af033c0438771066a15e40eb866507760a5c3e8827b0b6e283c9958a1a855f0cd41da826904de3ef47dd91010db21c74186813683af075c04342ab8dda1f3213dc297142e15f451642798b22215481e86af127a137a120c0a101ce04e20d2c3b5034a45945fb42399a5a2394248854b01ce158a067c08703ae15e419a87a707760a5c046ca7f14760a0c512408780ea2974041808707620b24067833d261a023433340cf81061e34043408d84ea01d41c38a99144228dc0bc83770ee62a9435d85690d7a192c3f5889d113e) (ReplayFast.packedGroup 6 0xe042b8833d0e4a1e1414c825d0266021c14d82b1068a06a41d183af054609d498582470166064c66f86b484bb19bc1c28b6705ba0504074827f2616091c0598193032a1ad40d4811b04b901d6085857112e6054a00ec15f075a1c9432b801d103a25ec3a28323026609d41d881a902a601d41bc829b03be0d2a191c12f00390c66085812f1fa50c16078811f0ea90bde8ec8e5a85eb21ac0df87dc85e73bdc3428ef885930b240df8bf485df237494642e385c62c945ac42e38c96192459042e191ea42840248f7a85ab38442cc42c991da3aca15fc2bf1bb606e46eb42bf83a61bca0e3c1c71d9206e473f41c783a6071c72342bd8c76128215bc5f901850ad6222844908663cca157c0c9230d0ab62a19214854f1b0c784428d8a12142c71d428b869a2f1a143c5b11fdd0a0e2b886fa84c315148a3424d8cb64372104c41d23ca186c2404205870e0c920f6c1ed086a10ac79341ed9e72110478d417791521ed4457856b100e117c0a340ef898e03ba097c10b025e318c094412f821604bc10481ed02b60a340a9837f049a09840a0800b02ee09d4128876d0266057c0bc81290506225c44f8f750fca4ae4102428382b6021c41b82c9029909860a081a9063e04cc09481e11792057c0b283a7189d09360a08209051a05dc09783b1049a4b8c0af8153026605e4750866d0482400c751425187620e0c14e885d05b509360f68141041205dc09783b1051a054c0ad824d04a24b8c099425182f20c7c09481a906b213cc0b282570d761f0c18c85e71d39093673d8133051a0c7c0d4826109e507b61468153028205dc097824d026605e412883cd1ce500e601c81ec84c3220c1598d7b23a509461048177025e0a340a98141049a04cc0bc8e6d04c20904128876d02be400c3368e6e84c305dc1d88a18849b0a34097817704120e0c12683630e561cc46868c3905b509361c181410412002c0bb812f04c21dcc3b6815f050606a414e86c505b61c0c1264283851a056c0a9828325820532141c28d02a6056c1bf863304f70ab40b24261870609460bb91ba84130a340a986410406192c177815a840f0df43f38208825f04bc0bbc33d025104be146817705164b3409781530406192c0ad8389119504be0bb813302820a341458dbb1dfe4b34004878318ee09440978f131c120adc7b0412f800a0f34183812f025105de0bb828d076209d413d826102a6056c325837f000a0a0c0a6863302ca15a439d889f0fca081c102808b03ba0b1c7af428384c2056c146815304f6169c004817704ea192c002837f26be225c44f8f750fca081c1028da1011607740d286c5093e250c0d484b71d2219ac95e815f0eda4c92130c26104f70a34394828d0be2190460092f7001a00240a0800b15e20ec44418241060609cc362882284f31a849af409981320a7c3aa4277806a05d40be42418b623092101c7d10b460694326815280570d941a9802b0c8210b20a8c15102b604cc0d4820302160ec47e4808b263a03642c2908b0ee613dc3209041028209d49678152840705040a8815b1f92022c98e80d9035204cc14d831f0406054c030812884070ddc0ef827702f21f8c1014151835204cc1c3812900c205440a981650d760904325843c848322743fb824b028108ee0ad8649034908e67b68ab4846b3db4449423185aa1a2c34686951ea508a60df8e4a84430dd47c842118b12167c2cb407580ea2e120fcc075042107d603a823083db01d474641e580ea45a20ebc075104d06b603a88f6835301d453641a580ea2a420c8c0750a6505c603a853682db01d429c416580ea2a620a9c075146d053603a8a08828301d4510412980ea27ba083c7711ead03ee633850b1a8503ce0f38cf31f4d03be2bb87710b2903b6397873102cd03263b586350c1210ec316862f01ca06b447080e508761dac07780fb01e6032451188eb142e041c1d99252819310ec07980bd01920654076829504fe02d46ec40c991a6032453740fb81ca10ec5088a45149a27e451f856d070219241d280fb0c42290207dc0e507660e1498789de81db01d41d9838501d903ce05e8a1b14ce065413f8671016a376412482950fde09c43e0845702f903be33282910fa203bc0798a1b01f6299a079c0f301f624ac50740fb832a09fc75740f3925628aa077c0ad052228445228a270d260a146dc40eda61e0842072c76b01ca039e1dc886281cb1ba499340df8e1a398a068cddd0261027e03291b8810b034401a817d019e161c2bc90dd096e1e9c04d8061010a027c06388e51226037a04fc0cf0af200d40be90dd096e1e9c030809b010a03442c384c9013e1b1c06fd32d0351034601a817d019e15e486e84b70f4e026c0308a5f15520a1c1d08587254208843e8831d11ca244c53740cf80ea026c552803502fa033c54880c7153215a46968061146e2974143864b1a2e225c4518f750f2e317c15e8aa714da0cd440d83b70dfe12440768c4502c5033e03a809b154a018451b803502fa01d42b68287265623ac25e82e1154e235c525409b80ea00d40be80610b0a026c3c58aa714ba28dc03a83a1006a05f42c2878b02820882063c0f30119027e030803502fa04ec5c68151265e20141ff8355090a173204dc96506be1d944438dd4811b34b4098915301360a7a041c48f064d018601a817d008605d4021878d006a)) (q (ReplayFast.packedGroup 6 0x4ab40a6866d075a4a3445588ad11621e443c98797096a12c40ab80b50a7a14b428886db0dc6056c840815f027105866bf8a6282bf02cc3148c2105120a1453b8a63148228b407b81e90af5056e19a833b14a2298c0138a14829b28340ae8a7e824f1bac26d41038a16142471141019e8a38cc292850d02f9034e263801c8163050c4ec40a99c3e1434777404f9c62143479d403994362894507932b142d00860108039009e023e22c805f098e034a027c777019a4124034871f067a0fd201cc7770e420cf419983390152023a010c777084e18bc0648021009e02c485c812108a209dc3828777213243fc85c80590e0a189c38684b704ea040436d8625021a040c1c1930721461cdc1d8821b1e6219fc078814d024e3d646e280391e5505367dc8a94824f19243df8a4c82071c3431387050c4a033408685e3021200440208103070a21f4358828b0c8219fc078869b10ea1eec0ad8947079229a418f8a58820719943e890bf144627d45128a0f25822852080c625066225fc1c285e30cca1f4485f8a2304f227d2058c62f0e1a1c140648777015202c437c8309046e19f41d780cd02020e0c23982db15de086c43e820d0cfe156c49b40b181521ddc0478125124615cc4428451124d02a60ba82050249013e027833d06660ce4389808f02ea02a2047c105024e15cc341404f80421ddc02783b1257621f4056871b1eb61adc064862d0c4a03340a690b921fe4c3c40e84b7089e09d41a7866502a6040c0be800d00220c3c18890cf0fa202c4047815f0ada15bc2b38b18816336d40a08dc4811f057c0478a0513ee02c4505408f811e09e451c415f952609e4501414d8eee008402783b1257602a40af905f00421ddc027887d07624aec054815f020a21fc332823d0e36161c7ad800d15e243b40a681a704a2433c2ab85490ab6226a0afc885089e14a20a6c62d0c5e03b466b902d0622241c08284f106c216e431d91b4815319f40a6404f8c5a06bc3bb871b1eb6032431280cd021a109c2ce83d9096e113c13a867f05220e148f783d502a605f4095804f01520a2c32080f10d3621d43dd815b0e920f240f28e81036e3b2a0adc81f142102a6020814d006a02a20a9c58705a9040e3bb90ff1eb60ec47d6930d103a4c3c332810302fa0d3c1a88f570596153431f82570622080c85f8091144a1b8c50a414d819a049410285c5020105063368a24825f089c3368ed903f242e424985a3096e04bc1d38f6d070e27744f8837f0c9608547e289df04ea0ec48c141338c9627c2097c3870eee47bc4f140b189a602c2085c2310d16042c17941298a2a146c0bf410b8d161a243478efc81fb188c03585871fdd03c63368671149d033e09c81f8815f10fc11f40ab80123e5489d84831831026681a919d04d1021e227904280bf116c0a6404580d246e200ec0871102011402f801d060a0662043c05f008a0a7400e838d02760ebc19586331e22033c0b2809902be1764057815b0ad24c0c4b988a902a6226411a820d0476109416d4045808a0664094404580be0114043815b003a09c43788161025203c433b810b01fa069411d896f113e1f9405592fb1626054a07ec05f025247b400e409983c2017a022c15f010e056c02f801d01320ce431981650ad2033c4b98153008a04a2067c31900bd02660af808702b605841ba8099019e08e447e81a4819f021c0ad837503520e9c02f801d01e22a040d288e311461e5c1e0814081330584043815b0252007402f819902a6192c1ba80fd04f5021e02f801d0b0a021c7c78880810f00742ec805f80be058400e80cf1101017e00e8099070e04cc8f891ef12f604bc3b6815b02be0dec02f93031b3235dc45481a5011621147b681530c964ad202fc01d01320e1c8f8897b025e017c0434199803a065e01a817c832b2e3c0c241938a8643020bdc54d0b31010e99180428223057450540678602019c088882282c7102488c84068223044480d8c470c4605320a8ca6314ee29f44ff881314a5053615a84ce822340d480d845b099e406c15a40b18e46118458386688133054400e4045808a007203ac1ed099d01163a58061006a03c497d809902f900760a68893003a01d475680b1015a02c402281a502a6023c3268233025e0c8c3328db9050a0502058c33d1f5a011203ac0750752053400e81a50ade224c75681e10afe0cf43b6813306da0e241c283d902b6054c13a8723011e193c0ef820708da302203ac8931d5a0cf43b6812f07b1007600e80750eda3ab203acead003a224c0a6833d0766488c1ea93070d5209d409783850266056c1d480b502a615c4353401d82be224c0a68ead067a00740ad8571070201d47d692d902a501d60af810b00ea06a40a09303115a1fb4337827f032a02d41244075829a224c0af83ad1d5a0074085815b00ea4c0c45488ad0fda091c0ee88991f161adc1c2833d075e02c40438b67053a0ca416d80e9058e04fc24840b1829a224c0af8ead003a056c03a816302fa0e1489c827502820ebc08583ad260622a445687ed048e078c1a488991f161adc45787c110f21fd43da866f070215c437d86430c8a190419e81ad211e0d1415181330d7209741249057032606640cb810d02220c542d783130e821bdc058817b028e0aec04581c5098612dc34f425d81663e0435a424782b622647c586b70cde) (q (ReplayFast.packedGroup 6 0x46fd802f00ae395c0288e0d00a605c4423884f0f5e1e8c57a811500ed000602b8e5700a238340948e5b039a00042258e55006617540d88e4100d6188c0a5917f02e221247ed81ad08d626fc0fc414b8252396c02b8e57039a00042258e55044e08da000c0c3236604a472d81cd00ae395c0288e0d22fe05c4423884f0f5e1e8c000411585ca1332000ce5b039a014c000936f17f2000c03591730f0e0b948bf81148253015c72b80511c1a1f7463d8129009a07240a980c31caa17a4463804909063984923840b1c82138427a85191cc645fc352860d05e2064421886e68253015c72b80df889a395411387da80af0144706805303f6142c0fa81711cc6211c83a81a90c0208e2028c0511cae08b406f8e550392115406981f880a3037c72a81c900ae396c227806900660144094936e80a3037c72a81c900ae396c22780c3038a36c4238861500d200cc3ee8c7b00a201546e98e41135a40dc12f8307047e00746fd826101fa165c7f4814b0485071606f8e550392015c72d8033041a08540b688491fb60714235803303924dbc02880551ba6390400a901b019d085601981c909ce37ec00a8dd300a24dba106c0df1caa072402b8e5b089e01a4094c79f201e05c4282934081bf015c72d812900ae396c2268e57045a037c0fa8ad11cc61e643cf8681201e0834645817081bf015c72d80df025307ec9158e5681bf015c72d844d1cae04a472081c31ca607d406f412980ae396c2268e570c4e085202bc62500ae2fe40ed86271ca6398c8d081f51cad015e1248247025221bc18b824f00ad04a61248251039a091c1fb86250fba31ec5e585d30ba2398472e8b01091a04a42438495018640f417e81a484a3180c2ff8e410c4e398a127c02d1b62123c00080c280af213418b81cd049e39040b880770a0a40d402b8e56849f073402a80768493091c23581cd1caa092412780330baa418c7e681ac848f073431282471caa116412881b11c8109468b981f9023e40d2127c1cd0c4a2fe40ed82eb1ca5092631281cd08b217fc8248e62848f0734312824703f208b472b844b018609247208bf904a2093a124c1cd048e07e41168e570896030c31280671ca6076c3138e630bfe09245e582518ba2069472e91951cc909260ed823d0399091e0e68e610ba6091c72b844b00d2030c1248e5303b607e41278e411342188c08f8fee849f07343018bcb10de0c5c0004249848e395c0e6844b0c4a019c7208bf90c062f2c4378317094a37ec09681f8848f08b40fc4243803a42e4053423f89ce05b47e881c48477161c60c4235a34e2fe2116c1fb042a08b411a850b1c1a189c7208bf903861c3472942398e1a396a116c22d1c1a142c11a422d847208541168e55081e030c02f823b0bd2012456887990f3e1a04807820d02e214142538e5f23820846108801c8477015c6fd802f00ee1e7c807823b1cc213a40b6423b842a103c382805e841b0b94186820c847308b472a8451042a396c11c8e5303b608ec11ec86f062e2b4211dc8912362398211cc2350a16383410a812d1bf6396c3138e4117f2129418b886f112208de3838e60846b08541168e5500ae08d42288230846b399420782338e12017a118ce5b0c0205c48e181a8845b085420783ed08b21c14730822789ca1a8c7e8816c842b07d4731420da11a39020b7c63702dd082602d82f110c1054e0e681c91cb6054c72a420587ca142c15341a78b0e15cc2cc8f7b0e22033a080c1a7020106ae12781aa840715e401a8f7d02f906561da819481d30074101858702fa03a44f2420394ea080c53b8205003a11842c48a7f0e4a161c0be82078cda12f494688a9115a141c3d44205803a15b42b78a7d13ce27fa101c01d0b0e05f44f2803513fe15ac269858914fe1c940748a7508c2200a0b7c61902dd07b61c2833083cb196c7be41439c02050c6de41dd8b0e07720f1c5730d9d0776290854312b63df20dac38b045905ee2a2817a834f142c2848e3e81ff285c13f8a4080db03fc0d3806d1d863bac0da8e7682e3109c0b841c5884e0fc20d6c42720ed05b6213816c8353109c209406f80de133a0d3c443099d013e146804e8133401c04c41a59d2a0bda0ccc6410405064e2b6895682eb024c1044173889205b2043c615010d05965bc827c82b721fc00e41538bd21d0a049c01d130e26143b580930de24b1c7be90fb02a6196c03490130e2e1ffc2d241559eda07e2049c09300390466368898c81933db414940938b161bc43b5843b02320b4c06481550b2a064c049824282ab1bc43b5811905a6032486484c882331dac8648155069a0d5c08c82d9067607e208cc155069a0d5c4c2876b0de2046460782af0e3d04663b582d10e2e032417f40f589aa247c881811902e503a600e8575006a056c26788e501a61fcc2a580e902be0fdc27c870f08b903a600e80350aea4ab40a6815b099e1fcc94688ab0f2222a43b8866d09a603a40b086e325be044c28884ad09661ec42b58a0a81d300d400e815b099e1fcc3b88575255a053494688a9113213840b2833b11ca154433680e913fe29f441b8a2d04aa183c05e8a41052a285c13f92f081d303d400e80d302ba282c1ba85690df61ce4320864b0d6e17f44fb809d0716124407487c882cb057c488815d14161af44fd415f940a057453b415b803a00d425f84110aea) (ReplayFast.packedGroup 6 0x15641b4855510aa00c401c804103aa1cac33282e31a1a33a41df8a168083055414b40398cce09d40d680251426288c0a0837b0c0d00c60f08039003a153c1b485590aaa151c2cc8153066a1cc439789070e221c2c19d8031025a010450980730a3e05f40f6807b001215642a785470aaa44b461982b91a9d01ee07181f50ff901ce398872d089602ec039818300f608f45e540739a4e089c6bc4041803a153c1b485590aaa054c0048041089645cc3e982270342349a020c54f0aaa147c0be81ed03a60684039886480630074018833b0a9e151c2cc870b0e220da42ac855502a61cbc3988907067a0cd4004892f026205f46ee9081008203ec0e986ca808300742a783690ab215542a3859902a61cbc398890710aa0024395844b1fde45cc4a085c100ba1f4c8d6815f052e1dec27281f31a6e31743158cb0806300742a785470b321c2c38883690ab215540a9872f0e62241c42a8009025213e427e817d089604b407d86cb030600c407181d318c21d9c6a94039803a07842a783690ab215542a3859902a6215401c801d0e5e1cc4483854f0a8e16641ae8363026e04e4075812b0e062534165811900d20102095c01d026e1cbc39889070a9e151c2cc877700121c743138e6b210104664a68623059500e600e81e10a9e0da42ac85550a8e16640a9885500121cc4397835d06c61ddc4838137027203340fb806920921c7401c811901da21ec020c415062204aa01cc72f00120d9c395872d02123574020822f052e00e20fbc139026e03340de894d00920b6c08441ed9a8614246be41e1803a153c2a385990ab20da42aa885503f1077e33085e50bda1c720eac1c103f1025604a855c82ab00740e08154837b116423741ab897a00920d4c75d0039067616487150003067400081cf109506760ea83d0833320b4070c715039206f2065cc830bc602ba056c00d22e9029e0e68eec812b0194806407f809a3bc2021c1cd03923ca201bc04d039a3562012c02514ae00dc53a804303c22a52021c02514ae00dc53a81ad14060e0c00e833902b61ddc54990f107aa09d41d890b9148a12dc981866f1152308444c8625181900de1de802514ae00740d480a6804b00740128a93006e49841c48a950086299c3ff817d03f24c3c1d887591489010e0128a9312f600de0fc8a75004a2a4c154809b014d00960fc803714ea00740218a3103b60092021c01d0086029a01bc037152a00743bb833d00fe41040f68a45143606ac0ce8a6680ff007410183ad0e660aa451880ad033219946e48f1303ee11fc750403786f61c8c00e85890876024c3d38a6702fa280c14d83a5022615c40ae8a7507661c649878f830db60e145468a3103321aec26980e10e7a225c44e88a10ff2210c065880110121fdc3ca82f90a2201fc0ef82c10496359401b809483ff1e9c00e41dba64602120ebce350a1a3d1a0e8c0b513f2057452041c583ce0b9c13441c1a64601820d8c1cb038106b600e81a9a64607e2081cc5f0cda3eda054c1030151069e2de841c807319943e885b7007106964928a1681ff0a2407f41918aea37f2011c6110c6244048868e2f004505e605386491416057453e4173839237920b8c60d041105be0e481fb1e2d05b628991e482a7164c48140238046039c58140c38e8613d400bc5b10186005c80440d78956035a0a5c04d2541050e70981b91c3504be0fd8f1a8253161c0d392c709aa04b449741158b0e45cc46a8500820b1c5405740df8392073479240c38b6610042344075818601d400e812f00ae192c0f989950cda0a0c4ec40c3802627c203bc829009a3cd203ac01d13ba1ddc029405d85ea072c02e406b9f6607fa029c05313e600fc820867f0f5a02f43368df480b3120c27a405793e6014e00e90c703f100fe0fc8f6d016d00ce1a691628027276c00e877102b607e447c80130066168c6988059071204bc082803f098e30a424687370e2632fc0e4814313b100fe98f801c806700740fc801311f20a5a009c01d03f2056c3b888f9196e062c035831b13b6004c02b833f087600cc57188d9159900ce0fc88f906de0c6c029881715ad004e3b8859d0ee207e403580590e261c1c2d189db196e056c47c818b098e12343b881f924c20f4c009858109ee1ffc2cc83b1024a183c3d680bd057e188c03a8033007d01ae4ed877107b207e43b88cb702b623e40c5805703f21dc465b815b11f2062c1448001051219ec0e881b71df63acc30b87f30c61015e55e8acf15be014e1428179000101464c889e4806700cc28685091b9900ce6f4850b1b9d00be163810880071d5c05d400180a2383402980011ca600bc72d81cd00060b941748e4122e6395c285823080070004729802f1cb6076c0e680511c1a014c00180770f321e7c340900f237a05c472085050a1640d472b40038002394c0178e5b039a01447068053000600b40198db11caa015c2858e570896030c035817309c226943478e5c80d707340ed884f0f462b4202bc7a102e100be0288e0d00a600bc731917f03ea395c02b8171089a213c72a87a300664dba02bc02f1cc607d472b81c912963952017c7091cc9000600081cd1cb6072472a80571296395a000c0571cae037c0008dfb005e015c72b80511c1a014c72d81d71caa112c061806b22fe08d403b879f201e05b4274868f034a39840b78e5c80d7)))) (q (q (ReplayFast.packedGroup 6 0x108c0d94163867a058a033c1cf00ce100c04441638442058a0b2c547006208c20b1c1d5099203d609c8021026d022604480f481f303e419d813880630d540184017815e005c02f414581c60502093c5bd119a049a043c023047e024c0398715052e3db404380b101e1021e882808702c904a604980e3096e09d410a8073052e3db40a68cbf233d037613082a6819f05fc20640c592c627fa061c71f0e42479406781bc812307340a1407d853a065a03dc0b1032e01ea037c1cd0392349202dc46508ce059c20d802880ab01cc121400f852e171c14a4005801e07340b6910501860514768816900aa00140df806f0b821e0c77b913b01ba2314872823d1c0a370c20e8e870bae42ec8f285fb1c7237b40d1809105e2031403e8128800b441476880e3000a01347a48483025e024402d8e8702fa143471c405b8c1a001428281cf0aba145471c82f100b61f64871885715ea0f6c702925d1ea90516061800f039a05b4002906d15da0034574823b090607b2061c1cd1e4a18549158e2b20da14148828ec5001e038c0b680050186144c04886310bd61c9c73c86a5037205c2061c1cf024e11941058e2f02cd003e0e6816d000a003c264804d1e45003e47f81cf0186058c007800d201205142d8840509da0a6a0b6cd711a5617a417d414f826e1c3438a81e482931464097861f23ca030c804800d02c504be071848302d9030e0619046823301340e68f4c81bf037c34381c91e4d04561448102816b44140e240a783f6029a056c1cd03923baa04bc0970a12142c716409787ba38a201bcec3037239da00bc017015a2bb200bc09711fe00ec26a81cf035a00dc2ae801708121d0c0068114812f411420284070b62025c02f4077809a05ba038c17d008302c44148f42802b18443098269008212dc00a8625052e070413a80b118420532020c0150c22184c134861304fa01040be81970c2202c403b401583aa0cf403988530c26046412586170c2216ec09c8f5b09920054038887d076220740ef407180e60cf442981391eb602f405a401581c604e409b817b094600540389041016b0f1c05a40f1839204ba05aca1101e202d40b9411980e60cf442980cfa4ba04e2058c66d029901c6148873707623e92016c14f0c2e184c0e481fb1d9a3c7402a81491b7e08940588e831e8e00b408c80fb00e21e6c80b81810122123479680ce8163184c0a781fb03923c740a48dbf1aa208e47ca84831e8e09dc38a84ef0162380a112c1c31e121c547a340cf82821c54067414f809a184c0fd8f36816304640a78139016102260e7829f0a2e0222110c0e3039e086e039814083c7070400e831d1455076e11a81c11452007452941a39da237b41228f528323169c147809d032104a62fa87d70345000e0e785530a8a082c31d8521000604a209fc7090a49047e76f8ea91d123bba08ac1ad03c600dc00788a68113038c09f8fa280cf13541574049846207b40338049015e08c407580e302a6199412f806704fa09840e787150e12093428f811f022a086c02382250b560a7c01280890166076c50a86511449076e25e8914822b054c384824d023e019c11880e30e1e1c5431281d503da0124320829d004a097c0f6827d022a059450b8437144905964a3815e820b0bbc0a64067826204e408f8067020a0cec0f682311f9e038c57885ef063603ac2af8641053a075412f865f1cea18e40b28275052a09cc1cc8151044204420b2c26d01e205440b281db1bc2088431e42b58e2a054a082c139020a054a024c0491f9d0ac60fd8f388503179c717871a83b70a241408b3516562bdc4af8b32803b076c00e419183220072011c023003907060e0801c822b045400e4203840600720eec1dd003907960f2801c83c7078c00e42afa36e007211dc23b003903f607e801c8043008400e408f811e0072156cfe100390a9e8d1801c8547264c00e417b82f60072090c1210039058e0b1801c853b1aac00e429b85c20072126c24d00390a6623a801c82eb05d400e42938b960072146d2a700390a0e47c801c84ff214400e40ef81de007213ec2ad00390986130801c84f71ffc00e40e581ca0072083c1070039039e073801c84f34c9c00e427790aa0072138c8e1003909a6240801c84bf43ec00e425d91ca007212ac30b0039006e00d801c84a317f400e424f88760072125c7190039092631a801c848f12bc00e42438fe6007211fd0a1003908f67bd801c8473447c00e4237a132007211ad323003908c686e801c845f279c00e422da4fa0072113ce9f003908567be801c841b3d5c00e4209a41200720fbc609003907ce87f801c83e343d400e41eda1be00720f0cb610039075685c801c83a73fa400e41cf8b0e00720d6c5730039067e2c4801c83071dc400e41558ed600720a9c59d003905062cc801c8257165c00e41298b2a007208cc593003903ee2c8801c81d715dc00e40e38aea007205dc01d0c3a15d416682bd02cd01ee336805680e71ddc00e40418c16007201cd2ad003900c600e854f0a8e16642ac83690aaa21540208031007226ac03987770e5a19fc1498b1d01e233b2039c01d06ba153c2a385990e620d9c397872d03e209a40cf826e807300e4020c155006100e600e80390a8e153c1b485590aaa166442a872b0cca1f4443481cf1a1900e600e872d0e560d742a785470b32) (q (ReplayFast.packedGroup 6 0x12840249034806f000c01e83f9005200cc00380d3008e017403a8036808f000c06981d5000600a401980070c46034c02380550cba010a02ac0d3177e03ba023c0030052034c0238bbf04fe02da023c02901c609042e780b6807b000c01480d304c2074a019c44d12d2074a014c00301a600cc0038029007a00de01b8043852e019a01ec055000500ce00180d303aa000c0148007052e00cc01bc0fd04b900ce06982b5000100a600180290066185432a803c806700a4021800280530274051800301a6038c1fc844d091200dc81a8029034220bc0dc8cbc8053001c001844d01c6034c051809d07f2122401b903519ce0fdc01480650832059c02381eb10da067c019849b0cfd00ce0cf903500d2339c05280b700660a5412d821d06d63e840684029800e1264001844d01c6034c051809d07f2122401b90350b820adc0be83f7014a00a47f891b900b61e04085820f043a01dc03780cd0d1e0202037c54b237200a400390351cd601bc20f80d680df067c00387d51cd6339c00180d3052a1b94036c1510299016e12e8002806f073c623841701da203a003c05b0b4e000c01b80071906231419c807880bb038c0b3865521cd016e0018037008500f606980dc801b038c006403781a6038c30a844d0bd6059c006c4651ece056415640078006034c057803d07f20fec5f58931000e0942001c077000500160b3886d0319000e02d8005000600dc8828beb015e0a5c10c81292016479420e8e87001a1c742d8818f1eb604dc91480b6806f016c0048005000602bc02e807f010e0224094805d00de038c0dd80b700da00da044c18b107e0622043c33b059e021c14b80510159021e54080b680ff402c20e898f001a16c414b818f138e01e6540833b016d01b60e780690a2a025426c405d852a03fc056405b800a441403f80050006016c09480ae80b7017430d85bb039e016c002800301c6086c882806d03061e22036d10500da02b407f80790bc202d40f3849307c501e60568661039a037a02ec005220a40248328069057e055c048405b82ea001400191050b62107483280af1f7604a413680ad01fe01cc3c440058006441483686150c6217ac002819d0bce073c07180870281001600182d701b9000e4a5800500b6186c044805d00f2023c07184a11cfa01a400190ba811f00ec88d910519ce42ec0e780e304fa157203cc5f7227624c4261405d9cfa003485d81cf220a017411c80ab19261e74462823c80bb45542418e7d001a42ec8828ce70476102c0498fba80b70014882805b00ba01e403fd1e51d0e05f40e6808080f344146738e6b091e123424180e3039e01fc1458079001e21c446085b106aa027a03fc29700f30f3c0a0405d80b608e4641805d00ef008403a405d891e25d407c80b680b7001402e805b0bee24c4128405ba20a016a02ed105021e016e02682b6800b4414002848d00ee01e4026807e800b016c085808f220a2fac11180050472012c3ce88c50dfa08f42eb8e87018204c43d64005811e088c24183ed000a441402e8ce717f208ac3f881fd012e263c136809f839e3064578840a812f11f4513408fa20a01742d885f70be641946738bf904da042c09780ff00e61c5a02dc05b0b6642ec30d80930cf1016e73e800d003242ec0e7910500ba102c02d9001183102262f783ca80ff06fc767407983b201de0e6807e80cf0adc5fc81cb0d2a08a2027c45500ed011e07180ed1fde059c00c846517b5010e06980ae8067027c30d91b90cfe19e480e803312a1010603380f7039e022201bccbf0042010409b8131039e0774363833b22e6010c497871109ba1354084815f122e011c3e984e5006d010e0b28153024207940a48042808332fc03c81370262025c149804f0e161c1c020404f82fa04c409b804f0a3a020433989c68103050c2868ed503723a62020c03b004205f419a8153024205bc38b820905da20cc02187b3025e095c0204079826e008438a8713029e05f404b8079052608dc4a580f480f3025c09b80790e2a1c4c0a98451046d01e60108137066a05f404b8293029a02c408088ad0f2604c407b833b00f2023c065834701a6103c0408024811f025c03c8021026e0cd40be8293029a02c408088ad0f26023c207917302c501e625b80790355058e15b84b101a6118401241019a72317c531408f812e0a4c01080b1029a05f409b833506760c6c098805f011e06a4018810102c61c2c97287b32382048410680e90512205c782836d2021058e38b818302c5040602f84b7004202c40a681c70a1604045fc8297075a08b40b68fc4820309d40d84097826e0cd419d831b026200840af8ddd02e2025c080817b00be06f404780d3122e10342d885ef137e09540bc85c082f700840be815f09a637742078ff1237209a40a680b10e4a054425b80d3004a11842b38aeb096105460a9818302a205ce1b988168203271c0238287068d025e0be81370e1a1c54389862d02a63fbc228810109ca025a0b8c02102be23bc0be41138226298a0b7c4211eb624d44e341638042065c0a68025035601ec0b18a7d12be27fa0b6c02102f207043e84169877e040a0b1c025051220f408840f5a2020102061c0e30255008619e807301ea00840b180c281eb0cf407a402182d201cc19e81f3050204e409b8021002a18c20b4c169089e07520b4c61502c6) (ReplayFast.packedGroup 6 0x9e2004c1ad2419001e1d6839f14fd000e0628024800301dc00080e90006073c0cb817d033e0744082815d021a1ab43bf4003839e00040cb819f029a073c000819701d2317c4588797115222640ae83ad0aa2153c840802713f6056c001817313ee0c847348160800703e40ad815f0222192c36f4001839e05f40cf81f913e600041218153105200140268007000603a4785862502d1001e00281cf0a3241b438f400181f6001c1198001000e00fc02881cf02fa0a5c0544001800e07e40e7812501f6152c4ed805f00021c3c1554007839e001c07e8009024a048c02283b5001d00260e7817d0026003405b80fb030607e42a6878100ca028482e8008802703ec0e791e520da0052006c03f01fa001c006829704d900360cf80fb030607e42a680bf12f200260cf89f3039e01ec01f89dd13ca38f44f589f10ad2265a003c19f13e607e405e867f0cda1eb44c580191bc10016006801300be001400b8013001a015c3a6866d0cfe0734158400580ee004c00681bd06361324246848f000a056c14181ef0a1e002414b8028800b1324009800d037a0014009800d037a008c11c84c9091e038c25b8007210200e400f4023802600340de84c9091e120c07184b708061004072802b0676085c003802280571324009800d037a00160188005016d00a61158a17144a23645074005800a073c07d80028033032405b40178026003401082950052029a009c013002e276c0fc81a70001005e00980170042065c20e8019099100a607f81a4803316f40084017801a004c0be8e8723ca005602681190a1a073471b40138026005400c84b700e6060c04980170047420400fc1c11446285c512932d141d006600a89db002f073c0938001099100560e780c3001a005a009c1cf001a05142648016801b1c540068021040624ec0a984c900230004840400d927607e400089da800b04ec247822703e20e3402c82a4800706f400282390106217c0be8053000500160de8209091a123c02980b702fa06f4319850f000720a47a088291d0a370410089dc8003000c002800d002206a4000801301d20972009cc5f002627c44f588a90ad2226468b864b007e2772008c011000227ca008c271001b0004002800d0c4a279402b804d022900360018001000a017c25b89e5051232fc081805680130a5c4b380a6800b01d4000c00300020044069800508a6003448340058022034c001805f000217dc2d38011000a034c316805c800b004413880090022034c00180010bee017c025867f0009002600085a7042617dc49880151906038c00880d30012008400181950046307c137805f0566006400f4023800217dc498801101a6000c02f83b906b600040048c830b4e065400a81e90552012c071801101a600840018019003e222414f826d23820cec08f81f51dce070c758401f803e05f445980a8803f04fc146401981c60a24074812a802b00441fb80010b4e320c02585f701a600240018781017a06140f3805f00c600540c880b91f3e0064798801f04ce00163168004803f01f419d8135033600ba00cc1e701c612840da855b04b20b1c1618f62802b004406980010b4e000c02f862d0ca900460008003002206f42f590290c62066400a81bc8023320c07c913a801f003c13640018022054c01480030022013c2f4870900460fec0d4807d04e218b44838715000200b400f8303003243f405d826504c600d480e80330a0640fc015403580fa222c04e857b0d3a2682019c02112cd00ae010817d002200a40118907000200b4001804f0bd206a41fd82710c5a1c2400f8019017600ac38a90fd0b6e098c132830301da060c387807d0152307c2bd8117060e027426f836d072e125c16f80d9029a057c2698725004203a40888c5f0c9605dc4fb401f80421a4407f81af015205f200cc02d10da01ac001804f0bd203b438486250606427c32080490066033c26f801f003215ec281403380fa008407482890162053434c83a1088d00b60108295052e095c43640018052000c008804f0bd2008c31680ed03061c5448382710e120fec0d4807d004200046558295052e21b402e825b22260274887857b005a125c0a680e902220dd440b815d064227f2016c0d509be2f0c35a40238052000c008804f0bd218c430b81530e2a01344a440118052000c0698011005a008c0be8913023a140c069882d02520382011c02901a644540018011006a008c0788269004202c2016c0d300460044078911504d20084292807a8023034c88a85e90c62185c008852502fa1b2c0198205005a143428481b71c3100ce0699115002214940be85e90c621c54016850903ad004606980e300661c5419a8713025a0854123801115d100ce06985e90c62185c00a80008053000c014805f091e06f2014c003000f008402f80d3037a1234014829710e20e2c1aa8353000e017c0698021052e070414a825304ae09d40de848301c600cc01b80fb007a1d8c3138131122e016409e403d997e008414b81c104ea017c25b8103029900de0108215003601c2019c05f01a612dc0108cbf233e09e453f40298042029c1158966800f017c06981fb038d000e00180d3000e00dc0148033007a010c31183fb07f20fdc3ea8e6b00fa00841088335067601b2021c0370042000c01e83f9005200cc00380d301c6059c02e84650086))) (q (ReplayFast.packedGroup 5 0x1dbc2e1400982aa039c0728e2f00ee001c00181e700360ee453e8381000a009432487230ade024c0be824f0e5a285c00580112532087c390836b001229dc3b78831112e138c2729282801317bc00484ff058a0e3a008c15501ce03947178077000e000c049817d00220a4c53b4011800a009432487230ade01dc003876f1062225c271843d07da061c529400d812605f403b8007000a009423081ab07021924391856f0952496441c84d109a61ee453b8147001a0364151400382aa01dc1248005004a001c516864d13fe000c2b784a9106a07dc44f896c800f0004003800f81d6060c0a04007800a07e40128007046a018400e81ff0fa238f451c88c31475001e002802502ba282c391896f0ada2284003809302fa0a4c5448a04800f0014012815d141625bc44b8f7518be2832002c015001e004c1de80b7000200440f0800f003e004400983bd000e006462f88b10f2e22b43c988ab0f2222a444c866d0e4a138401d804d000a044409b8375021a01040be8829002e12c437086dd0a76118c39d8bd102d6191406d8027210100660008106801f00440098019077a00840074019818e065a007c00100260ef402889dd04ba003c11781328023004c00c801f002200a4011802b13d6278462f88a9113209ec35e89f08057004c1de809b010a02340ed86c7147228cc06c81e309f628aa011c0290026008c000801304ba244c0ae89fb13ee27f418e88d88053004c1de802102be317c454889902ba27ec35e82830221008e1de80b68043070401f4011803e00640108f6d00260ef415080108043000400980e3025612dc01089dd02ba08d44fb402180420074996815b13e10086996815b0221007e00983bd003e28ec0a68013003a27ca00fc013077a3db40a6401980020974009815d02fa00640cb88ef1409006647789ea802700040718141000201dc0c1825d007600144f2801300ee007c53f866d14fa00640cb813713fe043408d8117251a15c41c082ef11521bec05985c91132192c7c58a2d0d6e065435a8345122100660718019002601dc00f800714fe008433684b7122609ec53e80b71eda28b43258fc5050a285a010c0010185007e127801380ee004a00cc0d30461004e0098a7f002b038c01c401380021d340098f6d002a008412e8a6301624c0445488ab115a22643c887930506001409b810d020a02cc0f4801902fa1b8c00b4019800204dc12e80210076010408e81390786244200bc04d1052158428840159eda01dc05b40138002038c03b825d0256050451684b703064a343368a7d115222b41bf864b11321e4c43c86970e7614ec43b84b0801f052c02b400d84d6) (q (ReplayFast.packedGroup 3 0x1401286490ada0dec37d4001800e000c0028025000229dc2b3800d14fa19244af89ff071a089c0458193106220d47ba889f0682498a006c00b04f605f2000c001000e002c0be8003000a009426a863303da27fc264856f12be29f462a86d70c8208fc1f6844b09c6147c4798830801700140128007001629f42b680030e4a1184103400b8002003a004c27b14f9000e003807714fe05540fb824900ee001c0018a41012605f41278005004a044c96a4003800200140128077000e29f432489ff0006024c0be81550772006c07380e503ce38bc006808b001203cc04c838b14a6002c53b829907fa1322005c7230ade) (ReplayFast.packedGroup 0 0x77000e002c0be8009000e000452980030cda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36334 : (runProg 6 (evenMask 217) (s36334,get4 s36334 0) p36334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h15 h16 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u44 (R u16 (R u4 Z583 4) 16) 44)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s36334 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,(R (R Z4758 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1755,Z6130,Z1755,Z1755⟩,⟨(R u49 Z2578 49),Z7251,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3845,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1210 56),(R (R Z4859 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1950,Z6360,Z1950,Z1950⟩,⟨(R (R Z2838 u103 103) u120 120),Z7535,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z506,(R (R Z4043 u8 8) u72 72),Z506,Z506⟩,⟨Z1394,Z5093,Z1394,Z1394⟩,⟨Z2187,Z6500,Z2187,Z2187⟩,⟨Z3051,(R Z7681 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z906,Z4370,Z906,Z906⟩,⟨(R u29 Z1510 29),Z5541,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2363 109),(R Z6672 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1137,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1137,Z1137⟩,⟨(R Z1814 u103 103),Z6182,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),Z7338,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨(R u93 Z1287 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z6396,Z1974,Z1974⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7560 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4102 u12 12),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1418,(R Z5318 u84 84),Z1418,Z1418⟩,⟨(R Z2237 u108 108),Z6539,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7742,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z960,Z4527,Z960,Z960⟩,⟨(R u29 Z1557 29),Z5742,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),Z6702,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1164,(R (R Z4815 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u4 Z1834 4),Z6218,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2734,Z7489,Z2734,Z2734⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z3988 u8 8) u72 72) u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1332,(R (R Z4943 u12 12) u84 84),Z1332,Z1332⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6432,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2973 124),(R Z7587 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z671,Z4187,Z671,Z671⟩,⟨(R u29 Z1468 29),(R Z5354 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6578,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3202,(R Z7790 u64 64),Z3202,Z3202⟩⟩,⟨⟨Z996,Z4654,Z996,Z996⟩,⟨(R Z1628 u64 64),Z6030,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2514 113),(R Z7008 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1187,(R (R Z4837 u8 8) u72 72),Z1187,Z1187⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6260,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2782 u120 120),Z7509,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z478,(R (R Z4012 u8 8) u72 72),Z478,Z478⟩,⟨Z1358,(R Z4985 u12 12),Z1358,Z1358⟩,⟨Z2136,Z6464,Z2136,Z2136⟩,⟨Z3016,Z7635,Z3016,Z3016⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z4306 u84 84),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1494 93),Z5432,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z6614,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3261,(R Z7847 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z4738 u8 8) u12 12) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6080,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z7114,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1119,(R (R Z4763 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1761,Z6146,Z1761,Z1761⟩,⟨(R u49 Z2588 49),(R Z7286 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨(R u56 Z1219 56),(R (R Z4866 u8 8) u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1957,Z6368,Z1957,Z1957⟩,⟨(R u56 Z2846 56),Z7541,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z510,(R (R Z4048 u8 8) u72 72),Z510,Z510⟩,⟨Z1402,Z5139,Z1402,Z1402⟩,⟨(R u44 Z2197 44),Z6512,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3083 124),Z7703,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4418,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1530 93),Z5597,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),Z6680,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1143,(R (R Z4800 u8 8) u72 72),Z1143,Z1143⟩,⟨(R u44 Z1820 44),Z6190,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2647 56),Z7353,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z295 u72 72),Z3882,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1307,(R (R Z4903 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u39 Z1984 39),Z6404,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2921 113),Z7569,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4126 u84 84),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5330 u84 84),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2241,Z6550,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7758 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z982,Z4551,Z982,Z982⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5768,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2496 49),(R Z6710 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1171,(R (R Z4820 u8 8) u72 72),Z1171,Z1171⟩,⟨(R u44 (R u4 Z1838 4) 44),Z6228,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨(R u56 Z2748 56),Z7493,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z3994 u8 8) u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1343,(R (R Z4950 u12 12) u84 84),Z1343,Z1343⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6440,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2983 124),Z7599,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z714,(R Z4259 u84 84),Z714,Z714⟩,⟨(R u29 Z1477 29),(R Z5368 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6586,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z7803,Z3208,Z3208⟩⟩,⟨⟨Z1000,Z4687,Z1000,Z1000⟩,⟨Z1643,Z6046,Z1643,Z1643⟩,⟨(R u113 Z2518 113),(R Z7030 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1195,(R (R Z4842 u8 8) u72 72),Z1195,Z1195⟩,⟨(R Z1920 u103 103),Z6274,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2786 u120 120),Z7514,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z488,(R (R Z4016 u8 8) u72 72),Z488,Z488⟩,⟨Z1368,(R Z5006 u12 12),Z1368,Z1368⟩,⟨(R u44 Z2152 44),Z6476,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3026 124),(R Z7642 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4318,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1498 93),Z5442,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z6624,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3294⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4742 u8 8) u12 12) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6088,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z7143,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1125,Z1125⟩,⟨(R u39 Z1770 39),Z6155,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2602 113),Z7312,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3861,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z4871 u8 8) u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1965,Z6380,Z1965,Z1965⟩,⟨(R u56 Z2853 56),(R Z7545 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4066 u12 12),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1408,Z5147,Z1408,Z1408⟩,⟨(R Z2215 u47 47),Z6520,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3091 124),Z7725,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z934,Z4462,Z934,Z934⟩,⟨(R u93 Z1534 93),Z5624,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2469,(R Z6686 u64 64),Z2469,Z2469⟩,Z3333⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3671,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1147,(R (R Z4804 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u44 Z1826 44),Z6198,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7364,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z299 u72 72),Z3886,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1317,(R Z4910 u12 12),Z1317,Z1317⟩,⟨(R (R u39 Z1998 39) u47 47),Z6412,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2934 113),Z7576,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4148,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1445,(R Z5335 u84 84),Z1445,Z1445⟩,⟨(R u44 Z2253 44),Z6558,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7767 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z986 u84 84),Z4568,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1581 93),Z5797,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6947,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3733,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1175,(R (R Z4826 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1856,Z6240,Z1856,Z1856⟩,⟨Z2768,(R Z7500 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4000 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,(R Z4957 u12 12),Z1348,Z1348⟩,⟨Z2083,(R Z6448 u64 64),Z2083,Z2083⟩,⟨(R u124 Z2987 124),Z7618,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4266 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5376 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6594,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7810,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z1004,Z4706,Z1004,Z1004⟩,⟨(R Z1653 u80 80),Z6058,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2523 49),Z7082,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3495⟩⟩,⟨⟨⟨(R (R (R u4 Z162 4) u8 8) u12 12),Z3800,(R (R (R u4 Z162 4) u8 8) u12 12),(R (R (R u4 Z162 4) u8 8) u12 12)⟩,⟨Z1199,(R (R Z4848 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1937,Z6286,Z1937,Z1937⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7519,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z497,(R (R Z4025 u8 8) u72 72),Z497,Z497⟩,⟨Z1380,(R Z5022 u12 12),Z1380,Z1380⟩,⟨Z2172,Z6484,Z2172,Z2172⟩,⟨(R u124 Z3031 124),Z7661,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4334,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z5466,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),Z6656,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u124 Z3302 124)⟩,⟨⟨Z1091,(R (R (R Z4749 u8 8) u12 12) u72 72),Z1091,Z1091⟩,⟨Z1734,(R Z6098 u64 64),Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z7165,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1133,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1133,Z1133⟩,⟨Z1801,(R Z6166 u64 64),Z1801,Z1801⟩,⟨(R u113 Z2612 113),Z7323,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z3874,Z281,Z281⟩,⟨Z1254,(R (R Z4884 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1969,Z6388,Z1969,Z1969⟩,⟨(R (R u56 Z2862 56) u64 64),Z7555,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z542,(R Z4079 u12 12),Z542,Z542⟩,⟨Z1412,Z5176,Z1412,Z1412⟩,⟨Z2232,(R Z6532 u64 64),Z2232,Z2232⟩,⟨(R u124 Z3100 124),Z7735,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z943,Z4506,Z943,Z943⟩,⟨Z1553,Z5718,Z1553,Z1553⟩,⟨(R (R Z2484 u80 80) u108 108),Z6694,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1154,(R (R Z4811 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1830,Z6210,Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z7383,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z3978 u8 8) u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1327,(R (R Z4939 u12 12) u84 84),Z1327,Z1327⟩,⟨(R u39 Z2031 39),Z6420,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2953,Z7582,Z2953,Z2953⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4170,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1452 124),(R Z5343 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),(R Z6566 u64 64),(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R Z3181 u64 64),Z7783,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z992 4),Z4615,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u93 Z1594 93),Z5879,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z6977,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1182,(R (R Z4831 u8 8) u72 72),Z1182,Z1182⟩,⟨(R (R Z1868 u68 68) u108 108),Z6252,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2778,Z7504,Z2778,Z2778⟩⟩,⟨⟨Z459,(R (R Z4007 u8 8) u72 72),Z459,Z459⟩,⟨Z1354,(R Z4972 u12 12),Z1354,Z1354⟩,⟨(R u109 Z2116 109),Z6456,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,Z7625,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z741 15),(R Z4280 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u93 Z1490 93),(R Z5388 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6606,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3246,Z7843,Z3246,Z3246⟩⟩,⟨⟨(R u4 Z1008 4),(R (R (R Z4733 u8 8) u12 12) u72 72),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R Z1657 u80 80),Z6068,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2527 49),Z7095,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3503⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u12 12),Z3829,(R (R (R u4 Z166 4) u8 8) u12 12),(R (R (R u4 Z166 4) u8 8) u12 12)⟩,⟨Z1203,(R (R Z4853 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1945,Z6352,Z1945,Z1945⟩,⟨(R (R Z2834 u103 103) u120 120),Z7526,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z501,(R (R Z4030 u8 8) u72 72),Z501,Z501⟩,⟨Z1386,(R Z5077 u84 84),Z1386,Z1386⟩,⟨(R Z2183 u108 108),(R Z6492 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3035 124),Z7674,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z894,Z4352,Z894,Z894⟩,⟨(R u29 Z1506 29),Z5531,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),Z6664,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3314 u120 120)⟩,⟨⟨Z1107,(R (R Z4754 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1750,Z6114,Z1750,Z1750⟩,⟨Z2574,Z7185,Z2574,Z2574⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1116,(R (R Z4759 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1756,Z6132,Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z7263,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1212,(R (R Z4861 u8 8) u72 72),Z1212,Z1212⟩,⟨Z1951,Z6362,Z1951,Z1951⟩,⟨(R u56 Z2841 56),Z7537,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z507,(R (R Z4044 u8 8) u72 72),Z507,Z507⟩,⟨Z1395,Z5096,Z1395,Z1395⟩,⟨(R Z2188 u108 108),Z6502,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3079 124),Z7682,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z907,Z4374,Z907,Z907⟩,⟨(R u93 Z1527 93),Z5576,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),Z6674,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1138,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1138,Z1138⟩,⟨Z1815,Z6184,Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z7341,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨(R u93 Z1292 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,(R Z6398 u64 64),Z1975,Z1975⟩,⟨Z2893,(R Z7563 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z560 u79 79),(R Z4115 u12 12),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1424,(R Z5320 u84 84),Z1424,Z1424⟩,⟨(R Z2238 u108 108),Z6540,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7743,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z962,Z4531,Z962,Z962⟩,⟨(R u29 Z1564 29),Z5745,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),Z6704,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1165,(R (R Z4816 u8 8) u72 72),Z1165,Z1165⟩,⟨(R u44 Z1835 44),Z6220,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2736 56),Z7490,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z406,(R (R Z3990 u8 8) u72 72),Z406,Z406⟩,⟨Z1335,(R (R Z4945 u12 12) u84 84),Z1335,Z1335⟩,⟨(R u56 Z2042 56),Z6434,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2975 124),Z7591,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4254 u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1469 29),(R Z5361 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6580,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,(R Z7793 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u4 Z997 4),Z4667,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨Z1637,Z6034,Z1637,Z1637⟩,⟨(R u113 Z2515 113),Z7022,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1192,(R (R Z4838 u8 8) u72 72),Z1192,Z1192⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6262,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2783 u120 120),Z7510,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4013 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1359,(R Z4990 u12 12),Z1359,Z1359⟩,⟨(R u44 Z2138 44),Z6470,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3018,Z7637,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z793 16),(R Z4310 u84 84),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1495 93),Z5436,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6616,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,(R Z7848 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u29 Z1056 29),(R (R (R Z4739 u8 8) u12 12) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6082,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7117 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,(R (R Z4766 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1762,Z6148,Z1762,Z1762⟩,⟨(R u49 Z2589 49),Z7307,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z3855,Z247,Z247⟩,⟨(R Z1222 u8 8),(R (R Z4867 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1961,Z6370,Z1961,Z1961⟩,⟨(R u56 Z2847 56),Z7542,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z511,(R Z4050 u12 12),Z511,Z511⟩,⟨Z1403,Z5141,Z1403,Z1403⟩,⟨(R u44 Z2198 44),Z6514,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3085 124),(R Z7704 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4422,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1531 93),Z5599,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z6682,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3326⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨Z1144,(R (R Z4801 u8 8) u72 72),Z1144,Z1144⟩,⟨(R u4 Z1822 4),Z6192,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2652 u60 60),Z7357,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z296 u72 72),Z3883,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1309,(R (R Z4905 u12 12) u84 84),Z1309,Z1309⟩,⟨(R u39 Z1987 39),Z6406,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2927 113),Z7570,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z564 u79 79),Z4130,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1440,(R Z5331 u84 84),Z1440,Z1440⟩,⟨(R u44 Z2243 44),Z6552,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7759,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z983 u84 84),Z4553,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1568 29),Z5772,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2497 49),(R Z6712 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1172,(R (R Z4821 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1845,(R Z6230 u64 64),Z1845,Z1845⟩,⟨(R u56 Z2749 56),Z7495,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z429 u13 13),(R (R Z3996 u8 8) u72 72),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1344,(R (R Z4951 u12 12) u84 84),Z1344,Z1344⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6442,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2984 124),Z7601,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z716,(R Z4260 u84 84),Z716,Z716⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5372 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2318 109),Z6588,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z7804,Z3209,Z3209⟩⟩,⟨⟨(R u4 Z1001 4),Z4689,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1645,Z6050,Z1645,Z1645⟩,⟨(R u113 Z2519 113),Z7032,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1196,(R (R Z4843 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1924,Z6276,Z1924,Z1924⟩,⟨Z2787,Z7516,Z2787,Z2787⟩⟩,⟨⟨Z489,(R (R Z4022 u8 8) u72 72),Z489,Z489⟩,⟨Z1369,(R Z5007 u12 12),Z1369,Z1369⟩,⟨Z2156,Z6478,Z2156,Z2156⟩,⟨(R u124 Z3028 124),Z7646,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4322,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1499 93),Z5459,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),(R Z6626 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4744 u8 8) u12 12) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6090,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z7148,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1127,Z1127⟩,⟨Z1789,Z6156,Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z7314,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3866,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4874 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1966,Z6382,Z1966,Z1966⟩,⟨(R u56 Z2856 56),Z7552,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4070 u12 12),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1409,Z5148,Z1409,Z1409⟩,⟨Z2229,Z6524,Z2229,Z2229⟩,⟨(R u124 Z3093 124),(R Z7726 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z936,Z4466,Z936,Z936⟩,⟨(R u93 Z1535 93),Z5637,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2475,(R Z6688 u64 64),Z2475,Z2475⟩,Z3335⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3672,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1148,(R (R Z4806 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u44 (R u4 Z1827 4) 44),Z6200,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨Z2681,Z7367,Z2681,Z2681⟩⟩,⟨⟨Z300,(R (R (R Z3974 u8 8) u12 12) u72 72),Z300,Z300⟩,⟨Z1321,(R Z4915 u12 12),Z1321,Z1321⟩,⟨(R (R u39 Z2001 39) u47 47),Z6414,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u113 Z2939 113),(R Z7577 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4151,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1446 124),(R Z5338 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),Z6560,(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨Z3158,Z7770,Z3158,Z3158⟩⟩,⟨⟨Z988,Z4587,Z988,Z988⟩,⟨(R u93 Z1583 93),Z5800,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),Z6951,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3735,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1179,(R (R Z4827 u8 8) u72 72),Z1179,Z1179⟩,⟨(R Z1865 u108 108),Z6242,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2769,Z7501,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4001 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,(R Z4960 u12 12),Z1349,Z1349⟩,⟨(R u45 Z2084 45),Z6450,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2988 124),Z7620,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4274 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5380 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6596,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7833,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z1005 4),Z4730,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1654,Z6062,Z1654,Z1654⟩,⟨(R u49 Z2524 49),Z7083,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3496⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u12 12),Z3823,(R (R (R u4 Z163 4) u8 8) u12 12),(R (R (R u4 Z163 4) u8 8) u12 12)⟩,⟨Z1200,(R (R Z4849 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1939,(R Z6290 u64 64),Z1939,Z1939⟩,⟨(R u39 Z2807 39),(R Z7521 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z498,(R (R Z4027 u8 8) u72 72),Z498,Z498⟩,⟨Z1381,(R Z5036 u12 12),Z1381,Z1381⟩,⟨Z2179,Z6486,Z2179,Z2179⟩,⟨(R u124 Z3032 124),Z7662,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4336,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),Z5474,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z6658,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u124 Z3303 124)⟩,⟨⟨Z1095,(R (R (R Z4750 u8 8) u12 12) u72 72),Z1095,Z1095⟩,⟨Z1735,(R Z6100 u64 64),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z7168,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1134,Z1134⟩,⟨Z1811,(R Z6168 u64 64),Z1811,Z1811⟩,⟨(R u113 Z2613 113),Z7326,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z3875,Z282,Z282⟩,⟨(R u29 Z1255 29),(R (R Z4887 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z6390,Z1971,Z1971⟩,⟨(R u56 Z2863 56),(R Z7556 u64 64),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z546,(R Z4087 u12 12),Z546,Z546⟩,⟨Z1413,(R Z5313 u84 84),Z1413,Z1413⟩,⟨Z2233,Z6534,Z2233,Z2233⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7737,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z954,Z4510,Z954,Z954⟩,⟨(R u29 Z1554 29),Z5723,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2485 u80 80),Z6696,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1155,(R (R Z4812 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u4 Z1831 4),Z6212,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u113 Z2719 113),Z7386,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3979 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1328,(R (R Z4940 u12 12) u84 84),Z1328,Z1328⟩,⟨(R u39 Z2032 39),Z6426,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2965,Z7583,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4172,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1455 124),(R Z5345 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2299 45),(R Z6568 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3182 u64 64),Z7785,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z993,Z4619,Z993,Z993⟩,⟨(R Z1604 u79 79),Z5899,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2511 113),Z6987,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1183,(R (R Z4832 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R Z1869 u68 68) u108 108),Z6254,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2779,Z7506,Z2779,Z2779⟩⟩,⟨⟨Z465,(R (R Z4008 u8 8) u72 72),Z465,Z465⟩,⟨Z1355,(R Z4973 u12 12),Z1355,Z1355⟩,⟨(R u109 Z2121 109),Z6458,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z7628,Z2999,Z2999⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4288 u84 84),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1491 93),(R Z5389 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6608,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3258,Z7844,Z3258,Z3258⟩⟩,⟨⟨(R u4 Z1009 4),(R (R (R (R Z4735 u8 8) u12 12) u72 72) u84 84),(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R Z1658 u80 80),Z6070,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2528 49),Z7101,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u12 12),Z3830,(R (R (R u4 Z167 4) u8 8) u12 12),(R (R (R u4 Z167 4) u8 8) u12 12)⟩,⟨(R u56 Z1205 56),(R (R Z4854 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1946,Z6354,Z1946,Z1946⟩,⟨(R Z2835 u120 120),(R Z7530 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z502,(R (R Z4031 u8 8) u72 72),Z502,Z502⟩,⟨Z1388,(R Z5078 u84 84),Z1388,Z1388⟩,⟨(R Z2184 u108 108),Z6494,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3037,(R Z7677 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z897,Z4362,Z897,Z897⟩,⟨(R u29 Z1507 29),Z5535,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),Z6666,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3317⟩,⟨⟨Z1108,(R (R Z4755 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1751,Z6118,Z1751,Z1751⟩,⟨Z2575,Z7203,Z2575,Z2575⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1117,(R (R Z4761 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1759,Z6134,Z1759,Z1759⟩,⟨(R u49 Z2586 49),Z7278,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 Z1214 56),(R (R Z4862 u8 8) u72 72),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1954,Z6364,Z1954,Z1954⟩,⟨(R u56 Z2843 56),(R Z7538 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z508,(R (R Z4046 u8 8) u72 72),Z508,Z508⟩,⟨Z1396,Z5097,Z1396,Z1396⟩,⟨Z2189,Z6504,Z2189,Z2189⟩,⟨(R u124 Z3080 124),(R Z7684 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z926,Z4402,Z926,Z926⟩,⟨(R u93 Z1528 93),Z5580,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2365 109),Z6676,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1140,Z1140⟩,⟨(R Z1817 u103 103),Z6186,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,Z7344,Z2628,Z2628⟩⟩,⟨⟨Z293,Z3880,Z293,Z293⟩,⟨(R u93 Z1293 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,(R Z6400 u64 64),Z1976,Z1976⟩,⟨(R u49 Z2895 49),Z7567,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4118 u12 12),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5325 u84 84),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R Z2239 u108 108),Z6546,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7754,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z979,Z4536,Z979,Z979⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5752,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2493 49),(R Z6706 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,(R (R Z4817 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u44 (R u4 Z1836 4) 44),Z6222,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u56 Z2745 56),Z7491,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3991 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,(R (R Z4946 u12 12) u84 84),Z1336,Z1336⟩,⟨(R u56 Z2044 56),Z6436,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2976 124),Z7592,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z688,(R Z4256 u84 84),Z688,Z688⟩,⟨(R u29 Z1470 29),(R Z5362 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6582,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,Z7794,Z3206,Z3206⟩⟩,⟨⟨Z998,Z4671,Z998,Z998⟩,⟨Z1639,Z6036,Z1639,Z1639⟩,⟨(R u113 Z2516 113),Z7027,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,(R (R Z4839 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u109 Z1905 109),Z6270,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2784 u120 120),(R Z7511 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4014 u8 8) u72 72),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1360,(R Z4995 u12 12),Z1360,Z1360⟩,⟨(R u44 Z2150 44),Z6472,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3020 u60 60),Z7638,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z4314,(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u93 Z1496 93),Z5437,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6618,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u29 Z1057 29),(R (R (R Z4740 u8 8) u12 12) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6084,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z7133,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1122,(R (R Z4767 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1763,Z6150,Z1763,Z1763⟩,⟨(R u49 Z2590 49),Z7308,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z255,Z3856,Z255,Z255⟩,⟨Z1229,(R (R Z4869 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1962,Z6372,Z1962,Z1962⟩,⟨(R u56 Z2850 56),Z7543,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z512,(R (R Z4058 u12 12) u84 84),Z512,Z512⟩,⟨Z1406,Z5142,Z1406,Z1406⟩,⟨(R u44 Z2199 44),Z6516,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3087 124),Z7707,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4430,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1532 93),Z5606,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z6683,Z2435,Z2435⟩,Z3327⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3649,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1145,(R (R Z4802 u8 8) u72 72),Z1145,Z1145⟩,⟨(R u44 Z1823 44),Z6194,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 Z2662 124),Z7360,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z297 u72 72),Z3884,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1311,(R Z4906 u12 12),Z1311,Z1311⟩,⟨(R u39 Z1990 39),Z6408,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2928 113),Z7572,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z594,Z4132,Z594,Z594⟩,⟨Z1442,(R Z5333 u84 84),Z1442,Z1442⟩,⟨(R u44 Z2244 44),Z6554,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7760,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z984 u84 84),Z4556,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5773,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2498 49),Z6911,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3417⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3730,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1173,(R (R Z4824 u8 8) u72 72),Z1173,Z1173⟩,⟨Z1847,(R Z6232 u64 64),Z1847,Z1847⟩,⟨(R u56 Z2750 56),Z7496,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3998 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,(R Z4953 u12 12),Z1345,Z1345⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6444,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2985 124),Z7603,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4262 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5373 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6590,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z7806,Z3211,Z3211⟩⟩,⟨⟨Z1002,Z4691,Z1002,Z1002⟩,⟨Z1647,Z6054,Z1647,Z1647⟩,⟨(R u113 Z2521 113),Z7059,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3491⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3797,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1197,(R (R Z4844 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1928,Z6278,Z1928,Z1928⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7517,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z492,(R (R Z4023 u8 8) u72 72),Z492,Z492⟩,⟨Z1370,(R Z5014 u12 12),Z1370,Z1370⟩,⟨Z2170,Z6480,Z2170,Z2170⟩,⟨(R u124 Z3029 124),Z7654,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4326,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,Z5463,Z1500,Z1500⟩,⟨(R u45 Z2337 45),(R Z6628 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z4745 u8 8) u12 12) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,Z6092,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z7158,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1131,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1131,Z1131⟩,⟨Z1799,Z6158,Z1799,Z1799⟩,⟨(R u113 Z2604 113),Z7318,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3868,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4875 u8 8) u72 72),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1967,Z6384,Z1967,Z1967⟩,⟨(R u56 Z2859 56),Z7553,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4074 u12 12),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1410,Z5150,Z1410,Z1410⟩,⟨Z2230,Z6528,Z2230,Z2230⟩,⟨(R u124 Z3096 124),Z7728,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z941,Z4474,Z941,Z941⟩,⟨(R u93 Z1536 93),Z5662,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2482 u108 108),Z6690,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1151,(R (R Z4807 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u4 Z1828 4),Z6202,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2682 49),(R Z7369 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R (R Z3975 u8 8) u12 12) u72 72),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1322,(R Z4916 u12 12),Z1322,Z1322⟩,⟨(R (R u39 Z2002 39) u47 47),Z6416,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2942,Z7578,Z2942,Z2942⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4155,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u124 Z1449 124),(R Z5339 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z6562,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R Z3179 u64 64),Z7772,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z990,Z4593,Z990,Z990⟩,⟨(R u93 Z1590 93),Z5816,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6954,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3738,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1180,(R (R Z4828 u8 8) u72 72),Z1180,Z1180⟩,⟨(R (R Z1866 u68 68) u108 108),Z6246,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2770,Z7502,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4002 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1350,(R Z4964 u12 12),Z1350,Z1350⟩,⟨(R u109 Z2110 109),Z6452,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2990,Z7621,Z2990,Z2990⟩⟩,⟨⟨Z722,(R Z4276 u84 84),Z722,Z722⟩,⟨(R u93 Z1488 93),(R Z5381 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),(R Z6598 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3237 u47 47),Z7834,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z1006 4),Z4731,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R Z1655 u80 80),Z6064,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),Z7087,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3498⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u8 8),Z3826,(R (R u4 Z164 4) u8 8),(R (R u4 Z164 4) u8 8)⟩,⟨Z1201,(R (R Z4850 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1940,(R Z6292 u64 64),Z1940,Z1940⟩,⟨Z2828,Z7523,Z2828,Z2828⟩⟩,⟨⟨Z499,(R (R Z4028 u8 8) u72 72),Z499,Z499⟩,⟨Z1382,(R Z5073 u84 84),Z1382,Z1382⟩,⟨Z2180,Z6488,Z2180,Z2180⟩,⟨(R u124 Z3033 124),Z7663,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4345,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),Z5488,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),Z6660,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3306⟩,⟨⟨Z1096,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1096,Z1096⟩,⟨Z1736,Z6102,Z1736,Z1736⟩,⟨(R u113 Z2557 113),(R Z7169 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1135,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1135,Z1135⟩,⟨(R Z1812 u103 103),Z6170,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2614 113),Z7332,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,Z3876,Z283,Z283⟩,⟨(R u93 Z1281 93),(R (R Z4888 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z6392,Z1972,Z1972⟩,⟨(R (R u56 Z2864 56) u64 64),Z7558,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z547,(R Z4095 u12 12),Z547,Z547⟩,⟨Z1414,(R Z5316 u84 84),Z1414,Z1414⟩,⟨Z2235,Z6536,Z2235,Z2235⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7739,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z957,Z4515,Z957,Z957⟩,⟨(R u29 Z1555 29),Z5724,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6698 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1158,(R (R Z4813 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u44 Z1832 44),Z6214,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2720 113),Z7390,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z3980 u8 8) u72 72),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1329,(R (R Z4941 u12 12) u84 84),Z1329,Z1329⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6428,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2967 u60 60),Z7584,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4182,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1458 124),(R Z5346 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2306 45),Z6570,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3183,Z7787,Z3183,Z3183⟩⟩,⟨⟨Z994,Z4620,Z994,Z994⟩,⟨Z1606,Z5935,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6995,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1184,(R (R Z4833 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R Z1870 u68 68) u108 108),Z6256,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2780,Z7507,Z2780,Z2780⟩⟩,⟨⟨Z466,(R (R Z4010 u8 8) u72 72),Z466,Z466⟩,⟨Z1356,(R Z4977 u12 12),Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z6460,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3011,Z7633,Z3011,Z3011⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z4292 u84 84),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1492 93),(R Z5401 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6610,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3259,(R Z7845 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z1042,(R (R (R Z4736 u8 8) u12 12) u72 72),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6072,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z7112,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3842,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1206,(R (R Z4857 u8 8) u72 72),Z1206,Z1206⟩,⟨Z1947,Z6356,Z1947,Z1947⟩,⟨(R (R Z2836 u103 103) u120 120),Z7531,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z504,(R (R Z4032 u8 8) u72 72),Z504,Z504⟩,⟨Z1391,(R Z5079 u84 84),Z1391,Z1391⟩,⟨(R Z2185 u108 108),Z6496,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3038,Z7678,Z3038,Z3038⟩⟩,⟨⟨Z901,Z4364,Z901,Z901⟩,⟨(R u29 Z1508 29),Z5536,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2361 109),Z6668,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3318⟩,⟨⟨Z1111,(R (R Z4756 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1752,Z6122,Z1752,Z1752⟩,⟨(R u49 Z2576 49),Z7207,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1118,(R (R Z4762 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1760,Z6138,Z1760,Z1760⟩,⟨(R u49 Z2587 49),Z7285,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3850,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 Z1216 56),(R (R Z4863 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1956,Z6366,Z1956,Z1956⟩,⟨(R u56 Z2844 56),Z7540,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z509,(R (R Z4047 u8 8) u72 72),Z509,Z509⟩,⟨Z1400,Z5117,Z1400,Z1400⟩,⟨(R u44 Z2191 44),Z6510,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3082 124),(R Z7696 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z927,Z4414,Z927,Z927⟩,⟨(R u93 Z1529 93),Z5586,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6678,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1142,(R (R Z4799 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1818,Z6188,Z1818,Z1818⟩,⟨(R u56 Z2641 56),Z7351,(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨(R Z294 u72 72),Z3881,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1304,(R (R Z4897 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u39 Z1983 39),Z6402,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2901 49),Z7568,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z562,(R Z4119 u12 12),Z562,Z562⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5327 u84 84),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R Z2240 u108 108),Z6548,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7755,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z980,Z4547,Z980,Z980⟩,⟨(R u29 Z1566 29),Z5754,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2494 49),(R Z6708 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1170,(R (R Z4819 u8 8) u72 72),Z1170,Z1170⟩,⟨(R u4 Z1837 4),Z6226,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u56 Z2747 56),Z7492,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3992 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R (R Z4947 u12 12) u84 84),Z1341,Z1341⟩,⟨Z2067,Z6438,Z2067,Z2067⟩,⟨Z2979,(R Z7596 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z696 u13 13),(R Z4258 u84 84),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1474 29),(R Z5363 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z6584,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,(R Z7796 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u4 Z999 4),Z4672,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1641,Z6038,Z1641,Z1641⟩,⟨(R u113 Z2517 113),Z7029,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1194,(R (R Z4840 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u109 Z1906 109),Z6272,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z7512,Z2785,Z2785⟩⟩,⟨⟨Z486,(R (R Z4015 u8 8) u72 72),Z486,Z486⟩,⟨Z1362,(R Z5005 u12 12),Z1362,Z1362⟩,⟨(R u44 Z2151 44),Z6474,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3023 u60 60),Z7641,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4316,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1497 93),Z5441,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z6620,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3293⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4741 u8 8) u12 12) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6086,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z7141,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1124,Z1124⟩,⟨Z1765,Z6154,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z7311,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z267,Z3857,Z267,Z267⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z4870 u8 8) u72 72),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1963,Z6378,Z1963,Z1963⟩,⟨(R u56 Z2852 56),Z7544,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4062 u12 12),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1407,Z5146,Z1407,Z1407⟩,⟨Z2209,Z6518,Z2209,Z2209⟩,⟨(R u124 Z3089 124),Z7718,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z933 u84 84),Z4450,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1533 93),Z5608,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6684,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3328⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1146,(R (R Z4803 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u4 Z1825 4),Z6196,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2668 124),(R Z7361 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z298,Z3885,Z298,Z298⟩,⟨Z1316,(R Z4907 u12 12),Z1316,Z1316⟩,⟨(R u39 Z1996 39),Z6410,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2933 113),Z7573,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4147,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u124 Z1443 124),(R Z5334 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2247 44),Z6556,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7761,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z985 u84 84),Z4561,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1580 93),Z5778,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z6928,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3422⟩⟩,⟨⟨⟨Z88,Z3732,Z88,Z88⟩,⟨Z1174,(R (R Z4825 u8 8) u72 72),Z1174,Z1174⟩,⟨Z1850,Z6238,Z1850,Z1850⟩,⟨Z2754,Z7498,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3999 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,(R Z4955 u12 12),Z1347,Z1347⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6446 u64 64),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2986 124),Z7606,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4265 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5375 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6592,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7808,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z1003 4),Z4702,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1650,Z6056,Z1650,Z1650⟩,⟨Z2522,Z7066,Z2522,Z2522⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3799,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1198,(R (R Z4847 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1936,Z6282,Z1936,Z1936⟩,⟨(R u56 Z2796 56),Z7518,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z496,(R (R Z4024 u8 8) u72 72),Z496,Z496⟩,⟨Z1374,(R Z5015 u12 12),Z1374,Z1374⟩,⟨Z2171,Z6482,Z2171,Z2171⟩,⟨(R u124 Z3030 124),Z7658,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4328,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),Z5464,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z6654,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3300⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z4746 u8 8) u12 12) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1723,Z6094,Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z7163,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1132,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1132,Z1132⟩,⟨Z1800,Z6162,Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z7320,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3873,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z4883 u8 8) u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1968,Z6386,Z1968,Z1968⟩,⟨(R (R u56 Z2861 56) u64 64),Z7554,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z541,(R Z4078 u12 12),Z541,Z541⟩,⟨Z1411,Z5155,Z1411,Z1411⟩,⟨Z2231,(R Z6530 u64 64),Z2231,Z2231⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7733,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z942,Z4494,Z942,Z942⟩,⟨Z1552,Z5666,Z1552,Z1552⟩,⟨(R (R Z2483 u80 80) u108 108),Z6692,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1152,(R (R Z4808 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u44 Z1829 44),Z6204,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2708 113),Z7371,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R (R Z3976 u8 8) u12 12) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1323,(R Z4919 u12 12),Z1323,Z1323⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,⟨Z2946,Z7580,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4165,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1451,(R Z5342 u84 84),Z1451,Z1451⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z6564,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨(R Z3180 u64 64),Z7774,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z991,Z4602,Z991,Z991⟩,⟨(R u93 Z1592 93),Z5852,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z6965,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3739,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1181,(R (R Z4829 u8 8) u72 72),Z1181,Z1181⟩,⟨(R Z1867 u68 68),Z6248,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2777,Z7503,Z2777,Z2777⟩⟩,⟨⟨Z455,(R (R Z4006 u8 8) u72 72),Z455,Z455⟩,⟨Z1353,(R Z4965 u12 12),Z1353,Z1353⟩,⟨(R u109 Z2115 109),Z6454,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2991,(R Z7622 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4277 u84 84),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1489 93),(R Z5383 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R Z6600 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,Z7835,Z3242,Z3242⟩⟩,⟨⟨Z1007,Z4732,Z1007,Z1007⟩,⟨(R Z1656 u80 80),Z6066,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),Z7089,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3500⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u12 12),Z3827,(R (R u4 Z165 4) u12 12),(R (R u4 Z165 4) u12 12)⟩,⟨Z1202,(R (R Z4852 u8 8) u72 72),Z1202,Z1202⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,⟨Z2831,Z7525,Z2831,Z2831⟩⟩,⟨⟨Z500,(R (R Z4029 u8 8) u72 72),Z500,Z500⟩,⟨Z1383,(R Z5074 u84 84),Z1383,Z1383⟩,⟨Z2182,(R Z6490 u64 64),Z2182,Z2182⟩,⟨(R u124 Z3034 124),Z7673,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z883,Z4350,Z883,Z883⟩,⟨(R u29 Z1505 29),Z5521,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),Z6662,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z1101,(R (R Z4753 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1749,Z6106,Z1749,Z1749⟩,⟨(R u113 Z2558 113),Z7183,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1136,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1136,Z1136⟩,⟨(R Z1813 u103 103),Z6178,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2615 113),Z7334,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,⟨(R u93 Z1286 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,Z6394,Z1973,Z1973⟩,⟨(R (R u56 Z2865 56) u64 64),Z7559,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z548,(R Z4099 u12 12),Z548,Z548⟩,⟨Z1415,(R Z5317 u84 84),Z1415,Z1415⟩,⟨(R Z2236 u108 108),Z6538,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7740 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z959,Z4519,Z959,Z959⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5737,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6700 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1160,(R (R Z4814 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u44 (R u4 Z1833 4) 44),Z6216,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨Z2731,Z7395,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z3986 u8 8) u72 72) u84 84),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1330,(R (R Z4942 u12 12) u84 84),Z1330,Z1330⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6430,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z2970 u60 60),Z7585,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4183,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1460 u84 84),(R Z5353 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6572,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3195,Z7789,Z3195,Z3195⟩⟩,⟨⟨(R u4 Z995 4),Z4649,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u16 Z1623 16),Z5939,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2513 113),Z7007,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R (R Z4836 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1871,Z6258,Z1871,Z1871⟩,⟨(R Z2781 u120 120),Z7508,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z476,(R (R Z4011 u8 8) u72 72),Z476,Z476⟩,⟨Z1357,(R Z4980 u12 12),Z1357,Z1357⟩,⟨Z2133,Z6462,Z2133,Z2133⟩,⟨Z3012,Z7634,Z3012,Z3012⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z4294 u84 84),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1493 93),(R Z5407 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6612,Z2329,Z2329⟩,⟨Z3260,Z7846,Z3260,Z3260⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4737 u8 8) u12 12) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6078,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z7113,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3843,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u56 Z1208 56),(R (R Z4858 u8 8) u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1948,Z6358,Z1948,Z1948⟩,⟨(R (R Z2837 u103 103) u120 120),Z7533,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z505,(R (R Z4042 u8 8) u72 72),Z505,Z505⟩,⟨Z1392,Z5091,Z1392,Z1392⟩,⟨(R Z2186 u108 108),Z6498,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3044,Z7680,Z3044,Z3044⟩⟩,⟨⟨Z904,Z4366,Z904,Z904⟩,⟨(R u29 Z1509 29),Z5537,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2362 109),(R Z6670 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3319⟩,⟨⟨Z1112,(R (R Z4757 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1753,Z6126,Z1753,Z1753⟩,⟨(R u49 Z2577 49),Z7234,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3582⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36334 ok36334)
