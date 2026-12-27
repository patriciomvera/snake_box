import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31377 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107503651) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 131954818482248) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443449557) (lf 1080981571198697536) (lf 16443449557) (lf 16443449557)) (node (lf 16577650871) (lf 1130537660177088582) (lf 16577650871) (lf 16577650871))) (node (node (lf 900812293645844612) (lf 105558351282211) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1098981675319574692) (lf 8265060173910305767468) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16980353229) (lf 1144046261109768278) (lf 16980353229) (lf 16980353229)) (node (lf 17248821441) (lf 972868788104249352) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139004465157) (lf 6641602571436743295004) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953559197) (lf 8265105211006091182126) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 698140415144149006) (lf 7047274535) (lf 7047274535)) (node (lf 3375425) (lf 1153003977911222292) (lf 3375425) (lf 3375425))) (node (node (lf 1400995) (lf 131951864954908) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 8265006136212335362102) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203907735787) (lf 140747555692566) (lf 140203907735787) (lf 140203907735787)) (node (lf 3277173) (lf 140748628820006) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1089541) (lf 810743601377476654) (lf 1089541) (lf 1089541)) (node (lf 61026184060971) (lf 1135024765116842070) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311441649815) (lf 8265096218100487585864) (lf 119311441649815) (lf 119311441649815)) (node (lf 17181868248) (lf 17181925456) (lf 17181868248) (lf 17181868248))) (node (node (lf 9887797121270128132100) (lf 109962102161480) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968418983) (lf 9298167914032467279916) (lf 135801968418983) (lf 135801968418983)) (node (lf 17114587351) (lf 747682759421771784) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 666609716033650700) (lf 3293449) (lf 3293449))) (node (node (lf 188435) (lf 7527055294175667142684) (lf 188435) (lf 188435)) (node (lf 516143) (lf 1080963978207084596) (lf 516143) (lf 516143)) (node (lf 1621353597059760200) (lf 1062934733740933134) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408207) (lf 1153056754470141972) (lf 3408207) (lf 3408207))) (node (node (lf 8412490009117514285188) (lf 783720904437121068) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162573) (lf 9298077847537477845046) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175186156) (lf 1071946881670430756) (lf 16175186156) (lf 16175186156)) (node (lf 3539325) (lf 1108015258624950320) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1351813) (lf 864790088998453300) (lf 1351813) (lf 1351813)) (node (lf 131403384938639) (lf 9371729710346070769708) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709622509769) (lf 1080980472492359756) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445872513900345131196) (lf 138005084799080) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 112711552966797) (lf 139646433083459) (lf 112711552966797) (lf 112711552966797)) (node (lf 1007677) (lf 7527091332868290822190) (lf 1007677) (lf 1007677)) (node (lf 843843) (lf 1098963530357309448) (lf 843843) (lf 843843)) (node (lf 3473695) (lf 9076861010750892507148) (lf 3473695) (lf 3473695))) (node (node (lf 188425) (lf 9371756723147742019612) (lf 188425) (lf 188425)) (node (lf 680003) (lf 9371846808334429126708) (lf 680003) (lf 680003)) (node (lf 68726792233005) (lf 85222083919892) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359067) (lf 747687703466000420) (lf 3359067) (lf 3359067))) (node (node (lf 127005875364007) (lf 131953073651758) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556239) (lf 9298167919530025418806) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329169461) (lf 1062940781927301158) (lf 68727329169461) (lf 68727329169461)) (node (lf 864776894858919964) (lf 17181638736) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 10134610055) (lf 864791188308672547) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 9297978762848117375020) (lf 16308936883) (lf 16308936883)) (node (lf 1827019) (lf 131956428505166) (lf 1827019) (lf 1827019)) (node (lf 141304359002353) (lf 140754334695542) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1204243) (lf 1144037459110920259) (lf 1204243) (lf 1204243)) (node (lf 2056363) (lf 7527172397661583638574) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 137998104920076) (lf 7315726437) (lf 7315726437)) (node (lf 3391789) (lf 118756785651726) (lf 3391789) (lf 3391789))) (node (node (lf 4228046863) (lf 9298023790048298139676) (lf 4228046863) (lf 4228046863)) (node (lf 98531217821735768226848834) (lf 9371900851529957670964) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104127590573) (lf 137998776008726) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309923) (lf 1153030367264423972) (lf 3309923) (lf 3309923))) (node (node (lf 90068884478223274941366282) (lf 963870387090407478) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7718215763) (lf 8265060184905422045248) (lf 7718215763) (lf 7718215763)) (node (lf 9298262528114529304756) (lf 129752774836272) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 1134996726765027356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783720904101576748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 1008918477992099916) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832803989) (lf 9298167925027583557696) (lf 14832803989) (lf 14832803989)) (node (lf 140204310192311) (lf 140750776918086) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9597722763) (lf 963875884313002048) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675319459988) (lf 963864884029276204) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510338135) (lf 9372081019704308629600) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 972886380290555912) (lf 3219847) (lf 3219847))) (node (node (lf 117110136283283) (lf 7527046286976412385308) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091061) (lf 1080987067548958766) (lf 16980091061) (lf 16980091061)) (node (lf 7986798663) (lf 747682759824424974) (lf 7986798663) (lf 7986798663)) (node (lf 3522881) (lf 738671709728833556) (lf 3522881) (lf 3522881))) (node (node (lf 10773348927599370608674) (lf 1080980469271134236) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 119310502125705) (lf 900819986267308086) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203907735727) (lf 90170355744804) (lf 140203907735727) (lf 140203907735727)) (node (lf 3252619) (lf 9076861025044543668262) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 864786790463569966) (lf 1409392645) (lf 1409392645)) (node (lf 34637904994319) (lf 1144037461929738336) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804653068487) (lf 9298122893429356281928) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 130856380489838) (lf 2072827) (lf 2072827))) (node (node (lf 13758472331) (lf 1144024264971190339) (lf 13758472331) (lf 13758472331)) (node (lf 135801968320663) (lf 6715425586424339398702) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556818512) (lf 891797947497889800) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244303) (lf 972867688861040652) (lf 3244303) (lf 3244303))) (node (node (lf 5838921751) (lf 8264925057125391384604) (lf 5838921751) (lf 5838921751)) (node (lf 12953575599) (lf 7527136372163099492404) (lf 12953575599) (lf 12953575599)) (node (lf 7449960523) (lf 1130538755930636302) (lf 7449960523) (lf 7449960523)) (node (lf 3293521) (lf 738672807629848598) (lf 3293521) (lf 3293521))) (node (node (lf 30239724199943) (lf 918828893258481708) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906480331) (lf 1008906378532208694) (lf 15906480331) (lf 15906480331)) (node (lf 7986913395) (lf 1130538757407031332) (lf 7986913395) (lf 7986913395)) (node (lf 3473791) (lf 1062958370958999622) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2617319431) (lf 954862087988478004) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 810742496161595436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101272277) (lf 1080987069562224716) (lf 15101272277) (lf 15101272277)) (node (lf 2089087) (lf 1130534364192292972) (lf 2089087) (lf 2089087))) (node (node (lf 5301723147) (lf 131955623747668) (lf 5301723147) (lf 5301723147)) (node (lf 1548467) (lf 8264961095818015064110) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 140747891343368) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 7305586271203111387150) (lf 3195173) (lf 3195173))) (node (node (lf 1269907) (lf 819740899323330588) (lf 1269907) (lf 1269907)) (node (lf 15369674953) (lf 8265060178308352278580) (lf 15369674953) (lf 15369674953)) (node (lf 132507057873101) (lf 85222084116500) (lf 132507057873101) (lf 132507057873101)) (node (lf 3490139) (lf 1153012775078117412) (lf 3490139) (lf 3490139))) (node (node (lf 8486285992611741450374) (lf 864790095776448564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 9372080996614564446262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662517) (lf 1130537658029604902) (lf 16443662517) (lf 16443662517)) (node (lf 918823944650850332) (lf 1108015258624950352) (lf 918823944650850332) (lf 918823944650850332)))) (node (node (node (lf 13355901063) (lf 100060793167926) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 7822284272944942678060) (lf 1482805) (lf 1482805)) (node (lf 2056403) (lf 139654083887182) (lf 2056403) (lf 2056403)) (node (lf 17249067233) (lf 7305577260705321746440) (lf 17249067233) (lf 17249067233))) (node (node (lf 12013707411) (lf 1144052852273938499) (lf 12013707411) (lf 12013707411)) (node (lf 4362575925) (lf 918829986730311726) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 137998105182220) (lf 7315693605) (lf 7315693605)) (node (lf 3178801) (lf 118756785913870) (lf 3178801) (lf 3178801))) (node (node (lf 1288081174635397134) (lf 8265042150715703230492) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 98531217821735768159698950) (lf 9371909858729212428340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298240007368016167084) (lf 137998776270870) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309929) (lf 1071946878650286116) (lf 3309929) (lf 3309929))) (node (node (lf 11745452171) (lf 1144014372185554998) (lf 11745452171) (lf 11745452171)) (node (lf 14295916691) (lf 954868679756595264) (lf 14295916691) (lf 14295916691)) (node (lf 69826975162455) (lf 138005084799024) (lf 69826975162455) (lf 69826975162455)) (lf 94569275613228)))) (node (node (node (node (lf 1335429) (lf 918828892922937388) (lf 1335429) (lf 1335429)) (node (lf 846771849111306380) (lf 123156577386574) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426781003847) (lf 9372081002112122585152) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896665) (lf 10402725968) (lf 16577896665) (lf 16577896665))) (node (node (lf 13624270987) (lf 131954280759331) (lf 13624270987) (lf 13624270987)) (node (lf 3691307031) (lf 1144008871808450604) (lf 3691307031) (lf 3691307031)) (node (lf 6376054863) (lf 1130480481410842632) (lf 6376054863) (lf 6376054863)) (node (lf 3416479) (lf 140746615816200) (lf 3416479) (lf 3416479))) (node (node (lf 117110136283269) (lf 8264916049926136627228) (lf 117110136283269) (lf 117110136283269)) (node (lf 9298023808193998979228) (lf 1144046258425413678) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16040911047) (lf 891797947900542990) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 118757188567060) (lf 3293511) (lf 3293511))) (node (node (lf 125905692598437) (lf 9298122869240100470812) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302231115) (lf 1080973873946099766) (lf 5302231115) (lf 5302231115)) (node (lf 9372026984762366017710) (lf 90168208523300) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3187075) (lf 14496170032) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 1008901980485607470) (lf 10000343173) (lf 10000343173)) (node (lf 34637770711055) (lf 6641611587432091074604) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191327264458147414166) (lf 1135039060915486792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 138005219836022) (lf 2072701) (lf 2072701))) (node (node (lf 10537246853) (lf 1135019267223158860) (lf 10537246853) (lf 10537246853)) (node (lf 1107986125593821334) (lf 7822230230848925761582) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17248821471) (lf 118757658787848) (lf 17248821471) (lf 17248821471)) (node (lf 3391773) (lf 76971183046668) (lf 3391773) (lf 3391773))) (node (node (lf 100065692762246) (lf 6715425576528734748700) (lf 100065692762246) (lf 100065692762246)) (node (lf 17114325167) (lf 1080969475765305396) (lf 17114325167) (lf 17114325167)) (node (lf 16040943819) (lf 1130485979774369812) (lf 16040943819) (lf 16040943819)) (node (lf 3391829) (lf 972868789043773462) (lf 3391829) (lf 3391829))) (node (node (lf 10847144912192639614982) (lf 1144008874627416108) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832738445) (lf 8265096208204882935862) (lf 14832738445) (lf 14832738445)) (node (lf 16443662515) (lf 891803996086911014) (lf 16443662515) (lf 16443662515)) (node (lf 774708756574732316) (lf 1071975471858434118) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 4764852231) (lf 1008905283517022260) (lf 4764852231) (lf 4764852231)) (node (lf 167129056133164) (lf 9297969755648862617644) (lf 167129056133164) (lf 167129056133164)) (node (lf 778323) (lf 9372081008709192351820) (lf 778323) (lf 778323)) (node (lf 115457101795695841518534718) (lf 1108015258960576620) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11745222795) (lf 1008923970718318659) (lf 11745222795) (lf 11745222795)) (node (lf 1564851) (lf 7527136368864564609070) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 698139315498287116) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 738668409583337486) (lf 3162407) (lf 3162407))) (node (node (lf 1279055281468375052) (lf 9297978754052024352796) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 125358554317000) (lf 963869282075787316) (lf 125358554317000) (lf 125358554317000)) (node (lf 130307900154029) (lf 1130537656821645332) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408225) (lf 90166933192740) (lf 3408225) (lf 3408225))) (node (node (lf 92919873962120) (lf 1008905283852566580) (lf 92919873962120) (lf 92919873962120)) (node (lf 53331750412361) (lf 7896107289032050409536) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980549845) (lf 108862053597232) (lf 16980549845) (lf 16980549845)) (node (lf 954852741669879836) (lf 1108015265201700972) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 4899020807) (lf 131953610481718) (lf 4899020807) (lf 4899020807)) (node (lf 7852171285) (lf 9298023798844391161900) (lf 7852171285) (lf 7852171285)) (node (lf 9224371956932425629850) (lf 9371954912317672259668) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249050865) (lf 8707529810309797806088) (lf 17249050865) (lf 17249050865))) (node (node (lf 7748434236364146507923) (lf 900812294920405020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 1080976072432517166) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 137998105378828) (lf 15906676901) (lf 15906676901)) (node (lf 3195187) (lf 140751985033230) (lf 3195187) (lf 3195187))) (node (node (lf 1843393) (lf 918820091125661724) (lf 1843393) (lf 1843393)) (node (lf 117661167575174) (lf 1135039059573309492) (lf 117661167575174) (lf 117661167575174)) (node (lf 9298240007367613317292) (lf 85222218334230) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3162479) (lf 118758262505508) (lf 3162479) (lf 3162479))) (node (node (lf 1417261) (lf 1008911880922333248) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1135012667535769664) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 118760544624710) (lf 17114783987) (lf 17114783987)) (lf 105564391891008)))) (node (node (node (node (lf 1204363) (lf 131952938418211) (lf 1204363) (lf 1204363)) (node (lf 1062952877763625100) (lf 1008922876038611028) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12617996332616565440534) (lf 1008916274136858696) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17181884660) (lf 130852286480464) (lf 17181884660) (lf 17181884660))) (node (node (lf 42333143932933) (lf 1135012670153392192) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424633258023) (lf 1080981569856520236) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 698140414741495816) (lf 778319) (lf 778319)) (node (lf 3547567) (lf 140751984984072) (lf 3547567) (lf 3547567))) (node (node (lf 954862087049461892) (lf 6641611578635998052380) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523358271) (lf 7527091336166825705524) (lf 8523358271) (lf 8523358271)) (node (lf 15503777959) (lf 118757658837006) (lf 15503777959) (lf 15503777959)) (node (lf 3375437) (lf 1071975468502990868) (lf 3375437) (lf 3375437))) (node (node (lf 99517413499013) (lf 9371954881531346681884) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772246155) (lf 7822338321638029361206) (lf 15772246155) (lf 15772246155)) (node (lf 1144045712696983726) (lf 90168208719908) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3416479) (lf 14496366640) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 1135002771931029550) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 783720898397323308) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 131955086180428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065690684) (lf 138004547862632) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 13758603405) (lf 123151745400899) (lf 13758603405) (lf 13758603405)) (node (lf 450613) (lf 9297969756748374245422) (lf 450613) (lf 450613)) (node (lf 843877) (lf 1062934733338279944) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 118756651696140) (lf 3522845) (lf 3522845))) (node (node (lf 117659959222406) (lf 810733700068573212) (lf 117659959222406) (lf 117659959222406)) (node (lf 17248559293) (lf 7822320306140008218676) (lf 17248559293) (lf 17248559293)) (node (lf 68726792478797) (lf 1130494775867523092) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408215) (lf 1071939182068891670) (lf 3408215) (lf 3408215))) (node (node (lf 100616656707719) (lf 900815594260594734) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028331806791) (lf 1080981570527608886) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 118758397141030) (lf 2007157) (lf 2007157)) (node (lf 810733699330375708) (lf 14496366672) (lf 810733699330375708) (lf 810733699330375708)))) (node (node (node (lf 9597689991) (lf 131953475477556) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 819749695416352812) (lf 3691421747) (lf 3691421747)) (node (lf 1810635) (lf 1008923970718318670) (lf 1810635) (lf 1810635)) (node (lf 9445881521099733975230) (lf 140754334629998) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1171597) (lf 1144031961552699459) (lf 1171597) (lf 1171597)) (node (lf 1466539) (lf 8265006131814288850990) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 1130493675819008012) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 9002749776382260445198) (lf 3309863) (lf 3309863))) (node (node (lf 10537312397) (lf 864776895597117468) (lf 10537312397) (lf 10537312397)) (node (lf 125358554316932) (lf 1144013269854961716) (lf 125358554316932) (lf 125358554316932)) (node (lf 139104396091597) (lf 1130493676490096662) (lf 139104396091597) (lf 139104396091597)) (node (lf 3539297) (lf 891802893152731172) (lf 3539297) (lf 3539297))) (node (node (lf 11342758024) (lf 864791195288076342) (lf 11342758024) (lf 11342758024)) (node (lf 1513262256791076936) (lf 9371846814931498893376) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443416757) (lf 14496784432) (lf 16443416757) (lf 16443416757)) (node (lf 1008895937198424092) (lf 9076897092324469669996) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 13490004103) (lf 1144014369366499382) (lf 13490004103) (lf 13490004103)) (node (lf 103915996881045) (lf 7822320301741961707564) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101304989) (lf 1080987070233313366) (lf 15101304989) (lf 15101304989)) (node (lf 141304224686273) (lf 675614717875765256) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1946329093) (lf 1008898685977493532) (lf 1946329093) (lf 1946329093)) (node (lf 8389107757) (lf 1008901980485697582) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 1130534357749841932) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 675621311187435540) (lf 3473723) (lf 3473723))) (node (node (lf 352291) (lf 9371864809538799108124) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 7527136373262611120182) (lf 1646665) (lf 1646665)) (node (lf 69826438291535) (lf 1130534358420930582) (lf 69826438291535) (lf 69826438291535)) (node (lf 3309935) (lf 140748495061028) (lf 3309935) (lf 3309935))) (node (node (lf 26941055082509) (lf 109962437705800) (lf 26941055082509) (lf 26941055082509)) (node (lf 186924762046484) (lf 1080980471687053376) (lf 186924762046484) (lf 186924762046484)) (node (lf 17114783959) (lf 1062958374113345606) (lf 17114783959) (lf 17114783959)) (lf 11275624526))))) (node (node (node (node (node (lf 155653) (lf 16107503779) (lf 155653) (lf 155653)) (node (lf 90673421238059478307651620) (lf 1135017068535447624) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564368533) (lf 9298122889031309770816) (lf 14564368533) (lf 14564368533)) (node (lf 140204310421687) (lf 1107994370387132486) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1006739467) (lf 105564055650368) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675319574676) (lf 1080976072298299436) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832738461) (lf 9372081014206750490710) (lf 14832738461) (lf 14832738461)) (node (lf 9482770506746634698944) (lf 74772159791112) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 46732801187861) (lf 6715389547731715719196) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980123837) (lf 1080981569990737966) (lf 16980123837) (lf 16980123837)) (node (lf 7986864231) (lf 1130485979371716622) (lf 7986864231) (lf 7986864231)) (node (lf 3408193) (lf 7305649324896429572116) (lf 3408193) (lf 3408193))) (node (node (lf 1466531) (lf 1134992876326469660) (lf 1466531) (lf 1466531)) (node (lf 1477224663142154248) (lf 1080969475899523126) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 132507192090799) (lf 140754333909014) (lf 132507192090799) (lf 132507192090799)) (node (lf 3342709) (lf 118758396526630) (lf 3342709) (lf 3342709)))) (node (node (node (lf 872488965) (lf 819750793317302307) (lf 872488965) (lf 872488965)) (node (lf 34637904994343) (lf 1144031964371599446) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804250415255) (lf 1080980472223924296) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056315) (lf 14496784488) (lf 2056315) (lf 2056315))) (node (node (lf 9887797121271134789642) (lf 954873077803057219) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 135801968418967) (lf 9371954890327439704108) (lf 135801968418967) (lf 135801968418967)) (node (lf 139653010940118) (lf 1130494775062216712) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326217) (lf 972858892767887372) (lf 3326217) (lf 3326217))) (node (node (lf 188423) (lf 783712102304301084) (lf 188423) (lf 188423)) (node (lf 8523341871) (lf 9297978767246163886132) (lf 8523341871) (lf 8523341871)) (node (lf 197919140266056) (lf 1071941932995690510) (lf 197919140266056) (lf 197919140266056)) (node (lf 3457359) (lf 6125057705276382412822) (lf 3457359) (lf 3457359))) (node (node (lf 8412526037914533249156) (lf 810742502201393196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1495254455284244554) (lf 9371864823832450269238) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 140753663541484) (lf 1130534359360454692) (lf 140753663541484) (lf 140753663541484)) (node (lf 3359103) (lf 140753461166128) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1105927) (lf 900818892459933748) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 6715425585324827770924) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101272279) (lf 1080981572004003916) (lf 15101272279) (lf 15101272279)) (node (lf 9445872513900345000124) (lf 135250333057128) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7527046286980775231620) (lf 963886874261880899) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1007679) (lf 819750794927980590) (lf 1007679) (lf 1007679)) (node (lf 942187) (lf 1130537656016338952) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 6051198666989325418510) (lf 3490079) (lf 3490079))) (node (node (lf 172041) (lf 7084369465202851627036) (lf 172041) (lf 172041)) (node (lf 14295867593) (lf 918833285265195060) (lf 14295867593) (lf 14295867593)) (node (lf 13429788191944845590604) (lf 137998642053140) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3391835) (lf 972868789983297572) (lf 3391835) (lf 3391835))) (node (node (lf 127005338427527) (lf 1135002774884286510) (lf 127005338427527) (lf 127005338427527)) (node (lf 61028197523471) (lf 9371954895824997842998) (lf 61028197523471) (lf 61028197523471)) (node (lf 13724904574675183108148) (lf 1130533259983028262) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 900805692213190684) (lf 129749620686928) (lf 900805692213190684) (lf 900805692213190684)))) (node (node (node (lf 11208351879) (lf 864791194952532022) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 9371765739143089799212) (lf 12282388627) (lf 12282388627)) (node (lf 2056415) (lf 1135030259721961550) (lf 2056415) (lf 2056415)) (node (lf 141304359002337) (lf 6124949611188743929864) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1543675923) (lf 138554572243011) (lf 1543675923) (lf 1543675923)) (node (lf 2056347) (lf 900815588220796974) (lf 2056347) (lf 2056347)) (node (lf 7852597349) (lf 891797947766325260) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 140747018207246) (lf 3457325) (lf 3457325))) (node (node (lf 157236471185422) (lf 9371810766343270563868) (lf 157236471185422) (lf 157236471185422)) (node (lf 98530627489893313900199942) (lf 8265105214304626065460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497500845) (lf 891797948437413910) (lf 130307497500845) (lf 130307497500845)) (node (lf 3178857) (lf 118758262308900) (lf 3178857) (lf 3178857))) (node (node (lf 11745468587) (lf 1008906383364194358) (lf 11745468587) (lf 11745468587)) (node (lf 102158438002440724053245970) (lf 1080976073640476736) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 138004547862576) (lf 2023543) (lf 2023543)) (lf 1134992876326379548)))) (node (node (node (node (lf 1106053) (lf 810742501865848876) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 131955086917708) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443416725) (lf 9371954901322555981888) (lf 16443416725) (lf 16443416725)) (node (lf 135805189939383) (lf 140754334302278) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11476770955) (lf 963875879145463872) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 1008900880974069804) (lf 1499191) (lf 1499191)) (node (lf 6510338127) (lf 1144052859924365436) (lf 6510338127) (lf 6510338127)) (node (lf 3227907) (lf 1153030365385375752) (lf 3227907) (lf 3227907))) (node (node (lf 99516339626117) (lf 774704903049543708) (lf 99516339626117) (lf 99516339626117)) (node (lf 12684992669) (lf 9298167915131978907694) (lf 12684992669) (lf 12684992669)) (node (lf 7986798631) (lf 1130494775464869902) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 118757188304916) (lf 3547567) (lf 3547567))) (node (node (lf 10773348923200854310916) (lf 9371900838335818137628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564270217) (lf 7822320307239519846454) (lf 14564270217) (lf 14564270217)) (node (lf 140203773485231) (lf 137999715532836) (lf 140203773485231) (lf 140203773485231)) (node (lf 3277175) (lf 1153052357631524902) (lf 3277175) (lf 3277175)))) (node (node (node (lf 2483134469) (lf 918829986595848227) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060943) (lf 138554572603516) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976533143) (lf 9371909869724328706120) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 130856380227694) (lf 2089211) (lf 2089211))) (node (node (lf 95118293049483) (lf 954875276826345539) (lf 95118293049483) (lf 95118293049483)) (node (lf 855784546461073558) (lf 7084360467899201519662) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 23623114846) (lf 1130512367248523272) (lf 23623114846) (lf 23623114846)) (node (lf 3375385) (lf 738667311682322444) (lf 3375385) (lf 3375385))) (node (node (lf 5838921751) (lf 1080959578549895196) (lf 5838921751) (lf 5838921751)) (node (lf 17114341567) (lf 864790089736650804) (lf 17114341567) (lf 17114341567)) (node (lf 16040960235) (lf 140747891392526) (lf 16040960235) (lf 16040960235)) (node (lf 3195219) (lf 972867689532129302) (lf 3195219) (lf 3195219))) (node (node (lf 10846928735012479320070) (lf 963864889532268588) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758980237) (lf 131953609785398) (lf 13758980237) (lf 13758980237)) (node (lf 7986896979) (lf 140754334023716) (lf 7986896979) (lf 7986896979)) (node (lf 3506559) (lf 1071965570347958342) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4764803079) (lf 963869282075574307) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 7896017206044386557996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564368585) (lf 9371954907919625748556) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529118) (lf 1099008061853302892) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5301723143) (lf 131955623100483) (lf 5301723143) (lf 5301723143)) (node (lf 1548459) (lf 1080963977804431406) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 140754333794312) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 675618014800035854) (lf 3227941) (lf 3227941))) (node (node (lf 1269899) (lf 7896026204447548293148) (lf 1269899) (lf 1269899)) (node (lf 14295834757) (lf 1080976072835170356) (lf 14295834757) (lf 14295834757)) (node (lf 132507057873069) (lf 137998642249748) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539291) (lf 891802890870849572) (lf 3539291) (lf 3539291))) (node (node (lf 8486322021408760414342) (lf 900818892795478068) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644899552838074382) (lf 7527172407557188288576) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664576213) (lf 1107976778201088038) (lf 139104664576213) (lf 139104664576213)) (node (lf 918820090991370268) (lf 129756868477032) (lf 918820090991370268) (lf 918820090991370268)))) (node (node (node (lf 13356032135) (lf 954863182198366262) (lf 13356032135) (lf 13356032135)) (node (lf 3557187605) (lf 7896071249239915102252) (lf 3557187605) (lf 3557187605)) (node (lf 1728667) (lf 1144052852273938510) (lf 1728667) (lf 1728667)) (node (lf 17249067201) (lf 666607517010395144) (lf 17249067201) (lf 17249067201))) (node (node (lf 14161191059) (lf 783718704608559132) (lf 14161191059) (lf 14161191059)) (node (lf 4362575917) (lf 7822338317239982850094) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 118757658820620) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 78072305549326) (lf 3211569) (lf 3211569))) (node (node (lf 1581213) (lf 1080973872201269276) (lf 1581213) (lf 1581213)) (node (lf 127008023060679) (lf 1080987067951611956) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855504637150434525356) (lf 118757658902550) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342697) (lf 1098968476817162276) (lf 3342697) (lf 3342697))) (node (node (lf 15772016811) (lf 900825489865244736) (lf 15772016811) (lf 15772016811)) (node (lf 16309215443) (lf 963875879145553984) (lf 16309215443) (lf 16309215443)) (node (lf 69826975031351) (lf 138005219033136) (lf 69826975031351) (lf 69826975031351)) (lf 95668787241006)))) (node (node (node (node (lf 1138823) (lf 954857684640227372) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674276) (lf 16107503694) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426781003799) (lf 1080976074177347656) (lf 65426781003799) (lf 65426781003799)) (node (lf 17249001689) (lf 16845176912) (lf 17249001689) (lf 17249001689))) (node (node (lf 7453250302387237781643) (lf 131954281570368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7986405415) (lf 8265096202707324796972) (lf 7986405415) (lf 7986405415)) (node (lf 8523604055) (lf 698136016694919176) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 118756383457288) (lf 3449251) (lf 3449251))) (node (node (lf 810733704834072708) (lf 1080958479038251036) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564735) (lf 9372080992216517935150) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 1130512367651176462) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 81370840432660) (lf 3342663) (lf 3342663))) (node (node (lf 99517145063557) (lf 9371909845535072895004) (lf 99517145063557) (lf 99517145063557)) (node (lf 99740291179273090748661770) (lf 9298059833138968330294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913796782) (lf 118758262923300) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3219847) (lf 6979977264) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 131953073610798) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 6715398563727063498796) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571222) (lf 1144046260170244168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436586065756268) (lf 17181638779) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11610988677) (lf 1135019264605519939) (lf 11610988677) (lf 11610988677)) (node (lf 1107989974220062870) (lf 7896017207143898185774) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305049) (lf 138003205914632) (lf 15101305049) (lf 15101305049)) (node (lf 3440925) (lf 118756651433996) (lf 3440925) (lf 3440925))) (node (node (lf 117657878806662) (lf 7084360458003596869660) (lf 117657878806662) (lf 117657878806662)) (node (lf 1581121) (lf 9298023803242437673012) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 738675560972320788) (lf 16040943787) (lf 16040943787)) (node (lf 3424597) (lf 140747555078166) (lf 3424597) (lf 3424597))) (node (node (lf 100617059377319) (lf 810743601713020974) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906480269) (lf 1080980471015964726) (lf 15906480269) (lf 15906480269)) (node (lf 16577880275) (lf 1130512369261789222) (lf 16577880275) (lf 16577880275)) (node (lf 783715955829489692) (lf 140751985492038) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 2617434119) (lf 1008905279020490804) (lf 2617434119) (lf 2617434119)) (node (lf 167130062790702) (lf 9371756731943835041836) (lf 167130062790702) (lf 167130062790702)) (node (lf 1558312547588390986) (lf 131955623100494) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 141304358953199) (lf 140753327317100) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11745222791) (lf 131955757965398) (lf 11745222791) (lf 11745222791)) (node (lf 1564843) (lf 864786791201767470) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 1130484879725854732) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 972867688995258382) (lf 3211559) (lf 3211559))) (node (node (lf 156132597465100) (lf 9371765730346996776988) (lf 156132597465100) (lf 156132597465100)) (node (lf 116561924391044) (lf 1008905279020580916) (lf 116561924391044) (lf 116561924391044)) (node (lf 139104396091621) (lf 1130538756333289492) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440993) (lf 140748494602276) (lf 3440993) (lf 3440993))) (node (node (lf 11342758052) (lf 131953476304948) (lf 11342758052) (lf 11342758052)) (node (lf 53331750395977) (lf 8265042170506912530496) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549813) (lf 138001997414448) (lf 16980549813) (lf 16980549813)) (node (lf 954848888547205148) (lf 1108015258624950376) (lf 954848888547205148) (lf 954848888547205148)))) (node (node (node (lf 4899020805) (lf 1135007169977434147) (lf 4899020805) (lf 4899020805)) (node (lf 64324987297813) (lf 9371810775139363586092) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305045) (lf 1135039061720793172) (lf 15101305045) (lf 15101305045)) (node (lf 17249050849) (lf 7305586267904576503816) (lf 17249050849) (lf 17249050849))) (node (node (lf 1220629) (lf 92369446354972) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 9298077843139431333934) (lf 4094074909) (lf 4094074909)) (node (lf 2007269) (lf 1062934733606715404) (lf 2007269) (lf 2007269)) (node (lf 3277107) (lf 9076861011850404134926) (lf 3277107) (lf 3277107))) (node (node (lf 15033958556) (lf 7896125283639350624284) (lf 15033958556) (lf 15033958556)) (node (lf 126457260597382) (lf 1144046258828066868) (lf 126457260597382) (lf 126457260597382)) (node (lf 1957999) (lf 137998776467478) (lf 1957999) (lf 1957999)) (node (lf 3244399) (lf 1062968270321975332) (lf 3244399) (lf 3244399))) (node (node (lf 59926672416811) (lf 131954281611328) (lf 59926672416811) (lf 59926672416811)) (node (lf 186924762046546) (lf 1144019866924728384) (lf 186924762046546) (lf 186924762046546)) (node (lf 16577880279) (lf 138003206422598) (lf 16577880279) (lf 16577880279)) (lf 105564391104576)))) (node (node (node (node (lf 1335435) (lf 131952939393068) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 131955623788628) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 131954817744968) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140753999134936) (lf 138004682096720) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 42334217805837) (lf 1135012667535679552) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258007) (lf 9298122878036193493036) (lf 65424633258007) (lf 65424633258007)) (node (lf 1040479) (lf 1130485978969063432) (lf 1040479) (lf 1040479)) (node (lf 3178761) (lf 140746616012808) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957683957892) (lf 6715398554930970476572) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309039) (lf 819754093462863924) (lf 4228309039) (lf 4228309039)) (node (lf 1108016365720617126) (lf 118756786266126) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391821) (lf 140751985082388) (lf 3391821) (lf 3391821))) (node (node (lf 125906229502117) (lf 1135039057962696732) (lf 125906229502117) (lf 125906229502117)) (node (lf 128656552321162) (lf 7896125297933001785398) (lf 128656552321162) (lf 128656552321162)) (node (lf 141303419363565) (lf 137999715991588) (lf 141303419363565) (lf 141303419363565)) (node (lf 3441021) (lf 129756868476976) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1155205) (lf 1144009971319988270) (lf 1155205) (lf 1155205)) (node (lf 131403384971431) (lf 7895990184446622285868) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709622509781) (lf 1135019264605536332) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304224719085) (lf 130852286480488) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13758734477) (lf 16106766403) (lf 13758734477) (lf 13758734477)) (node (lf 532535) (lf 9371756733043346669614) (lf 532535) (lf 532535)) (node (lf 876645) (lf 1130533257969762312) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 1062926485121794060) (lf 3359007) (lf 3359007))) (node (node (lf 963870385950048390) (lf 7896017197248293535772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140750441922748) (lf 8265042163909842763828) (lf 140750441922748) (lf 140750441922748)) (node (lf 68726792478765) (lf 85222083657748) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424599) (lf 140751985098774) (lf 3424599) (lf 3424599))) (node (node (lf 127005875314855) (lf 95668786544686) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523106831) (lf 9298122883533751631926) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329415253) (lf 138003206160422) (lf 68727329415253) (lf 68727329415253)) (node (lf 819744752848519196) (lf 129756868477008) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 10134560903) (lf 1135006073083625524) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 7896026213243641315372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2056413) (lf 131955757334606) (lf 2056413) (lf 2056413)) (node (lf 9445881521099197104318) (lf 1130538762775740532) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1171593) (lf 131956428505155) (lf 1171593) (lf 1171593)) (node (lf 1466523) (lf 1080969475362652206) (lf 1466523) (lf 1466523)) (node (lf 1990819) (lf 747682759690207244) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 9076536752677232869390) (lf 3326247) (lf 3326247))) (node (node (lf 12684861581) (lf 7896071240443822080028) (lf 12684861581) (lf 12684861581)) (node (lf 1630279) (lf 7896161325630509187124) (lf 1630279) (lf 1630279)) (node (lf 139104396091565) (lf 747682760361295894) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162467) (lf 8707755005684329529380) (lf 3162467) (lf 3162467))) (node (node (lf 11342741640) (lf 900819992307105846) (lf 11342741640) (lf 11342741640)) (node (lf 1513262256791060552) (lf 918839882334961728) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104664461525) (lf 16846094384) (lf 139104664461525) (lf 139104664461525)) (lf 1008892084880957468))) (node (node (node (lf 11342520453) (lf 900825483422752832) (lf 11342520453) (lf 11342520453)) (node (lf 134702859460773) (lf 1080973873275011116) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804045) (lf 9298167937122211463254) (lf 14832804045) (lf 14832804045)) (node (lf 141304224555201) (lf 8707538817509052563464) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 3557007381) (lf 131952670900252) (lf 3557007381) (lf 3557007381)) (node (lf 8389107741) (lf 131953072914478) (lf 8389107741) (lf 8389107741)) (node (lf 7449944167) (lf 1130537656284774412) (lf 7449944167) (lf 7449944167)) (node (lf 3506491) (lf 675621313334919188) (lf 3506491) (lf 3506491))) (node (node (lf 417827) (lf 954848888547295260) (lf 417827) (lf 417827)) (node (lf 57729796874311) (lf 864791189248278582) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438291503) (lf 1130537656955863062) (lf 69826438291503) (lf 69826438291503)) (node (lf 3482023) (lf 9076861023945032040484) (lf 3482023) (lf 3482023))) (node (node (lf 59926672416805) (lf 954873083440300104) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443416787) (lf 9298113881832055013440) (lf 16443416787) (lf 16443416787)) (node (lf 17114783927) (lf 1130533262130511942) (lf 17114783927) (lf 17114783927)) (lf 117659019796566))))) (node (node (node (node (node (lf 286725) (lf 138549740724348) (lf 286725) (lf 286725)) (node (lf 90673421238059478307651596) (lf 1144024267790205000) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704738771093) (lf 9371909865326282195008) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805995245751) (lf 1130538759688732742) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5033271307) (lf 105558351306816) (lf 5033271307) (lf 5033271307)) (node (lf 1098977826827436180) (lf 9298077842039919706156) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353181) (lf 1135039062526099552) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 118756382998536) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626131) (lf 7084324429206577840156) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685058221) (lf 9298122879135705120814) (lf 12685058221) (lf 12685058221)) (node (lf 7449927751) (lf 738675560569667598) (lf 7449927751) (lf 7449927751)) (node (lf 3473729) (lf 738671708118220820) (lf 3473729) (lf 3473729))) (node (node (lf 1351717) (lf 1144000075715428380) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 9298023804341949300790) (lf 14564270279) (lf 14564270279)) (node (lf 140203907735783) (lf 747687708499165220) (lf 140203907735783) (lf 140203907735783)) (node (lf 3162487) (lf 118758396723238) (lf 3162487) (lf 3162487)))) (node (node (node (lf 1409359877) (lf 819750800632234030) (lf 1409359877) (lf 1409359877)) (node (lf 26941189316623) (lf 131956429095008) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804116164807) (lf 9298113886230101524552) (lf 135804116164807) (lf 135804116164807)) (node (lf 1024123) (lf 16846094440) (lf 1024123) (lf 1024123))) (node (node (lf 10537246859) (lf 963880277192015907) (lf 10537246859) (lf 10537246859)) (node (lf 105015642742935) (lf 1135039059036438572) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 85221278351368) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 7305649320498383061004) (lf 3195149) (lf 3195149))) (node (node (lf 450583) (lf 7822203199355556839452) (lf 450583) (lf 450583)) (node (lf 1040447) (lf 9371765743541136310324) (lf 1040447) (lf 1040447)) (node (lf 197919140249672) (lf 1130534357884059662) (lf 197919140249672) (lf 197919140249672)) (node (lf 3178833) (lf 738672805482364950) (lf 3178833) (lf 3178833))) (node (node (lf 8412526040113556504708) (lf 819749701456150572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495239061920104460) (lf 954863182198456374) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 17181843694) (lf 1098968479434702884) (lf 17181843694) (lf 17181843694)) (node (lf 3383707) (lf 140753998102576) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 918833290969448500) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260774) (lf 7084360466799689891884) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564384969) (lf 9298122895628379537484) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513899808129212) (lf 138005219033192) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1171471) (lf 1008922875703066708) (lf 1171471) (lf 1171471)) (node (lf 11585104751533025017898) (lf 7822239238048180518958) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 942147) (lf 1107970729612066824) (lf 942147) (lf 942147)) (node (lf 3522847) (lf 666610815545278478) (lf 3522847) (lf 3522847))) (node (node (lf 153933104447496) (lf 7379517370382741323804) (lf 153933104447496) (lf 153933104447496)) (node (lf 15369609417) (lf 7822338320538517733428) (lf 15369609417) (lf 15369609417)) (node (lf 13429720636300764741676) (lf 118757658886164) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3440987) (lf 747687705076613156) (lf 3440987) (lf 3440987))) (node (node (lf 127005875298439) (lf 1144009974139043886) (lf 127005875298439) (lf 127005875298439)) (node (lf 100949364644900102929465414) (lf 1135039059707527222) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980549875) (lf 1071947981182058534) (lf 16980549875) (lf 16980549875)) (node (lf 900809546141335580) (lf 130849266532432) (lf 900809546141335580) (lf 900809546141335580)))) (node (node (node (lf 13355835527) (lf 864791188510081078) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 7527136367765052981292) (lf 16308953267) (lf 16308953267)) (node (lf 1826971) (lf 1144037459110920270) (lf 1826971) (lf 1826971)) (node (lf 141304359002305) (lf 972854494452875272) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 3422740499) (lf 139654084190334) (lf 3422740499) (lf 3422740499)) (node (lf 9224227824150015983770) (lf 8265042160611307880494) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 1130512367516958732) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 891790796914212878) (lf 3457327) (lf 3457327))) (node (node (lf 157236471513110) (lf 900805692616146972) (lf 157236471513110) (lf 157236471513110)) (node (lf 98531217785703672605851654) (lf 1080981570393391156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127393965) (lf 1130512368188047382) (lf 139104127393965) (lf 139104127393965)) (node (lf 3211625) (lf 90166933454884) (lf 3211625) (lf 3211625))) (node (node (lf 11611234443) (lf 131953610522678) (lf 11611234443) (lf 11611234443)) (node (lf 14430150867) (lf 9298077853035035983936) (lf 14430150867) (lf 14430150867)) (node (lf 69826975260759) (lf 138004682096688) (lf 69826975260759) (lf 69826975260759)) (lf 1144003926019784732)))) (node (node (node (node (lf 1138821) (lf 864785690951942188) (lf 1138821) (lf 1138821)) (node (lf 130304812884133) (lf 1144026466813460556) (lf 130304812884133) (lf 130304812884133)) (node (lf 9003002018649834406036) (lf 1135039060378615872) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372058511608756486326) (lf 14496784464) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13624254603) (lf 1008911880586788928) (lf 13624254603) (lf 13624254603)) (node (lf 7986405427) (lf 131952938696748) (lf 7986405427) (lf 7986405427)) (node (lf 8523620447) (lf 10402881584) (lf 8523620447) (lf 8523620447)) (node (lf 3293443) (lf 118756383260680) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670533) (lf 7822194192156302082076) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091053) (lf 9371954891426951331886) (lf 16980091053) (lf 16980091053)) (node (lf 6912794663) (lf 85221681004558) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 891794095449096212) (lf 3162439) (lf 3162439))) (node (node (lf 10773348927598900822020) (lf 8265105201110486532124) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118760746303624) (lf 7896107283534492270646) (lf 118760746303624) (lf 118760746303624)) (node (lf 140203773452463) (lf 891802896575283236) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342711) (lf 108857020432432) (lf 3342711) (lf 3342711)))) (node (node (node (lf 2483200005) (lf 95668451000366) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 139654084231294) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116066455) (lf 9298167929425630068808) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 138004682965102) (lf 2056435) (lf 2056435))) (node (node (lf 112710479093899) (lf 963882476215304259) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107989974220161190) (lf 7527082325669036064814) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 193520556818512) (lf 85221278613512) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424537) (lf 1153011673955860492) (lf 3424537) (lf 3424537))) (node (node (lf 118209782145171) (lf 9297942725255005323292) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 7896071253637961613364) (lf 12819292335) (lf 12819292335)) (node (lf 15906726091) (lf 140754333843470) (lf 15906726091) (lf 15906726091)) (node (lf 3342675) (lf 738672809240461334) (lf 3342675) (lf 3342675))) (node (node (lf 10847144912193109418018) (lf 1008900885806055468) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130305886871693) (lf 1135007169977630774) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986896947) (lf 91269867372582) (lf 7986896947) (lf 7986896947)) (node (lf 3539327) (lf 140750776565830) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1543626759) (lf 963869287243235380) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 8264952087519248678956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101272265) (lf 1135039061183922252) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902398014) (lf 1130537662727225452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5301985295) (lf 1135023662652096579) (lf 5301985295) (lf 5301985295)) (node (lf 1548443) (lf 9297978763947629002798) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 698136016963354636) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 6125057700878335901710) (lf 3260709) (lf 3260709))) (node (node (lf 1286173) (lf 8264961085922410414108) (lf 1286173) (lf 1286173)) (node (lf 15369674957) (lf 9371864822732938641460) (lf 15369674957) (lf 15369674957)) (node (lf 139104127639757) (lf 1062934734143586324) (lf 139104127639757) (lf 139104127639757)) (node (lf 3318163) (lf 90165322580004) (lf 3318163) (lf 3318163))) (node (node (lf 8486322024707295297670) (lf 954862088324022324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523156041) (lf 900825483825446976) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664576181) (lf 1130538757541249062) (lf 139104664576181) (lf 139104664576181)) (node (lf 89620667285532) (lf 130856380121192) (lf 89620667285532) (lf 89620667285532)))) (node (node (node (lf 7305658333200028598407) (lf 963870381587324982) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3557072917) (lf 8265006130714777223212) (lf 3557072917) (lf 3557072917)) (node (lf 2056395) (lf 1080987070099095636) (lf 2056395) (lf 2056395)) (node (lf 141304358904033) (lf 972858892499451912) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12013723795) (lf 810740302372831260) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 7896125293534955274286) (lf 4362575901) (lf 4362575901)) (node (lf 16443613413) (lf 138003205947404) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 118756786110478) (lf 3244337) (lf 3244337))) (node (node (lf 1843357) (lf 9298059818845317169180) (lf 1843357) (lf 1843357)) (node (lf 118210990497927) (lf 9298167918430513791028) (lf 118210990497927) (lf 118210990497927)) (node (lf 9298240007368015970476) (lf 118757323137046) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3195245) (lf 1107975676206120996) (lf 3195245) (lf 3195245))) (node (node (lf 15771984011) (lf 918839888374759488) (lf 15771984011) (lf 15771984011)) (node (lf 14430134419) (lf 1008911876090347584) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086116386390070) (lf 108862053679174) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 98967322124340)))) (node (node (node (node (lf 1204359) (lf 963864884029186092) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 138549740404814) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65427317907527) (lf 9371864833728054919240) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248985305) (lf 129752774836304) (lf 17248985305) (lf 17248985305))) (node (node (lf 1155085) (lf 131954280783936) (lf 1155085) (lf 1155085)) (node (lf 7986405399) (lf 1080980470344876076) (lf 7986405399) (lf 7986405399)) (node (lf 778327) (lf 1130481580922486792) (lf 778327) (lf 778327)) (node (lf 3482023) (lf 1062968268442927112) (lf 3482023) (lf 3482023))) (node (node (lf 954848892909928580) (lf 9297933718055750565916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592303) (lf 7084369478396991160372) (lf 4362592303) (lf 4362592303)) (node (lf 16577781959) (lf 85221681266702) (lf 16577781959) (lf 16577781959)) (node (lf 3375433) (lf 140747421122580) (lf 3375433) (lf 3375433))) (node (node (lf 125906229469349) (lf 1080987066340999196) (lf 125906229469349) (lf 125906229469349)) (node (lf 15772262603) (lf 9371846809433940754486) (lf 15772262603) (lf 15772262603)) (node (lf 1144046262788374702) (lf 138003206144036) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3375485) (lf 129749620490288) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122437) (lf 1135002771930857507) (lf 1122437) (lf 1122437)) (node (lf 91277957943850287122169870) (lf 7084333445201925619756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076770979996205891734) (lf 9372081006510169096264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347516) (lf 17181925592) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 13758472325) (lf 1144026463994478659) (lf 13758472325) (lf 13758472325)) (node (lf 9076653868811560468630) (lf 8264952088618760306734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821465) (lf 85221278810120) (lf 17248821465) (lf 17248821465)) (node (lf 3473693) (lf 140746883989516) (lf 3473693) (lf 3473693))) (node (node (lf 117659959222418) (lf 7379508363183486566428) (lf 117659959222418) (lf 117659959222418)) (node (lf 1441187619047702576) (lf 9371810779537410097204) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9224444023324234301610) (lf 1130493676355878932) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539285) (lf 118757322784790) (lf 3539285) (lf 3539285))) (node (node (lf 96218610196615) (lf 819750800967778350) (lf 96218610196615) (lf 96218610196615)) (node (lf 1062970472097464460) (lf 9298113876334496874550) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880243) (lf 91269867634726) (lf 16577880243) (lf 16577880243)) (node (lf 783712101566103580) (lf 140750776762438) (lf 783712101566103580) (lf 783712101566103580)))) (node (node (node (lf 4764917767) (lf 131953475354659) (lf 4764917767) (lf 4764917767)) (node (lf 167130062790700) (lf 7084369473998944649260) (lf 167130062790700) (lf 167130062790700)) (node (lf 1827037) (lf 1135023662652096590) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106334) (lf 1108016360619688046) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 95667109314694) (lf 131955757334595) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564827) (lf 7822284274044454305838) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 698140415009931276) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 738668411193950222) (lf 3227943) (lf 3227943))) (node (node (lf 156134677913620) (lf 7379562406379015110684) (lf 156134677913620) (lf 156134677913620)) (node (lf 125358017413252) (lf 131953475567668) (lf 125358017413252) (lf 125358017413252)) (node (lf 132507057823949) (lf 140754333892628) (lf 132507057823949) (lf 132507057823949)) (node (lf 3490145) (lf 891802891542118436) (lf 3490145) (lf 3490145))) (node (node (lf 92919873962120) (lf 1135006073419169844) (lf 92919873962120) (lf 92919873962120)) (node (lf 12396644407632502292552) (lf 1080973874617188416) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16443547861) (lf 10402529328) (lf 16443547861) (lf 16443547861)) (node (lf 963859940924637212) (lf 140753461166184) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 1188989884648439812) (lf 1135007169977540662) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 99517816152213) (lf 7527172396562072010796) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 1144046260975550548) (lf 15101305037) (lf 15101305037)) (node (lf 17249050817) (lf 675614716265152520) (lf 17249050817) (lf 17249050817))) (node (node (lf 1946329107) (lf 954855490448949276) (lf 1946329107) (lf 1946329107)) (node (lf 8389107765) (lf 9371864819434403758126) (lf 8389107765) (lf 8389107765)) (node (lf 16443547813) (lf 1130533258238197772) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 1153052356020912142) (lf 3359035) (lf 3359035))) (node (node (lf 303139) (lf 8265060165114212745244) (lf 303139) (lf 303139)) (node (lf 1035945575462789254) (lf 9372080995515052818484) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 69826438324303) (lf 1062934734277804054) (lf 69826438324303) (lf 69826438324303)) (node (lf 3260783) (lf 1098968476817358884) (lf 3260783) (lf 3260783))) (node (node (lf 24741897609229) (lf 1135012670488936512) (lf 24741897609229) (lf 24741897609229)) (node (lf 186922681647124) (lf 7896161332227578953792) (lf 186922681647124) (lf 186922681647124)) (node (lf 16577880247) (lf 108862053875782) (lf 16577880247) (lf 16577880247)) (lf 109962438402120)))) (node (node (node (node (lf 1335443) (lf 1144008871808360492) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 1008923975550238806) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248573974) (lf 1135017065582280776) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16510779608) (lf 138005084799056) (lf 16510779608) (lf 16510779608))) (node (node (lf 9887652997285959254020) (lf 1144019869408149568) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 65424633159703) (lf 9371909854331165917228) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321431) (lf 738675560167014408) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 9076861008551869251592) (lf 3211529) (lf 3211529))) (node (node (lf 954862087519248516) (lf 7084333436405832597532) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516151) (lf 7896026217641687826484) (lf 516151) (lf 516151)) (node (lf 197919140266084) (lf 85221681463310) (lf 197919140266084) (lf 197919140266084)) (node (lf 3457357) (lf 9076861015148939018260) (lf 3457357) (lf 3457357))) (node (node (lf 125906229436549) (lf 1144046257217454108) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 140753663541484) (lf 1062939682415673380) (lf 140753663541484) (lf 140753663541484)) (node (lf 3473789) (lf 130856380121136) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074183301) (lf 819754099167117364) (lf 11074183301) (lf 11074183301)) (node (lf 105015105872015) (lf 1080959579623637036) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441764553) (lf 1144026463994495052) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664527037) (lf 138004682096744) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 95118293049477) (lf 138549404860494) (lf 95118293049477) (lf 95118293049477)) (node (lf 532533) (lf 7084369475098456277038) (lf 532533) (lf 532533)) (node (lf 942181) (lf 1071941932593037320) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 118756651892748) (lf 3408159) (lf 3408159))) (node (node (lf 1543675913) (lf 8264952078723155656732) (lf 1543675913) (lf 1543675913)) (node (lf 581699) (lf 1080973873811882036) (lf 581699) (lf 581699)) (node (lf 68726792429645) (lf 891797948303196180) (lf 68726792429645) (lf 68726792429645)) (node (lf 3490135) (lf 9076861016248450646038) (lf 3490135) (lf 3490135))) (node (node (lf 127004935774343) (lf 963865989043896366) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028331806735) (lf 9371909859828724056118) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727329415221) (lf 91269867831334) (lf 68727329415221) (lf 68727329415221)) (node (lf 819740898585133084) (lf 130856380121168) (lf 819740898585133084) (lf 819740898585133084)))) (node (node (node (lf 11208302727) (lf 1144013272338382900) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 1810587) (lf 1135024762163740750) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 140753864188020) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1155209) (lf 1135030262339436640) (lf 1155209) (lf 1155209)) (node (lf 2056371) (lf 9298023799943902789678) (lf 2056371) (lf 2056371)) (node (lf 1089999768121016482) (lf 1130494775330652172) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3326251) (lf 972868788506902542) (lf 3326251) (lf 3326251))) (node (node (lf 14832345229) (lf 8265006121918684200988) (lf 14832345229) (lf 14832345229)) (node (lf 47834058006599) (lf 8265096207105371308084) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507057627309) (lf 1130494776001740822) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195235) (lf 9002902910864219226148) (lf 3195235) (lf 3195235))) (node (node (lf 1400875) (lf 918834390816620598) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 7822338327135587500096) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 10402725936) (lf 139104664461493) (lf 139104664461493)) (lf 131952335355932))) (node (node (node (lf 13490004101) (lf 918839888039215168) (lf 13490004101) (lf 13490004101)) (node (lf 134702322458773) (lf 918828887218683948) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353237) (lf 9371954913417183887446) (lf 16980353237) (lf 16980353237)) (node (lf 17248952545) (lf 738665111048454152) (lf 17248952545) (lf 17248952545))) (node (node (lf 5704491029) (lf 1144006674798854172) (lf 5704491029) (lf 5704491029)) (node (lf 12953559221) (lf 1135002771931119662) (lf 12953559221) (lf 12953559221)) (node (lf 7986815079) (lf 1107970729880502284) (lf 7986815079) (lf 7986815079)) (node (lf 3522875) (lf 972859992816402452) (lf 3522875) (lf 3522875))) (node (node (lf 1351843) (lf 963856087936253980) (lf 1351843) (lf 1351843)) (node (lf 44535120453641) (lf 7822284278442500816950) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438094895) (lf 1107970730551590934) (lf 69826438094895) (lf 69826438094895)) (node (lf 3178869) (lf 1153056755543883812) (lf 3178869) (lf 3178869))) (node (node (lf 59926672416781) (lf 963880282695057480) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916693) (lf 9371900858127027437632) (lf 14295916693) (lf 14295916693)) (node (lf 16577781975) (lf 1071965573368102982) (lf 16577781975) (lf 16577781975)) (lf 123156577935456))))) (node (node (node (node (node (lf 90119) (lf 139649252352126) (lf 90119) (lf 90119)) (node (lf 95119232770189) (lf 963882481718313036) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443482325) (lf 1080987068756918336) (lf 16443482325) (lf 16443482325)) (node (lf 140204310323383) (lf 140750777180230) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5033287691) (lf 954868685058244672) (lf 5033287691) (lf 5033287691)) (node (lf 9002857884217955877012) (lf 9371864818334892130348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 1144046261780856928) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 891787498379329544) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 7379472334386467536924) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685058205) (lf 9371909855430677545006) (lf 12685058205) (lf 12685058205)) (node (lf 7449927719) (lf 1130493675953225742) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 972867689397911572) (lf 3506497) (lf 3506497))) (node (node (lf 10773132750418740527108) (lf 8265096193911231774748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512009) (lf 9371810780636921724982) (lf 13490512009) (lf 13490512009)) (node (lf 132507192058031) (lf 1130494776941264932) (lf 132507192058031) (lf 132507192058031)) (node (lf 3211639) (lf 1071975469710950438) (lf 3211639) (lf 3211639)))) (node (node (node (lf 2483101701) (lf 864786790262095907) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060967) (lf 1135030262674980960) (lf 61026184060967) (lf 61026184060967)) (node (lf 118211661586583) (lf 9371900862525073948744) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 138004548747372) (lf 1040507) (lf 1040507))) (node (node (lf 11610988683) (lf 131954817695811) (lf 11610988683) (lf 11610988683)) (node (lf 135802505322663) (lf 1144046258291195948) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556818512) (lf 137997836484616) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244301) (lf 738667310071709708) (lf 3244301) (lf 3244301))) (node (node (lf 712727) (lf 7895990175650529263644) (lf 712727) (lf 712727)) (node (lf 12953575607) (lf 7379562419573154644020) (lf 12953575607) (lf 12953575607)) (node (lf 7449976939) (lf 1107970730014720014) (lf 7449976939) (lf 7449976939)) (node (lf 3244369) (lf 7305649325995941199894) (lf 3244369) (lf 3244369))) (node (node (lf 1368103) (lf 900814494748966956) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386380) (lf 963870381587415094) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17181843692) (lf 1130537657895387172) (lf 17181843692) (lf 17181843692)) (node (lf 3408255) (lf 118760544010310) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1543577607) (lf 98966985883700) (lf 1543577607) (lf 1543577607)) (node (lf 1071952929991475342) (lf 7379508371979579588652) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709622493385) (lf 9371909871923351961676) (lf 123709622493385) (lf 123709622493385)) (node (lf 9335178535360133824700) (lf 17181925480) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3154239499) (lf 1008922871206674499) (lf 3154239499) (lf 3154239499)) (node (lf 1564861) (lf 7896026214343152943150) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 1130538755527983112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 6051207674188580175886) (lf 3178789) (lf 3178789))) (node (node (lf 1286299) (lf 7527091322972686172188) (lf 1286299) (lf 1286299)) (node (lf 13758963845) (lf 7896125296833490157620) (lf 13758963845) (lf 13758963845)) (node (lf 139104396091627) (lf 138003206012948) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473755) (lf 8781397866791225835556) (lf 3473755) (lf 3473755))) (node (node (lf 6715398561535624495238) (lf 819754099502661684) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100948774286038799349235726) (lf 1144046258962284598) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662549) (lf 1130534359494672422) (lf 16443662549) (lf 16443662549)) (node (lf 900805692213452828) (lf 17180721232) (lf 900805692213452828) (lf 900805692213452828)))) (node (node (node (lf 11208417415) (lf 918834384642424867) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 864785691690139692) (lf 16308920467) (lf 16308920467)) (node (lf 1728715) (lf 138554572243022) (lf 1728715) (lf 1728715)) (node (lf 17249067249) (lf 630578721601978376) (lf 17249067249) (lf 17249067249))) (node (node (lf 10134659219) (lf 139654083887171) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 1080973873409228846) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 85221547048972) (lf 7852630117) (lf 7852630117)) (node (lf 3506479) (lf 972886380693209102) (lf 3506479) (lf 3506479))) (node (node (lf 157236471513102) (lf 7822320292945868685340) (lf 157236471513102) (lf 157236471513102)) (node (lf 98531217821732469624815622) (lf 9298122882434240004148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9298240007368016167116) (lf 85222218137622) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3228009) (lf 1062939679261327396) (lf 3228009) (lf 3228009))) (node (node (lf 15772000427) (lf 1135007172930797622) (lf 15772000427) (lf 15772000427)) (node (lf 16309199059) (lf 9371864829330008408128) (lf 16309199059) (lf 16309199059)) (node (lf 65428660084791) (lf 134150821412912) (lf 65428660084791) (lf 65428660084791)) (lf 1144000075715338268)))) (node (node (node (node (lf 1204357) (lf 900814494413422636) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 117659019165774) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 1144046259633373248) (lf 1761367) (lf 1761367)) (node (lf 17249001717) (lf 16846094416) (lf 17249001717) (lf 17249001717))) (node (node (lf 11476787339) (lf 1008911876090257472) (lf 11476787339) (lf 11476787339)) (node (lf 4228309031) (lf 1135001672419491884) (lf 4228309031) (lf 4228309031)) (node (lf 794719) (lf 698134917183275016) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 1071931485487497224) (lf 3326211) (lf 3326211))) (node (node (lf 117110136348821) (lf 7895981168451274506268) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091037) (lf 1135039059170656302) (lf 16980091037) (lf 16980091037)) (node (lf 16577847527) (lf 137998239137806) (lf 16577847527) (lf 16577847527)) (node (lf 3227975) (lf 891794097059708948) (lf 3227975) (lf 3227975))) (node (node (lf 99517413531813) (lf 1080981568782778396) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 8265042165009354391606) (lf 1663051) (lf 1663051)) (node (lf 1144046262788374758) (lf 1130512369127571492) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3449251) (lf 1062958370958917680) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 963865983540813870) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810447) (lf 1144052855092527228) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798002144061571270) (lf 9371954905720602493000) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056427) (lf 138005085618292) (lf 2056427) (lf 2056427))) (node (node (lf 112711552835723) (lf 1008918473160097859) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974220161174) (lf 810743595673223214) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 23623114832) (lf 137997836746760) (lf 23623114832) (lf 23623114832)) (node (lf 3375389) (lf 891789696731316236) (lf 3375389) (lf 3375389))) (node (node (lf 118209782145159) (lf 9371729701549977747484) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325175) (lf 8265006135112823734324) (lf 17114325175) (lf 17114325175)) (node (lf 15906726059) (lf 698140415546802196) (lf 15906726059) (lf 15906726059)) (node (lf 3375445) (lf 747680006884605974) (lf 3375445) (lf 3375445))) (node (node (lf 10847144907794593103878) (lf 131952939434028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906611405) (lf 1144014369366589494) (lf 15906611405) (lf 15906611405)) (node (lf 16577896691) (lf 137999849750566) (lf 16577896691) (lf 16577896691)) (node (lf 92369916755996) (lf 118760544206918) (lf 92369916755996) (lf 92369916755996)))) (node (node (node (lf 2617368583) (lf 963869282075697204) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 1080962878158569516) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008925627905638600) (lf 1144046260438679628) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 14093884496544365527102) (lf 1108015261108060268) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9961593105863866925062) (lf 1144030862041055299) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056381) (lf 9371765740242601426990) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 1130481581190922252) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 7305649321597894688782) (lf 3309861) (lf 3309861))) (node (node (lf 33537050976269) (lf 1080963976596471836) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369609349) (lf 954862082686828596) (lf 15369609349) (lf 15369609349)) (node (lf 139104127639725) (lf 1098963531162615828) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375457) (lf 118758262046756) (lf 3375457) (lf 3375457))) (node (node (lf 92919941079177) (lf 963869287578779700) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412365) (lf 7822320312737077985344) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549861) (lf 140754334040102) (lf 16980549861) (lf 16980549861)) (node (lf 85767142006812) (lf 17181638760) (lf 85767142006812) (lf 85767142006812)))) (node (node (node (lf 1122313) (lf 1008906378532118582) (lf 1122313) (lf 1122313)) (node (lf 7852171301) (lf 1080969475228434476) (lf 7852171301) (lf 7852171301)) (node (lf 1663131) (lf 9298167936022699835476) (lf 1663131) (lf 1663131)) (node (lf 141304358904001) (lf 666607518621007880) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 14161207443) (lf 819747501627588636) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 8265060175009817395246) (lf 8389140541) (lf 8389140541)) (node (lf 1941733) (lf 85221547245580) (lf 1941733) (lf 1941733)) (node (lf 3309873) (lf 1071975468100337678) (lf 3309873) (lf 3309873))) (node (node (lf 15101075613) (lf 9371846795140289593372) (lf 15101075613) (lf 15101075613)) (node (lf 126458200129735) (lf 9371954894725486215220) (lf 126458200129735) (lf 126458200129735)) (node (lf 9298226494919463764140) (lf 138003206029334) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3244397) (lf 140748494864420) (lf 3244397) (lf 3244397))) (node (node (lf 8633859947400709554314) (lf 105564391194688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309182611) (lf 131954280874048) (lf 16309182611) (lf 16309182611)) (node (lf 13798700558169410289718) (lf 138001997496390) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 100066833752118)))) (node (node (node (node (lf 1335431) (lf 1008900880973979692) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674252) (lf 139649252048974) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426780905495) (lf 954873077803106376) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134936) (lf 138004547862608) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 42333143932939) (lf 1135012667535654947) (lf 42333143932939) (lf 42333143932939)) (node (lf 30239992635415) (lf 9371900847131911159852) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523604047) (lf 698139315229851656) (lf 8523604047) (lf 8523604047)) (node (lf 3514795) (lf 1071975467697684488) (lf 3514795) (lf 3514795))) (node (node (lf 954862087519248530) (lf 9371720694350722990108) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 532543) (lf 7379517383576880857140) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 137998239399950) (lf 16577781927) (lf 16577781927)) (node (lf 3293515) (lf 118757188763668) (lf 3293515) (lf 3293515))) (node (node (lf 125905424130181) (lf 9298167905236374257692) (lf 125905424130181) (lf 125905424130181)) (node (lf 13758980235) (lf 918834384776822838) (lf 13758980235) (lf 13758980235)) (node (lf 1144046262788341934) (lf 90170356203556) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3391869) (lf 17180524592) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10000375941) (lf 1135002774548742190) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943849737030778894) (lf 7527055302971760164908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061472918) (lf 1008918473160114252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065756220) (lf 129752774836328) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11611119757) (lf 117653516173379) (lf 11611119757) (lf 11611119757)) (node (lf 4362526773) (lf 1080962878292787246) (lf 4362526773) (lf 4362526773)) (node (lf 1153045214564942040) (lf 137997836943368) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490077) (lf 8707754992490189996044) (lf 3490077) (lf 3490077))) (node (node (lf 963870385950048390) (lf 7527082315773431414812) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17248559295) (lf 900818886755680308) (lf 17248559295) (lf 17248559295)) (node (lf 1941613) (lf 747682760227078164) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 82470352060438) (lf 3359063) (lf 3359063))) (node (node (lf 127005338443943) (lf 864786797241565230) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523139655) (lf 8265105215404137693238) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 137999850012710) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 810737553593761820) (lf 9076861042636729712710) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 4765048839) (lf 131953476263988) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 7527091331768779194412) (lf 1466419) (lf 1466419)) (node (lf 1810643) (lf 1144030862041055310) (lf 1810643) (lf 1810643)) (node (lf 9445881521099734106302) (lf 1130538762373087342) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 9597722761) (lf 1135024762163740739) (lf 9597722761) (lf 9597722761)) (node (lf 2056383) (lf 7896071250339426730030) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 738675560435449868) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 8707601871202370748430) (lf 3260711) (lf 3260711))) (node (node (lf 156134677913612) (lf 7527136358968959959068) (lf 156134677913612) (lf 156134677913612)) (node (lf 125358554284164) (lf 1135006070466002996) (lf 125358554284164) (lf 125358554284164)) (node (lf 132507057823917) (lf 738675561106538518) (lf 132507057823917) (lf 132507057823917)) (node (lf 3514795) (lf 972886382169604132) (lf 3514795) (lf 3514795))) (node (node (lf 92919873962120) (lf 1144013272673927220) (lf 92919873962120) (lf 92919873962120)) (node (lf 1513254010252525640) (lf 9298059838636526469184) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16443547829) (lf 16844980272) (lf 16443547829) (lf 16443547829)) (node (lf 963856087936163868) (lf 9076870070726705397868) (lf 963856087936163868) (lf 963856087936163868)))) (node (node (node (lf 11342520455) (lf 1144014371850010678) (lf 11342520455) (lf 11342520455)) (node (lf 134702322573477) (lf 900814488709169196) (lf 134702322573477) (lf 134702322573477)) (node (lf 16980386013) (lf 9372081013107238862932) (lf 16980386013) (lf 16980386013)) (node (lf 141304224686305) (lf 972859992011096072) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 29139004465171) (lf 963862689703706652) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009373) (lf 954858784151945262) (lf 4094009373) (lf 4094009373)) (node (lf 1876133) (lf 1071941932861472780) (lf 1876133) (lf 1876133)) (node (lf 3391803) (lf 6124994653782087483412) (lf 3391803) (lf 3391803))) (node (node (lf 319523) (lf 1080976071224557596) (lf 319523) (lf 319523)) (node (lf 126458200121478) (lf 7379562420672666271798) (lf 126458200121478) (lf 126458200121478)) (node (lf 69826438324271) (lf 1071941933532561430) (lf 69826438324271) (lf 69826438324271)) (node (lf 3285391) (lf 1107975676206317604) (lf 3285391) (lf 3285391))) (node (node (lf 59926403964941) (lf 1144019869743693888) (lf 59926403964941) (lf 59926403964941)) (node (lf 1531287650685304852) (lf 8265096213702441074752) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 17114783975) (lf 138001997692998) (lf 17114783975) (lf 17114783975)) (lf 112161461657676)))) (node (node (node (node (lf 729663413244969092) (lf 810743593928343587) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 26941189349391) (lf 131955758006358) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804250415303) (lf 1144024264971239496) (lf 135804250415303) (lf 135804250415303)) (node (lf 17181884632) (lf 138005219033168) (lf 17181884632) (lf 17181884632))) (node (node (lf 9887797112474035109892) (lf 1144019866924638272) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 100617327796375) (lf 1080987067414741036) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114603743) (lf 1130493675550572552) (lf 17114603743) (lf 17114603743)) (node (lf 3227913) (lf 6051171644292049518604) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 7379481341585722294300) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 8264961099116549947444) (lf 8523341879) (lf 8523341879)) (node (lf 1621353597059760200) (lf 137998239596558) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3359055) (lf 1153055654958497812) (lf 3359055) (lf 3359055))) (node (node (lf 6641602578041397330052) (lf 9372080982320913285148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928551710733) (lf 1080976072969388086) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753663541484) (lf 1130533259848810532) (lf 140753663541484) (lf 140753663541484)) (node (lf 3506557) (lf 17181638704) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1220741) (lf 864790095440904244) (lf 1220741) (lf 1220741)) (node (lf 131404458746023) (lf 9297942734051098345516) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564384981) (lf 8265096220299510841420) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345131228) (lf 134150821412968) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 112710479093893) (lf 138546787237955) (lf 112710479093893) (lf 112710479093893)) (node (lf 516157) (lf 7379517380278345973806) (lf 516157) (lf 516157)) (node (lf 827459) (lf 1130534357481406472) (lf 827459) (lf 827459)) (node (lf 3440927) (lf 1062968268711362572) (lf 3440927) (lf 3440927))) (node (node (lf 188437) (lf 1080962877084827676) (lf 188437) (lf 188437)) (node (lf 614467) (lf 9298059832039456702516) (lf 614467) (lf 614467)) (node (lf 59930162339885) (lf 1130512368053829652) (lf 59930162339885) (lf 59930162339885)) (node (lf 3539287) (lf 7305658340891777351716) (lf 3539287) (lf 3539287))) (node (node (lf 100617059360903) (lf 1008901985317683246) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 1080987068085829686) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329300565) (lf 137999850209318) (lf 68727329300565) (lf 68727329300565)) (node (lf 864780749122306076) (lf 135254426697808) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 13355786375) (lf 1144013269854871604) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 1080963977670213676) (lf 12148170899) (lf 12148170899)) (node (lf 1827027) (lf 1144031961552699470) (lf 1827027) (lf 1827027)) (node (lf 17249067261) (lf 140754334679156) (lf 17249067261) (lf 17249067261))) (node (node (lf 9530605704) (lf 1135030259721961539) (lf 9530605704) (lf 9530605704)) (node (lf 1400987) (lf 9371810776238875213870) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 85221546786828) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 1153012773601722382) (lf 3375405) (lf 3375405))) (node (node (lf 8117414155484147122316) (lf 1080969474154692636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834057990151) (lf 1080980470881746996) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104127590605) (lf 85222217875478) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260771) (lf 9076689887159191650340) (lf 3260771) (lf 3260771))) (node (node (lf 3154485291) (lf 100066833055798) (lf 3154485291) (lf 3154485291)) (node (lf 5839167571) (lf 7896125303430559924288) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 16845176880) (lf 139104664330421) (lf 139104664330421)) (lf 131951864864796))) (node (node (node (lf 13490266249) (lf 918839882200670272) (lf 13490266249) (lf 13490266249)) (node (lf 846776247694688404) (lf 7822338316140471222316) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832803997) (lf 1135039061855010902) (lf 14832803997) (lf 14832803997)) (node (lf 17248952513) (lf 972867688592605192) (lf 17248952513) (lf 17248952513))) (node (node (lf 5704687637) (lf 6420241642551826022428) (lf 5704687637) (lf 5704687637)) (node (lf 12953559213) (lf 1144009971320078382) (lf 12953559213) (lf 12953559213)) (node (lf 7047274567) (lf 1130538755796418572) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 8707538824106122330132) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 1008892084881047580) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 7896071254737473241142) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503516619794991923246) (lf 1130538756467507222) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3195253) (lf 118758396264486) (lf 3195253) (lf 3195253))) (node (node (lf 33538124849165) (lf 1008916278968844360) (lf 33538124849165) (lf 33538124849165)) (node (lf 134705007239381) (lf 8265105220901695832128) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577781943) (lf 1130534361642156102) (lf 16577781943) (lf 16577781943)) (lf 123156577386563))))))
set_option maxRecDepth 524288 in
private def p31377 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5040a18f291e0a01a4863515f8a02442a881c421220543ae03283768ed739f40a18f631cfa3d540a08f2900963d941bf8f050806442487580750d461bfc3b5915b1ed618547b7515d8c263dba8adc4e3219d456629586530b1d455e2968470a2ab1da4350c74d0d4201d2812c06b2049431635190c50a3d10a686286a2884b10a4212515380d210b41ba515188f610328a7c37906e51dd63c587770ee941962469064a29b1e4c3b647738f121dca8a5c39d013d45263748250a28f035410d8250a28b006406a5143806202023c1c6db0b861bfc3c1514183fa450237ac7a50dea0b128a0c0dd1d4d44fe2019090a21705dc885513d80ea143419e86a30d421bfc3a687130db20d9c094910ea27714141e190aea2730a4488751378c020ac289ac2ff042144ce3008434a263119c230842ea25f0b6412146e98dd21b42896c2cb048544ae14a85eea2530a440d8512180764482285c1770a15449e2938544a24b135400f5123867a0a74874910f22034404388512187660d5288fc3b1075611c2212c42508e144762f884dc85430a8415382e48ebb1e4c3ae84c6839705fc0e5477d8efa446e3c88784a2331c442bf874d0ef142ce0bb80490a17142c8595117885611c288ac6530b29444e35886bca22307ac172510f82ee14340d8510d8ea212a2885c225035d44260ac803720f943b687686daa20f002c279840106ad44162018114a207050479451018e9a1b6287fc50f0c1a43f626b8598a1f7148485790f9a10e1d8a847c227035d10de1c3908e886b10d422f8436a1ef01ac81a50f587ca10ca879c5af09e61372878c4f308024242877c29d21b543b637f876b0a3943ae01380231d4d43a6284841706cd439e3a686a0a1cb016c04042b38a2a017c1ba42b185620b44159508182ea420286dc17721b5438e0bb82930362427429150e18b2616643338658a1bf1b54354c7890d5143760058132a1b7140402981b0851301941b9411183260444142c28905920a1286cc627091a0c9432690d79fd2059286ad0d516660be452250d585de0ba41758a508273116c22a832f0cb104d609c80150269434e2fd9058a1a30c5c247906e8ae3039c089456d8ae2132c2b646e38ef61b8a867c4ff0a41433627b81a4a1970aa40e943fd87fa11c2864c32d0555431e0738132a18b1bfc3b5501d89de40720c5c175005608040c550c3821e0a0a860c17f039b145c0e650bf8652409a85ec47308ea0d6237ec2c50e161bf285dc3e70b6d42e63b290b78f261dfa85ac18103ca007a84dc04b213542ce14981b0a1631434857c33d06c942b619e805706cd1e063bb8780a157097417250a9807e0452853c17f0a261372852c5970d351b2603a86c90f261a72851c76721431e24376509f8a3e06bc84ec5970ec51ca63a687288dd31e443744725a10e1c9284dc33d06ca01d438687910d3542661c0837b1955425e0f18242a12b09b46a850938f361cce3c78732a1230e2c847c03506ad1e5e26e862d0b6611c2348c7970d2242363a884aaa1170bbc31a4361867a0d82844c6c7210f1e44386508582ea062a31ac6250c69420e35386caa10309b4272802d031941fe2ef8642a0fb039c08a507b87220e92837d06f095541e631584a10c12196283bc31d024a059283ac321019a059a826c315209941ce17c85410c7141c6256906f866a1d543ab8706a0db18a423e85d10c8d41ae195865a8837106c834c6930d7d19162408644823b18a432186450b5e13b426e4117822e003c08e4689807e0d4a343c0090d121a1a833c62b0be2196422f85b6a0cb12b432790639fce1d3a830c78f0d59417e198865ca0bb13ec291505b89ca062a82cc32f0cad0fee1fd840708e1415e13282e4a0ab11ec1da50538bb21872828c25d0559413e01f8118a09b0bbc19a504b803204ca35dc1470d75412607381368cbb18ac32e504782fa010400f504587ca11c23b8c7910ee1348e6928d2308e1410e81f8764a08313dc0208354a07f1e4c364473d81d20b92049c14b01251aee23882cf02bd16c639e86ba84ef09dc27a85b10bc140f62478499151540ee00c813aa05740ac35d50398ae609221e3c3c7206f1a5436046338c4a18ca81ac51906e540ce28b81caa06305fc0e6502f81da04c2816c0e7026140ae3d2874ea0530434083801ea04f078c12450258a320dda811c17f0a320732353c7890d4d1c7e3d2871e8edf1e243b750218c52191239bc7a50e6d1c8e35887508d2b1a5439146e18f321b8239ec7a50f291cee3ab873c8d271a4c39d501f85fe402232bc62b0cad40762958568a037143c2c7501983c6091280bc4d309ae163a80ac4c90996163a809c6970f3d404604a85372011403e7f38794a01b0ad416c824ca01706040c182e4a013078c10b5007872e11c2802c629061a159432346378c4a18da801c7030d631e643585001831e0c141084fff87be106a7fec0f30b7210327fdc5111ff301a41b94ff784ba3fd24b6c2ef05da25b27fac1e3060a0b923adcfef0e051c2627983568b2f1e4436845958b2a13442cb46998d321c22342c6850eb6131a372c77b0dc93fce073801e9fe30f942064fef8f321e5a7f6c7011fd71e9435d4fe98f561b0e3ab86c29fcf1e943d14fe5812a085a7f1c2c905593f8618382809fbf0c1410946978d2e1ada7eec2ed02a93f6e247831702c9) (ReplayFast.packedGroup 6 0x4ca7a8c04f22bd3b5e28081ae9d9f3b541bd8ece955f3d2c1bd8f50896713fc857872507b1053e0a78002882b440479443ff9fc60cea0a7c05b0102016c863814f219604d20a7c05b06e210545578ed701ba053c1dd8ed51d863b6c27f85230eca42dc8788ed909c609c42d485c307e2113c25a8618829f053c259844f08fe0ffc4b282851d3e2cdc07d8f089daf3c0c76b86131ec13b5e8788f5d04e21f0a557c41500b60dc45578f5707763b4a6ccc6210b5e187a557c3711ece3d5a20ac05b06e2074c86384151b320dec1dd8ed4914b2cbc15d8b1e882b016c1b881d30f163b5c1bd8f511daa3c2487882851eea09c45a888a506f63ddc20a8619096a2d4c5aa86670cfe2d6459585eb06322c6c25581b30e9e2abc7f3822b0c9d3b5e02d83711b331e2c78190f11eba09c43e188a5855204d23e1cf591eba138c30c8f5f096a13f42d4844f0a3a0fc47b247898a1a0894114c7891d4d053e74f833d023e3d4476a8d991eee3aac78480510a12020c01490af0e1e1c4c35480cf043e08a409980e10d1e05ec452841502ca1af436e82e7029e057c3e14e9f89fe148c3b18767210e1c9c85783d700a20e7474f83a11ed23b5a7b5c39d07423d6c7b4c4ef06a93d9e7b884ff0a461d8c84390af00a23b4a7b2d0b90b853d8e0e98f558ec21e2a3d2c0a5003d1e667aa850d044a1e223c9c0cf21be06ba3c5cf5706f63dc23c4c7130db606ba3bdc51303911dde784837b1e051d8628c83748ebf140487147578a0244a23aac04522bd1d36024910a8e97015c8914749867a43a23a3c057227105d60ba905a8e8b189483947438c5241fa385c3cf20f506260ba8188830f05d40c3418d82ea06320d5c17703550d9e19e8366835f05dc0d741ad82ee06b2328c6270ca11936313864c8c97189c3254363867a0d8a1b4c33d06d118e631286388c9f189c32746c58e161b1235cc70b0d711be63ab86f88dff1d5c3aa41e18dfe0782347c6ff0d1d1a8e37f86a287271d341c9468d8e9a1a32388c74d0e211c763bd871c8def1e6437b46dd8f321b7238dc7990e351bee3d286fa8d171ddc34547418eee1e2a393c7890e4d1bce3c986f284b71e4c12d46a58f261a92263c761098d1cb63af84c688a71d2c229472b8e8a114a38bc74708a51bee3a084528df31d2422946f78e86114a1f1c72d07c51bce39583e287271c5c1c942c58df60b12378c6f905891b7637b82c484b71bc412d468b8de6096a0f0c6dd03c1002634580088d1b1a34004468f8d1e00227aac50d00ae0eec8574f4d8a220dba7a0c05122753ca602b910e9e0b05f48664ed18c5a42ea0c5c4e903153a9e02b90b08c8b18a43224d91893241d23d1c62b20d503c60a480f08b6f18b42db41ef830207ba32ac62b0ca9196631586588cb718ac32d41c982fe07220afc14702bd06960be81a4834705f40d141a182fa06820e3c17f038d14d631785348c8718a432146418c52190231fc6290c7d067e0be819e8c8f18a4323479185f618da3c7c06720651e1628a91528eff0cbc83c476d80d6408a376c4812009086616c82d30559000e10c8f5500060144376476b87ca10ba3a9c5a90b85086610c83870ed508663b5821900b60dc42108f628ddb459476846b78a3a12ec2bf41b18a0205dc84e81b084331dac79486ed00ba086406d8ed1009a40d400142199e523d8c3b5837907121adc02a8f54842b085416582188e1b0e1c1b946ed9e523d0402986ed06f21dac7a080530006017c09f8f0503a6450a376c6b71ec51b4602f83728d6f1dac0018f6522d617b47b684fd0d6e3da43558f41213e3d3235bc38900be1ab628883728d570e2402f90348bdb0e2420f82b28007000c7b1436589de4482002c32d1fed000e8b58003034e3d947aa84ff0da1000e7b28f5509fe1dac1b283791ec645ac01a90f11ed63d340018f0504e2037406d8ea71da2020c7b786131eda16a4002879301471d9428e400580521a943bf85c307e203f48a5835280071dac01a916b1eca3644079840306ae0d4c277839d1ece14743b287670f261e2406e80db0eda1a9437886ed1d4e3b448a0808303fa08a410f80a304aa02842a282ed057a0aec00280030986055412d86b7058a1d5c37d43659e82456c7b1915d1eda3dbc7aa833d1e0a44fc7b290cf0ec61e4438690e91e5213fc1b3840f0ed601740738137053e0a2c3c280310c2a3dac2d485ed06ca450c225907d1fc204621b2cf651eaa13fc19e8f05227e433c3b187910e1a0d9c207876b00ba3ca40738137036619247b28f5509fe0cf41b2836709221dac0378d9101b612d40a28ed10d561ab489d87a50f1e3da43d187530b2a193c257867f06320c8c56c515b9e8204fc7948f6322b60aa42118134a2d71dac7b284e321e23daa8adcf6d1ede3d8c7b28f5509fe0cf43b58615096a3dac271827122b616a43b287630f261e443bf870d0b860d9c1f8840f0716113a36dc6ff0db545a620781368da33d947a0876b03a614748b187631e521e44368908ea2831dac8a08250a2cf0e5c1da513f8ed6137c89f516581b61daa84fc177044e427a8b1c035071643928b0c4a120bd44a6285909da13a1482819c17f055240ca0adc15b01851cc63cc873087fb10241fe510382ee06c2847c1770a0244a20e6c06702fe0aa40e64e7d82ee423a3b5c76b1ec639f4881876b1cfa)) (q (ReplayFast.packedGroup 6 0x3bcc041840306ae0d4c27b839d1ef6027c3698fa0813f000474e80230d4a40fc04f818d029a3b4a8aac37906c63e240008e9d1de63f4c28085230d36165c7d0c74d1f41454e00090cd1d39453e1368186a21f13dc887436386c63f4a7bbc4f700823dda8a5c03d09ea09f40d1513f88423f5a1b1c3631f6e000474e8ef3008a44fa8a0c03b06a544fe202851300d6453c0008e9d2246000474e8021004e00947bd8f1d09ee3f443bbc3850eed0d8e77983631fa13f2603a90e70ed2433a1b1c0011d3a01148628f7b09fe0dfc89f839d1f920eec1b1513f80023a7489484031f923c741dd8025213544ee2158376a2731394819512989ee01041ac512380ea4036873900ca243428412850c589fe0dfc01384e52189408e29981ee9faf42c479e4f2589ca13ec81190328a47008c0228074880b148c7eb8f3d00023a7420280430092012c7c48fb71fa21d8621083850ec1101679280011d3a1014760802300e93f5e79280011d3a10147608023008e01d4291cf251fae3f4c27d90e70ed2148a887c04106ad43a60119154a18b431403a4f259fa600043b88e9c880b3f4c0008e9d080a1dc61c08fc88977000403a8e9c880b10140008e9d01b23bcc022807501b23bcc7eb8fd309f61a6c87387710ed23e8428f84bb21d23c92202cfd71f9210141de80d91de510167e9802100023a740138f7b004a3c748878fd909c610147db8fd709f6147c3b3872707ae0e7482083851fa1443e27b90f9881609f41ac80bb034910167eb8fd309f6000474e835b009643e4857909b0e1e008401380250e4e3dec78e84f71f9243ec1eb84df09c60e741c68fd9080a0d6287dc4fb077243ea880c03f200943e61dc8fc89cfb141c73e50e384de438a874c3bd1f91438e275818ca173141401190b8a1bf0e5429a50db84ba0aba866c1431e39432e03a90a5035d42ee28290b98772426a858c00102823a72851c5190391427e1be8fc8a11f0dec28f5033805607e4842400180023f4a7b1c0530522440a000cfa100023e247e8850120663edc02f8389211e14743b185971ec6014c79e909d88423fda847cfd109c642727b1c501035e089c7b15033a11e3f448788fd909c600047c485011f4240cc29040019fa20e2c0004aaf8e661caa000caaf039e3dec0008fd104de42768788fd880033f4c55781cf1ef6139402e8000a06b13d40d14aaf80ba2aba000c001206a3eda000cf7b1fa60004847c37b1f91000627f90cf0eca1d8c81f9087031a000401590af1d82035c77983bb1f9141fe12e832d055d41f612890a30a4941ee22a8432a0f300cc0405075860a4022819c7630b2e3d4481950739f420da47e4506b80ba020282dc5d91da140ce06d8ef2a04740fc3b2851ea01b1da42924f7981ba0ed2259c3bb09653dde0e581c9034600140d04f7589ee068a7b7c2d3042d3dae27b81a09ec71ab47eb42298a1a015c11383b904513d862ae85a089bf13fc1bd90af0e1e421c393876309bd3d76120851320613d66120877a8b6b0fbc2da80f09da709a408b4ecd8b8a1372018ced300620e2c7664f57864e0cea781c4ab0dee1d42766cecd0062014400183bb06f23c0a7aac25d04fd3d1628b81c89e870aec1294ecd9d9a00c279fc2651da13cb60f584dc9e5713b43104f278bb2175c1ac436386c642ba792c22b0afd3c2620583589e073c947b84edb89a2159a76cc5331dab022c0f74ed380620e2c7694ecf894a05ca766c38b070e3d5a763c32f05c93b0e80b860c9d571ac47ee4e9f80b6431a3ccc053211d1a1e37d86ae86d3013c3cc42b38d0e3d420a7c52b21e500c6001814f056600c47638ed50a4a1d9c3938ed3006a04fc7618403089e0d4c252839d07b500c61b4805d00622abe01a808086c71c941eb40318006053c1598369155e01743b08031077601ec06e8ecf027e0eec0268e9f1e123b341b1870f0e4e3aac1ec4ecd882e3b32767ce9f1ee1042608480f09d9b3ddc3098f788f27138c29040319eb21e4c0188f5701ba3a947b585250ece1c9c1ed8eab894a100c2274aaf80ba1d84793805107763cb21b4c2b3029e0da47638ecd1daa014c28081d313fa04a488186878b2e1a1a3e1d10322020d9a3c4c12906cd1dde201835686d30acc0a780031fee074c1b4812713f9137e1eb851f073a137a1b4cf2707761e22159c0030eee0acc766805d0ec23b3a159c14f0eee3b1c00183691d9e3b54159850121e23b6c76c829d09c643b486d4793827e3c0a3bbc79300ba1d841b4814f00063dbc3bb837b0f86113c25a8f788f87100c7954777800643c47b08f43096a184c22787c3080609c43bb40098012033a3c9cff706d2053c0018f3f21e23d0c7b782911e8a013488185970ec603747558aaf01061e4c1dd8f5909c614727a2c5010a1a3d6279fcf3f06f63d127a1cf7506f63d72795c13f0eed3aae755837b1d491e4e112879286d3000c79583691da53cae02e8f5486d3000c0a78f631e5601347ab83bb1e8614343a386d90e22049c1b44f63806a017c7b1808089bf137c1aa4f2d9e5a3c9627f90af21f214923c4cf23009e3c9c3c48f2480131aa400446878ec6149629284b90a45038e071802901061a1a802c40b0e113fde02f83709fc70e5c0494fe19b1a363c2384f6f9e5a0dec7934f6d865a40327b3c2d905693d9634686d8829f053c0078f5f80b6) (ReplayFast.packedGroup 6 0x1bc063819700420b3416f82170296037c1a58e111bda1a841bc80d5048236d4024850123c50d2e0fe834b12130de41c086a11be90d2e01f8041028e24240a58a75069629fc54180d50482477c4d44a8381fa34f2540c46f08ba0ed40fe806f018e065c16682df042e0d6c8f580df018a47b41be8a8314ea169c1c684b51502123c8dd8321064a28dc2c48a86a3db012c0a4814b1c2243148238002a3d7012c1d08e110082431400151e98296090406a512180de037a374c0db0491031e063821b032e1ba489091e7806a323a890c1fd04a21bac81f818b19ef010401a8c9c8dd3031c10d8197004247848ec86e909d242143b7d1210d951ba601f81431a65031e8f08cf70dd20b3416f8217032e031c8ec81db0edd479624791ba8edf052c4d0822b01aa3412374d1e5059a0b7c10b819723c2031c29391d909d2062c365876f0a8a0e8485086e90296035468a51e599ee0b3416f8217032e478406391d90042335c64784e9210a1b1c2cb91e519b6012473e51e599ae13a40109085207e1d9467784fb0a3e0dfc6718ceb007e1d84668813d19a933de01a81968dd308ac12840c7a3b2368467b802103161b2c3538cf708de11741da8e19074211bc232845d08d6052c51b80a1018e03546914507844e141c02482510dd206ba8ecd1e523b233ca8f2c1f903fa3672408c14b01a9065e16682df042e11bc22e81971bc2337c8f083b51b12080440883a11ba947860a4814b208d47760a4814b23b9065e8f081490296065c0fd81fd208e335a8f1c14b01aa086c86551dd82fa007a408c1490296204400f4197859a0b7c10b91dd0292052c00f91e30fd201fc3f484d909aa136c0a4814b032d478e0a58149003e133c237845d23c5478616682df042e4774237814908ba052c679801f02fa133c6ce81f90fd247848f1c3b506a9478626c84d509b605240a5807f032d477e1c381d4a3bb05240a5817f003d476e0a4814b1012007a8ecc1fb19ad475e09381628e8711f41848742a3ab14640358f76a3a7026c0ab419783aa05f400f819709b915562a4855509b946563389194a3a319c41878485236640842e291c6a39f17f41b58587036e146a8e6c62f0a6211c28e5c18102fe090a8e4c1e90491471e2a9854709b947162e685dd09b9470e244848d1809470639184aca37f13cc8808357017f02fc0af51bd88ce118421951bb82ce46e681584aaa36f11fc33985d1236546d60d98246a127170431a9093236146ce1878642a3630f7c1fb51af890a4652102c2eb049e08128d6c4f50349092e2fc84a10cb1091e12582d3048d3fce7f98744840b077c10251ab87be1bea8d4c1b30561469e33691a18b1246828d2c32d0366468e10c8244a3430cc432d519f87da03c28cec3032041462e22b84328f37462c3cd5039864a126c327503381e640ca373c0c5207108d63738234a337019c0e351998bf61962373c6c30dcd465e0d98244a32b0c3c81051938cce46462c490d2874f0e441d3518f8ce646362e98642a3171ccc1fb51898bc60ac28c3c1bf219146162ab854b09b9460e18c864ca3030bd42e08636a00b0c3480240a78166029c00f517f831e07428bec601086545ee12e8282a2f311841da517783c603528bac4ef06ad45ce2f19171823e0ac28b7c75b0c7145b623383b4a2d70c3433984770c8545961c883a2a00b11dc802515f89e60d528aec589066209140318248a2b73f9c3275155837e034c12151538d721cd2802c6772009451624c80cd02d144fe10890f989e2068a866c2fb216314dc31c509f831e0a02839c3e5086140ce2dc8282a047018c00f50058ab640827f9c79f094f1bfc2534fd98aba3f5e05d8216879340dc1e44ec38a1e3b0a7e9cfe902cd3f462be864e9f6f03ec0aa4fa185b2084a7c4c6f90f553dee19482489ebb17ac326473b8e761eaa7acc5150da13cf61cd84709e3b00fc7b44ed3823e178c1574ec18366090a74ec0cd15191e4e06689c08d9301a41b844bb80c23fca202c50d035d08c63649032813f103c3e1400180023a7404f804b0461027e04f8231880a3eda04fc0011d3a12ec010802500463c7476082311fa613fc0008e9d06fe12ec01080251e3a008c760879306ce1d8c2cb809e8463000474e8fd306fe13fc118479380023a747e9837f09fe1c443b4823184623dec27b8fd30f263b4a25dc0011d3a3f4c1bf84ff09761a6c2cb9087013e0d9a779d02305c939460318f5c8f8701848a2813a8ee30184099411b8616046a04fc40f00023a7404f90b11e7a050c8638f1c813f027c03180611f123cf40948f288dbf009c3649138846300040c281db0461101604f80650dbe1012378c50100923b5c8818259063608d437286f08d4301943564231880a000474e82310d420de4356909f1f6d1a8611884050d423edc36fc51106ee44fc7e846a180023a7486684050462027c1168f891fae039c28680011d3a0124099902d081e0a2c3e143638d421b62118c09f00c23f5a116c0631eb1027e1b18f8900023a7477980451ca2027c7e98fa11ef6009c116877100e908b627280270a02011434e869b207e165c0ba818d0eaa3b5c881825905e208b411886f50dbe08127d0c3631f12454c01f8fd108063bcc27b877706ae3edc1bc90729da743e47ec409f9fa23f4c8a9803f22aa40147ec84e306c63e2428080011d3a))) (q (q (ReplayFast.packedGroup 6 0xeec112806d048601e45714d8d80d2017c6c64de79bce36b465c4de7a3c2017c6fc837b1c6d372e8f0805d00ce36366ba81411971228606380d919e5031e6c68cb91b96348404a80c700c222826c6cdcb1a4202546c64dcb812a372c65c8de7077637e402f80c69bcf379c6e080c508de117404a83b505be0b340a382d5042e3784121822512462ba404d8a389bcf372c65c809500ba031a6e5c0c5012a44826d6c3811c6d368606980469b27126c0b34d8d80b2031a408c065102124261be89089a9300f48ee4cd780c60352666c2fb0c7133266ea83b91ba133164fc80cd1371330668e837b1a2132f603590a28e0b1b8c3824c8f877626ea259c37b096526a60a48147220926861be90b8914305046ba480f844e452473e480b808e202c64980651952018c650850d00c232646478ca5002e32d44078227197a32b41bd874b198a143c450852b21e63304271908f0ec6165c3a348a1808e202c6498cad194a018c647846f05be0b3422e821719720ed40fe83a103b226a2407cc9300c632846528cb500ca32a428680610086005c0d786d50b2e42843b1880f1972034c45089a1195a1434847822909c632f4660852b0a1e43ca4d0cca906f632b2450cc99194232a423282d505b611ac66282b50872105c14e8ac6901f07f4128480b818a037a404c403050606923b0c66b0cb107d62198ff6808f011c0fa817f1015148e3b79138869703fc84941f58ec207d2143c3870d4109ce237846508ba11ac67181f91fc107d613982cd05be4784108804703ea031c1438809101e00ac0fc882d22721b2c35384ef006a148c03f8355073a29d4688803506961c32416cd1d044a36f2407cd85044a3412404c1f5050e0b5416f824304e60b348f08211008e203c26a880903f21c346c6480f808e202e0a4814b006a007a143c2d505be090c139804703ea338c66d8ccd044a0a1a34fc65f0c850a1e0a4814b006a0d2c00f837300fe1faa139c69f008e07d416f814905aa052c3b0824304e6336c66683bb044a26ec416807b003d09ce16f8761059a4784108869f008e07d406382730292052c01a801f101601fc40782871141202e3f487f9050f07e41dd8d0484e705240a58035003e0b3416d837906f645d46cb8e230802100c0fc8e3f1a920a1c139880a8ec3036c023469f808e05240a5869f02fa00cc00f469f9b6a339c02381f505be0b3416a8211000607e406d82431a2a08944d0807b23b5148e0a4814b0fd2007a118c0db0485011e0fa80470a4608c21ebc3b907ad08c66778cb51c2237d4025837d004605240a590471b2e07e403a82310d3e12e4850909b0776451c68e4523808e148c65a814b029205fc00f803f1a9204f46b887611c4529ee2e285b68dbf01d48528e7c8a470d6c02381f50292052c6778cb51c2236f401180490a4638ec8238d9701be242411884b923c5148e02481490296089c73e86d5214209440fc90471b2d028684180a0808f1b7c023837914f632b41bd8523195129ee02386df06f20e041bf85231bd91b7e0a4814b208e011c0fa81470dbe323c64e81f922721b2c65890a104aa0ccc0b984b519911b7e0a4814b07020dfc7068ce71c32000c6f681f922721b2c8508251044e36d40bf8761003e359c01f813d1a81148e35080de808f07d453d814b19ae008c02391e10a4613fc0258d3b2136000c1dc83bb1b4234148f180d504823612291c46f08ca11742358fe10dbe3c9402480451bfa36c468881db0459011e53d81f519ae05240a580470a46411c6c945238dbe3c9402480451c5236e48f48d18808f07d453d8cd7008e478429181411aad353626b856e808f07e489c86df0d96011402390a104a2086c29188111a01335e6758d4d1b96335c013900d00ea011c6d64dcb9a9a05240a5817d003e00f4668813d1b5b148c66a4d4d8292052c8238cd719c634ee02590c499ef103c0994cdf8b36143c8ac4a7b991e07d406382df02920b340a59047042232740fc8f25197a14ac53d859b199129ee2778149029615ac53d881b068e007a646c03f0ae12a0e54185130a1e372a541ce550a2e3712540c04b06cd07fe29590a683eb37740fa81ff006a32941c08dd48a470524210813283ff07d401a8ddd03ea00846ec8ca503fe148c03a46f183320842291c69d207e010401f8d89210234ea0ffc04b0092011c6e88dad0ec2357a0facdd91bba323466f80c70292052c6ea801f02fa05fc2678d891b5a00ac27285011502147c3b287630ed240fc2cb90e7210a06340ff81f5150645d48488385194a374485c85230de12a0e20184011a7609cc6f34a81899e0d2c1bc837b06ae374421f8374869705240a59124832f13442b740c7832e031c6f08cdf008236241008035194a00840c586cb0d9e1a9c8738ddd1baa0e841c080a1000e01d2063c0c7032e00d401f8cb902863532063c197006a031c1a58cb094eb020c05040c7859a0b7c10b8197018e0d2c8f381fd08de117401a83b5195a0e8406f8cf7150229d43508ca906f632d2540c4e9070a32d465484ff211e410c0c5434b818e065c010834b1506338c2888cef09c24784540903f06e61d9469ec3790a492a0e1a58197004229fc6774a81a3b2421466b4a7f809613841bf8fc8869707f4037819706960e847088041000644e436590a104a2086c40880de86972a04237845d076a) (ReplayFast.packedGroup 6 0xbec0ab440580ae1012686c48523293426288913a8eef00fc3bb474980aa1d22237c4f108dd0da627983689a0b01047b54d01890a46ca67ec0411e0933be1928feb1fce126c67181650bc6047c2194ced866216340db901899d704340af4ce784ba430a3d0c49b0f2a1e847f58fe70d32059c81c822b2099338e192864c99b70bec3588fef02aa40cc3c84cd581fa334617d8154999306cc8644cc589263d72660c5f50bfe155265ac49f065e1962654c475096d32961a88483237d328624d8feb1fce059414a864c993b12342554c978bb21032649c1251fb5323e24484aa950733b467584708837106c0b249a9892a049c0b2490989562286831864c905b0cb476048118722114a405c5d30c81202616c82c9031e084a3aac24504920224811474d860a063c7d0909e8dbf0b4c163855d042d1b3e01f83fd22e91a762b286448d370cc42c486568a1317dc88e44b9816e0c2c0c7900103b60b6403b807b04fe041485a446f8072083c0d243af87520ebc238442989da07fa1b4c03f1e110d8e02d90488567017428b8f76829f05240a5814e84e7015c87d41af80160dca06bc2910361031e2e88642805f018406a4021804200bc65880c700b2035a063c2d505be00bc2c9805d048601dc02f8df11bb234646dc8225191e3832017c0c7005e017c2c940e38176159a063c0c7070a00ba063c021018d00be0178021035e031e0638365101500be2c9802f056606bc06382cd05b6017402c836901c636c46888f51044a1b54850825109de43c4848836503e2202413940e3835e0acc1b482d500ba0b7c02c824308ca11bc02d80c708ba11ac0718d151a1234041bd82290e96349c69140e3835e0acc1b482d500ba0b7c02c824300b6010c1b1833d018e0dec6da8d6709de42441b281771ea2100c67386d301c635021b4c2d500ba0b7c02c82431ba23754686837b06c701dc66242b39bea008465a8ddd05be0b54708859300ba01641598cc1048620b41dd8077137506be45081ae8567017402c8dbd06d234720d7c3790042202c6528ca9195a06bc650836901b2324a0d7ccb5195213fc0bf8379018e05240a3814b195a13bc01d83b3003e0d64061804300c6100c0f8820f1926325c64e83bb005a26a20bac1411ad5011606c80468043031c1b1802106f20d92010c363004201146ee414f82fa00e400f4045818e05240a3814b09de00ec1d9836506b2030c0f8820f1b2e009c0228dbd02fe363400f8df50086018c03380751a3a35c434e869b207e421c8428f410e9213ac71d8e431506053a022c02700de012403a869d0d3640fc2cb9085097213ac3a681af1c7e347410d840110220e32010c36300760d8c06383b3085236340108363028e052c06181f1056605d436790e700ea012402280d91a110ace063814b028e030c1078d8d1b12361402480750d36165c3aa85091dad00862148363018e051c0a58021004e1b7c6c683b3018607c41078d85056641f4284c50904362042214c36300de031c2148021004e00941d981470296030c1078d3309de0d941ac8403071910a6214803b018e051c0a58ded009601d434e903f0766030c0f88175121110a601d84290d3a01d4025804501b23442214d03f00de031c237814708ca1174235814b09de0ecc1b2835901860e3420081f1041e05d47f08da5009613fc27180750852423a36fc14702961b7a4d4c175211242ba484c3b3028e052c061820f000514260a3814b0a12341236fc021004e3624284c3b3041e030a1b1c0471a42448403183631aea142466d8db11b8a42e46da4509808e448403183631a4235d428480611a561404023804300ea1a6c2cb8ed70dbe089c6e88cc921351b7e0238061028235da284c047008637746778dbd1c76008c36f436386c6031c2958047224201840318d21121236844d48df51b7a35c43a585091c8526a669091211212011c021800b19aa1b6487380750046009466889a919d53356690912106c63684063852b008e0184031850919aa36c46b190ef1c053356023912100c2018c0218cd492132424708837f1bd90d8e063852b008e448403080631a42010c1b18ce301a636b2671c047002e031c27784dc86c7143c66a8df519c636c46b18ded1c06008c1c0836321dd335666a802319fa36746de8d710e96390a67ec37f224533566778cd519b633f41bf874a9b5b011c89080611b5a34ae0118d2a9b5b011c0218d212242018c03080c70b36381c6d68d9d1b7a44f46b847898b2e421c3c48f289b5b134c063859b0a56011c021846505aa0dfc27f807521ce1da42cc851f0cb2138c2d78e5c9a57050466a4d279a4e143c695852b0ca6166c2c8414f829e38fa6bacd7506fe36761be8e109aeb37d41c08dec9a43011c037806501bd32e601c8cb899e700fc4d44cb989e2083c0d048a180f2164a06bc0d7008d00be005802f008d164e06e80468a13143c2c940c79c2a142406380dd19e514264508d21197201146ba8d9d004e36b403a869d207e438c7258dc11bf20eec84d85091c9e183c7294dc19aea367465c80271bc2228469080451b5a01d434d8597018e33cc01d8d8d1b823d4471b4d8d8292052c0bf806b003d35d60a4814b208e36346ba8e191bc136366c68df91bce372c6e0811f114234846fe8de09c3336346fc8de71b96370403083691a4137f616f82d5018a)) (q (ReplayFast.packedGroup 6 0xc341725251a4a21af20c8c19104294a6e2788566a4f717e493d52998a6e085294bc32b0cd60cea94ac8f924bb0ca417f925ca5270994156529183660cb480c528f87de16da946c62d04ce0b92945c4d509b2163a944cfeb1fce1b9a62cc493092e3162911c493244549c60aa879101e649c2943c0ff130d4a162f1925aa50749648099180a50305f40bf81d2818f11f4063527f8cea0cea93ec67f067549ee21f90f49ecb0cf47b25277890249da936c1d324da076293cc49518f93db608f85e30ae63db2126c573049949de2af91478b9e18fa766c32f228d191624086450c8615342af8ecca4eb174431f4f6580ae3d942025273865a06cc93986c30f56338c81c85e30ae6468a939c3250936364c0b280c5023e49be937882c8ec30cbc2fd8760a4e316e490243ff864e19ac2fd83fea4df0b64664525185f64942936c0332359498610884f124c149ae0df8242a4d30a7c121526784c60b92932c26524c7171c76852618066068a92fcfeb1fce3b4c16c86e6a4bb078c92b87a70d7a1b9a92dc5b90c3517562ea85c71bb94966179810302a9495e17d86b11fde495a373c3250dcd370618e8dc0a4af34448088638a4ab1ac40aa525380823dd2928c6b11fde05541388790a49f0ca419d524d8f3e1a5c690524b8baa1372924c49b02c9491e01c803704fd080e17582029bbb162c6ee524589ca0632921c00b0229490618492110c8d48fe141803d050148f67f49178a4774844320523989360c940b252378612177c23e86469b270c946c95235a44e00cc13f5159a2b227c2919c36b071948c61de864e815b07a40568fe2a45f15cc0628246833b13b42b4410b82160674142522d830205fc122522b837e461c0308246a453128432e4fd3a0720c9424d8fd2a44f09fc90c81a0a32b46548bc52238bd619428f7c25d0bae17246dc51118c5e44420eecfe723de189c18e8feb1fce364c91180c50dea0774124522588f64812911c31f0936338c14d81649bf318b46fc41cb8492090c28981ca8d3f0c242e9869ea08b11ec82252218ba6197c68040bf89060c1c05f521f87da11c2861c3070216430a90ec2eb0669486e2ec8e54a427176423f92129da7126c1928feb1fce3b4a8ccc32f2331486613f84f50505485e2f18438a42b01a409b5213821e4812908c28109e238da907c7ab0ca148368828618a417074c0ed805d2061482624085590c8d481e18c8334a40b10fc7f852038bf60aba3adc75b06694806195866f067547fe2c28656a23b160488e51fd8a2e186220dc3df092a106a8fdc2ed23f303f40aa51f780b2017412151f586b244a401d8210a3e7126c192825d055a47a4849c5e3023e424a8f8c6790ab6167a8f7c573207147b62dc8280a3d70fac2f985c91c75435e192849b21ae40e28f4c25d0555479e7f59178a0c70bec83151e385b208426dec47f1b79477e36187ab19c5477624a8325198a04ac86b51db84ea0b928ecc79f0d2e33528ebc64d19b61e9a8e9c25d0bf60ab28dfc3790a4146ce0ed81d300ba43028cacfe92071381e1988e069b3b155c6ce4de188fe37828bcc49b20ed45861d08638a243097481180050c5a44828acc2bb13c5453e12f80e704fd45261778636a28f182432e513d8ba644ee3388d00a24b156c338880aa2430974002832d0c5e36e288ec54921bd442e287860ca20b178c2b98650a1f7063c10a4e078b1a162c70350ef8cbe17ec09c8642a193175c0ca8284a18b157410a50c3832609fa85cc5370c76080c0c28280a14b15643224fd1892e3f42851c1b30559427e08f82aaa127435c6714ed399c63b4c0b2508f83063852844c1e30662162434d8dfd0a2e4062832c1c120311b9e81c86e71b25418e31c90131a21412629b9074a08f11548bc50338c5e079c1725023860a066c7f0c5d705013f262b985a09bb303046ec4fb78e060cd27d0c66721a53dae2d886349ebb3fb40b24f2d831e074a792c09520a93c260a4825f1fe91b8e17d86e302a902fe08580be8dc7404c3c84205840a1b8c35a4f0599b61af276bc06703913b06082810b003d38a6197825d0cce38a486985fb1c22160485382ac9cbb11540af4e55860e430a729c30505b209d41084e4f9fd636446304e4b85b20b2c16f8e029c870b6416582809c7f049c5db4e3b84c216da71bc281050600f40d04e2984c217248334e198bf2458270ac25f003d38462eb86189c0f0c147fa900b04c2137211acd91064208d26ecc48302bd181e3038dd89bfb09146fe82489c07402c79682e49bfb018c0e54df984c20b926fac19b042937c63b190871e8137b601d83589bcf01740e34de1821e057a6eec58d09b9376630184dc9bab0c5c0b34dd18616030410b4dcb8b16437a6e2c5890b3d3706095849502c936f6182810f0182057a6dcc4dd1b5a07041564db584ba34726d8c5bb0eb936b62fa85ff09b936960ca81d29b43063c0ed4d9d860a066c6cbc1e3042536262c1858709b935de31390648567073c159427386f609ca6bac37b21f5350627f908e99cf17646734ca589e63292695c4891ffd0d2e17a834a874f0f3c1d34d27892a475a690c2f31f6d3476182909e805b00b48a74d19809e442a379c3410de50f8e1a083e28d1705ec345425b82f6096a0f0c17903c10e4e19f83929a2b0bdc8e94ce38936338a662c31f1989202e184880a9a23) (q (ReplayFast.packedGroup 6 0x17b46dd41a98352130c03f87848987073c3a593730b2e16b406d84c28b5b073c6d980510a8b036c68541a9839e1d2c9b985970352036c2618db300a2342a261cf5100ae344a143cdb700ae37ba0d4c0db0351088e03f86a08353088c0e7874b26e614943b390a105c20b5c1218f4303520a1a111c2dd05ae073c156874b26e6165c31782e10c56088c12184c3050e3d4411384bd1a490a1e317862b1a1608ac25e8dc684470b7416b81cf055a0b8411184c3050e0912261c07f157d088e0e7874b26e618bc315821b044637341138e57097b14442cc422385ba0b5c0e782ad0c56088c03f86a1172a4dfc6e3422380fe073c3a59373043a088c11382dd05ae0ab484e80c506b614943b2914d2236188c314862b17262e5430e85b917121b2424b8fd1081e1e9c3d485ef1fde1a5426184bd0b5a0f2c36e839105f2151431953738b2e36bc3cc8d6126e637ac1498f291ba6376c84ec38921394dfe2be8b88a6e7165c3cc8d611bb6421c2cb862b0bda108c6e984051e523a9c10d828b21fe37941dc8dd68e971d8c3a585251bbd1d2e3b181cf05ae0b742928dbf26e637dc02b937f0bc61d2c28582ad1ae61b6438890ad081e04d29bfc7630a4a4df67228e250c26391a9bdc50f0b314de6317862d02fa13dc26e5373839e4dca9bbc21b0b314dd66df829305c20b5c28882451c7a089c55f83891c494dce6df862f05c211b431682e308c60b5c22d82dd02fa13dc1c3879709ba391415685110526091471e8227157d4dc627f85011b654dbe84385971ea2371c7a08db28cf70c0c33d536d83f64212754c1fb1d514dae2798ff0a6d319fc927520f89360c8c6c8857d0d86483a934c2d924d141c618b848f20e1381e3158e06a31f0c2423b918ea6cf1bfc2554f1b8e46323a74cce9902863c6a9b2c39507694d8e3f787f1056e1fb29b0c04900e942b628690aca6bf0d745f8535da4aa1e9a9adc7a71fde33329acd3590c0217ec6155359971a17e45ca535780be02029aac6b119a1129e24684a723054d4e24e9072a6a3117c25b48a1891a2282921c01524854d3e05d8214a38347040a9534d85fa4c5419d534b824a0c7496f467b8cf6190a9a4c47902bd3fc6239843b1fe1455e27785670c5e455a9a3ccd1222605929a2cd21222626a29a1c48d05de12b43a787511fce3fbc8c186370bc616e430e53178ba64c5a9a0c55926754cfe181867921494af633a92bca67b0cc432b533b8ce249d299cc54d21bd4cde06683c88f3746042e0879aa63f0bcc0aa5309864a05a2963c32312114a3e3c385ee89670144259528d85da4c22916c30d258d31662468c589b9707ac6e54fd186463f42673c30719cd3426133928e85bf01a468442cd85be008429b82cd042d1d569168754a2b7018486346b789f61ada7c3c14925191e8618a87a09eff12348ad84aa9e9f108498f4ee18502440413f4edd9e9e3b7477782271dc13d3e7c38f4f1efd4cd617c8636a6670bdc0ab5331858e0aba984c2f726114cbe009800b01854cb63588cd4a65713cc1ac532988020a0a993d0130e894c9618b89a8a647019c86353218d62344404a8305042e0b6466d4fe599b6344416c8fe4a63f01a41ba502ba05612b298ec51909b94c6e76987949bdb0ecc6f6531985ee055298bc3090c8d129e25387aa91432284256515ba2b61d3a98ac2d1058e0a02989c0490ebd4c46246831920e103ae0758114a60705f4981530f890a191a986c44b07194c2e18c8d76a6130bec5384de1860e3782084c3e902114c1e1f4813aa0b7098482d530585da055a981c1810425481e1779206a603047c21a52ff864a479275dc1fb03f23aea97ecfed24391d6e18c875aa5f70c9c194876ca38b0c248e28646921312344844d4d899a353297cc307211e4bde141828102fa3b0297ac32125bd4ba60be92e8a5e7370444440b5816a007a084c25f02114bc619089b6a5df133c26c856e832f13240cb52ed850a0a0c18281a0a5d70b1c32e52e982fe0742973c6b11a294b967d38fb906fe3a32971c4ef06a137b62778dec8c070cbc3019292a5c30bb417582ef122940ae8158164a5bf123c8dc81649d8f18ac12e8ec6a5bb018403191e89c2b402c70a82e49f3b123c2564f87845608947c34f4f84663e723adc2ef0eb64522759ceb304023d3a96dc48f062e4b66256902b02cd46ee247831723754b5e74281431e154b5651a82f915b91b9e7f38feb03c60cb4373524ba4b2444c6e045c78b8e492a801cd152006487293ac47d24e94b4e1638658a5a30c844d452cf89da15aa94cc2fb0d623fbc6888639012a4a62807d00f0c7138fe0928e3ea59b06cc10c882ca59713c40d24ef38032098c77952c98306007400b813305694b1e2b085cf0c8137661858dd899d711fc18580bd19d54b16033902ea587057c8a58210a4470c7c911528781f64a1a92fc32d24bd4b063008132a57f0c0c193927ea57b0c0c06352bb84663e0295cc03d04214ade55a82b715914ad61778638a567178c30b52af8be64aba958c5f30bfa4612957c5fd0aa94ab6211860c8f2f14543cb52ab81fe46c2954c2f10d794a9e18e832517850bc60ef82f10db937462ae8dd0a54b0bd431a52a3899213c490550fd89a643f27b6c0c51ed9424e19681b3064a126c664909305594a86300843f0c351a76186869ca53f0c342e28642a53b) (ReplayFast.packedGroup 6 0x1a8e0e58de687af28b42ba88011b62286a051c0570ead013e351804f014632dc1eb8df68d47028c02785ada13232bc1bf8dee809f16b4051837900a6341482081f105ae0b8402c805d04860b3c3158fd90b2a013c6f78d131b66374c6ff83bd0d45013e16b82e1048618ac2ca804f0d291a8e1128afa8d2b0b5c17082431bbe18ac2ca86951b6e342c6e383bb04562bea34ac62b0b2a1a5468b8d25044e0ee457d46958c56165471e8225078626ea027c37b1bae345c6db804f1c3516b61bc85ac844705dc7b240a386f2088c25e80a28a8b089c4e044bd80a612f2111c22309eb05f427b85431b7e014c27a8d0484470de41c0822302fa13dc2a18db726f213e428e80490ec6165c1ad854484470de40299253221e176411140a386f2014c65b9253221e028c27185d91985028e0be84f708c6116c317846d05c61e5c6638cb706f2443c1f8937909f2014c92982691966100466185a90b8642dc05141a9997e328c17082d7048a06a465345ad80a641e2027c04f101d12f602f90788353089c4da409f8c5a18ac28a81a880a7014c04f84bd02fa13dc9bc8543037606f40a08d65028640b469f45438c5e18b498e4053813e12f40298cab0a324de21b0d14d1b62150a078c4230b59027e34a84bd00a603c465b84ff0c5e18b427b9379214e06dc0dd8517197e331c2928763210e3d043a48c95193632bc1dc809f06c11a5602980f1196e0d6c84c8cae826f100c99440f1826e03c41ebc37d1c2503c625e8137009618bc31684f7214e38f434a870f0e261c9c35180f1004a352c71284031c2644a41ce83d68d2b04dc25e93790a2e3914317862d09ee429c71e81bb036e13e45408f410e92103c68f87c31ae504de1bf8525097a4de428b81bd037606dc317862d09ee429c1bf84ff0ec6421c540840f0ed2439c09b837f09fe012c3b19087215e2a0420783b90776050469287c31af104de0258075004a1a5409b80e71a851a566b487491c3d16b6316862b0a2e0aa430645459bae3d4473e8e1b1bde1a8468b44f5a6f2144471e81f10092203c6ef44bd80a60762078c07506f2050c88780f11c490a56011802519a50a1e87690b283eb01243ab41a9883e1832078c4031a95014e0e7805306f206a414380f11eb2130c1bc85ed26f2443c20181f509ea35920fac5ed21e20dec111850f26e2184c28e87630b2e373c02b87471ac239f46bc40f1850e06a40298379039e03c40fa846308d210e488790f107e2100c14a8d7f027e354a14ac2cf05ba0a0c16b82ab26e212f46ae8db31a72372414a841704e22c7225ec293097a35ec6988d6509c609c42d487831e5112f63cc86d70e8212f420b84f5827e34fa25ec2930c5204fc5dd8b1d0bde16f46a841f586f212f48878d65027e34fc205861c81e30a1c029837908c611a40fa828700be00cc170846d05ba11a40be80dd01b6024c00f80f106c713dc3bb428780a60de4143836307131084364436385ba0b5c0e7805306f20a1c3c282ad03520b8416786290c5613dc9bc843709f214441228dbb1bb638c47168293044e06b45658acd159e1b542cb927d0c3e414c3b98763157a19f495b86b707a24d0a143c1a900a6073c261837906c6443c2118403050d0d8e16b82dd07120ab41b184c3050f4dc41bc803305c20b3c16e84f7221e0d5487883f1050606947ec84f506f6387c11182871b6e350c70e82930b52440c138878289eb0b3c16e828305ae0ab46d98e051a7e3804149827116410e261c484c39be612f61bd8e0e87130e243098e0a87130dec3098e208447138c70e41a9839e36fc0d4822305264df2111c2d705ba088c15682318bfe4de2111cdf71bbe36fc17082d71c26036c1218d1f044a0eec56141a99bbe073c6df805306f206a41118227044a38f43508d1e8447036c6df8d7305220b7416b82ab05c2090c111862f0c5612f20d4c1cf1b7e014c1bc862f05c20b5c31582dd0f0a391415682930352036c12184bd0447384c68f8e3d077a2b0a0d4cddf039e36fc11382251c7a088c68f4053839e0b5c16e874b0b2e06a46df8ddf00a635cc2618df7046217b41c48e45055a4dd47a744c383521d2c2cb81cf1b7e377c843862b00ae14342028f29215a39f468c821b051616b420790ff1c7908c60d48e2480a718bc31580531ec60a4473e84f903564ddc71e41a98e96421c2cb81cf05ae0b749b981a9055608c428084c31ec635ba261cf510a021e6468184c31afe0a4c79481ad1aca089c1c486a11af1130e31585ed1aca015c20290ad1cfa086c20790ff1af108c60e782dd05ae06a4155874b210e18b43158d5d04624dc46d980550e920d9c8578dcd081e18342878dc7077236da118c1a9039e357416e82d705561d2c9b9911b05c208c428a85111b9a09146e382951b760e2455f822b0a8908c6118805f0c5e18b40be84dd09ea37242618dcd052a16a42f7840f06ea0e246dd423189fa130c6e641a9835213e49bc41a9839e1d2c9b985970c5a18ac0d482311ea2440c14585ad0d2a1454216860c8d2b421c2cb8e7d22060a2c7a8846d0c5a118c22d862b08d21a54306850f01b6348a34ac40f06ce036c68945ad8e96165c28580db1a5108c60d481cf0e964dcc84382d705ba16b46d98367081e1a5411882ad026908c631782e105ae18ac28782310b311a569b785448b5b073c84e8dba8987))))) (q (q (q (ReplayFast.packedGroup 6 0x480265bc321268932be195833a99570bf419d4ca7865619bc64dc2ff0675325605b90089587156c6864abf8ab23432557c30d0ab619021fbd25922a60fda507c24f046b077c0668234941b02e46f048ed84ba23b2503c589049127b6181833a939b120c05c815e93770c3c0af48f585fa45ea479c4810d3d23b62e983090505203e12e832f2405200619382aa8f870f3c7f94799831e0a123cbc723095d058e06281628f070c6448447779fd6058a3b9c7511fde46023b4c32f23a51d7e08f8fda8eaf03f48e04749864a4d12331c477093e198c25b4727893a10ba375c5e10c411b5e24e84308dab3e3c7a582011d5d1b26194909689d313a49b646a583f23afa34ad14d0dd519ee17e92008c47123c18e902a8bcf0c7c484436386c633422a2d3271a29150e7f78ccd0a6e4c82290c17902f61b7228fc2fd26d113e68ec8ccc89eb097466d44bd8b721b8a21bd32d0ea11006359873307e90f5e17d86b11fde0e2e8b08d1086c7404c66642958b7203cc37142558a6e025483142318a5614bc12441f5899213442b541a981fe03ec47a418b939a03f447641779bda0da40af413783f200ac1d0818b210629d2051c1fd101d02768af840c80eb0f4c1e88c3880a711dc33d40498082001c6c691d4800f001c0248e0e809f17f42174049800e384c003804f1c3a138c024404f800e1c9a024c00726f213e4029925309ee341402782cf0c5218ac16e85b905060d8c2018def2252424419e8caf009614843b28763210e42bc0248e1b0a26143c6db80a31c3d01262b98f6107ae28aa003c05324a60b3c16e8007009201d4878877680eb01240bb805324a6013c231845b0c5218ac16e809d026e07d490d8075142a285c4ef88f326b6331203ac04900a6494c03a81f50bb218849bc850f0a2a05dc682804f035208c42f3867f0cfa45641e789ed05762772118c3431ec228020fac23100e906a66fd83b91c9104de4fe8a0f0686281c1e78a1f143a19f425b409da6f217f403ac04900a6414c92940498092001c0298d0503e213dc027862f0c5a18ac894909100ea429c7b08a2d1426376c716857d20f901d689484f7000e10dc9bc80531a0a0b8416b8075048a146c7b085e30bfa188c3158a1b145a284c4e08a1f092e15f419183df1bfe19441db8f8880eb13dc0039091086e01249bc804f0a1e37cc6dd81f51c610126003804907163892024c0070092014c6828041208237dc17082cf0102016402e8fd90d2901261c384bc800f04dc9bc84f700a618bc23682e308c60b5c22d82dd02fa001c65585430f2e14446518023855a331c14981a8800f04dc0bb80531a0a07c49bc84f7009e18bc31680490a32429c6fd8df71ba637fc65c8ce520ba008c3b287670ed21a9485090e704aa01d419980071c1637cc04e84b5045305340b94049826e012427a8df6809304dc0bb937909f2013c029822919720a546728dd31b66008c3a480490ebe089c702850f1bfd0a569bc80531a0a07c427b804f0c5e11b4171846308b605f43cb8511052a36bc6e3907d0456342c0a081431aba34e46dd842122b50a56024875f1bd6203c72b422980a634140f893791bf6378c6e185110092203c724413786b613dc317862d0452429c09b838d00a634148208f61009e280209bc137009608a4317862d09ee429c0bb804f00a6151414a8e49197233e48748524852b151402780530772147c85d8a132296100414a8ded0b4115160bb80531c7238f465c89a119e1147e0258177134235d427186d6826f0d6c317862d09ee08a4853817700a6494c68282cf05ba32ec65f83b9142615748209129026e0e32114c51f1bbe013c9bc851f196e0d6c0bb84f900a6341431582290a1e38e46df8cb90a8a1d2410d85950aba4104986912884531b5402782291c79147e027851f0d92329c6518229197d1b260bb8053009e012c36a900d00ea008c3ab8cb90d92378a3abcce1045233e236ac17700a6370c6e38cb91342337228fc17726f2014c027850f0a3e012c36a8dc31972151489146d580964de428781770eae013c36a93608eaf013c029854519721d7c00046d5809e40322a2c04f00461e0a28fd3790a1e013c6518cc703eb015c3af4177a6f213dc029817d0a6e07d436a851f02ee32aa28fcca705c20b5c2a185111946168465f82450a8905de0298d050a6e0b841678217009e4de40fa86d5196e138427c86290c560d6c3b98ca30eae143c28f8cc70ec602ec0bb477383ea1b54029853709ee18bc31690a70b4232fc1dc8a128dab014c682853705c20b3c36a47579956329c65f8ca30a4e0ee411391191d4d07d629b87570ee607d23c1ccf119ba4c4c67f4773a6f21dcc28885a08ee7014c68282e1059e085c037838d017641020fac75700de07d427a838d0ee507d63ab806f00a64de427b804f02fa13843b9838d0a86144417082d70c5609145168a13138215f40fa4773809e014c50047578ee614dc0298d0508da116c225875722511dde20182828ee714dc0298d0508da116c820875781760ed23a5c0dd19c907d628c85151b8e07d472b47498092432a3a3c62f05c20b5c315858f0b2a144c12146858a2616622f3c62f0c524a6a0bbd0870b2e0cf40bb8f29215a179c2f58685145e14e450647278c2a388236bc0531c9a32e467d46d581ba085a364c2291c911ade1ef8aaf2361) (ReplayFast.packedGroup 6 0x10c28580070086075c16782dd01e20a044e58e2f04de3652078c0070086075c01382d705ba183c15689db026e19fc0784137800e010c0eb8a0081e30aec4f54043800e074c02180f1004e075433e82d705ba0aac003802d03a6009c167862b1b7608cc28081370bc6183c14084e30a3a1d8c2cb81ad04e61a9c4eb85e713a109ce00382911ab106b600382dd059e0a044e389a513b206b412784ea826f001c16782dd0c3a440413f8e31052604dc4e341d581e219fc01340f1800e074c500803505ae0b7436382ab000e074c231846901e207549ab843083ab0b7401a823305ae0aac317862d0c5218ac30684c906aa15a4236845b1ef103c630e846908c610cc11980070c5e0b3c31482dd2202067413f8ff701e2137c13981d50f1503c631589a5136226ac4d185eb01e11b1e00381d300851aee5b88a4f0a822d2a353c26f1c5d13ae0038d8b04de37a20d8c0070362369c1388d34836309bc84a4187800e06c46c58ce10402378a09bcd4704da3652078c0071b5209b46a9402d804e001c16782dd0f0a1b1c0e98789026e09fc06e8d4b000e366c6ef82e108da0b3c231845b0c5218ac2348cf104221aec0fc802d14a2294c48086cd027e03f43c08e251ae612d40788a4d1c8a123425587511fde1e442758752826f1e243c28ddf000e366c06d80dd1a3e33c47098137005607e471c81870d961a9c53a839d1e391b1e00382cf05ba1e2477086c68f13001c6cd826f04da39048808d4a8f0b001c6cd82cf05ba076c3c282811c8209bc363cddf000e366c11989a303f607e436347858c2a3892363ccf106ca38e2351c05d05c20b5c35144e3800e13942718da68a1732cc1c08e0e89bf377c6eb837b1ba5108e6788ce906f63392202cd1f1a2e0dec68941d583f6389a04fc007013d009611980070c5e18a401284ef06ca15a42cd804b013f000c64f8d8f19b226846d1404b83f233c46488d3b19c900960038273080a00946cf8e391a7637ea012c405036200ec00381fb1b36363c1c084e11a8213fc0258a7f0ec635d426f8025013e0eec69a8d070112108c0ea8d870fea1e2425d8d58884718bc315851304821662202c007193e07ec65d42739c02385a0d8c00704e606c46cf427383f607e467a4233800e0b84167821106ca35fa0d8c1fd19b1063650289b91fd227e206bcc5b160615f4640409f800e368c0fd8e48808700d4872402781ae332c7238043004e382c3c28e20804f001c6d584e5004e0dfc86787651c6a40fc0c64043800e36ac72384e5013e010c06b8ccb1cc213f40d890f71c160dfc867814102861d8c6c18d55210e039c8b48a808363398430c8e47000e36ac06b8ccb1b9e42cc369903f210244046aa409f813e06c472380d7199608cc710418da1320632119c4ff000e36ac27280d719960dfc02190cf02861d8c6aa908701ce33dc540409f8516001c6d580d71996009c16b82dd1b9e0ab4155878504e5010e0038dab01ae332c01382d705ba010c145809f0466373c155806904e7382c79486d3207e38d484c92451c8d08ce02180071b56035c66580270c5606e403581bf1c16391c1bf84ff140a26e47f4909a813f0b5c16e82ad00ce0aba021c0d71996010c0338e208087010c73082331c16027c71a42339b9e14340218e61000e36ac06b8ccb004e18b43158e350c22397c87186c70b2e10147b18d8300c2108c696860d0466143c72c40439b9e010c0038dab01ae332c013850b0da640fc87182731cbd38860a08d8284e7441c71a40d79c6a001c31682cf0c560b7472382730bda382c84c90970c220a04710837b01ae00d459e88431b9e47f42d3860d255e3da284cc0071b5609bc3088e5ea12f391c71a82730bda382c00382cf05ba18441408e2106f600d459e88430b4e33047b442739c6a43c430c41b1a1ee382a06bc0071b561394316862b0bda382c02b82731cb2143c0d880d705164ab46c1508381fa054a7bac32d03c609740028f0902960b34923801f25ba49aa3d2c2d9059609fa291c0411a0a41d47ba41a983f2148a05ac0a9016902c605887a4831706a40c5507989e207fa609c00f21b901d603a8c128c07180c6ee4c1b87a60f3c60d4fe99fa23fa46c8507184ba3b4a837c6712149354618c848d1aa13aae7558750a0bb1d3c25550198ce21692807c3bd1efd40362be8f7e9f470bbc8684f9585de3e3e8dd90d11ecb08ac7bf4f59893e19527a7c56704293d2e19390da9dc73b8c95d8fa29e870ca480c4ebf816e0842757c1250c453ab607981548f4719943d14ea7864a26a273ec67f0c3d3936181927e9c7b1ac48464e2d85ee47e22cec6790b39387633f85a29c3708040fc8f949c0b07ec6ed4e01800e000c0fd8dd69aff0b846bf4df787be03fc3cd4def86260cea6f3c2fd1ead37360fd8eac9b8f0c7c6bb47978f2e34826e1c0c51fa536fe80790389b671a4431c4db1816e057a6bfc0070425326e1948c9a9af70c947bf4d7981e602540a94d69861246326b2c2f703fa055a657c665060632ba6b0c1431df93546177906e9a8719ac69fc32b1955349619585fb055e0b246814d2385da41c2686c2ef20e1340e3358f56992b0c2c64a4cff8cbe1a7267dc33302e533761998ece99a70c5c96f4cc7824e4b7a503c331140d330e1e784ac89530bb425487238e4647e265fc6b123f132e61958a070596)) (q (ReplayFast.packedGroup 6 0x364118419980c60ca40f182fd1bf2061c8058d9d1b12036485f4063830e00141948ff503c60bf480082110332018c84780d10395018e17e81e3065237e403180d30d09018e85f80631e8500de0f1818705fa0ca401b8e53059a0b920bac06500d6090a01bc32903c600dc7ef82fd030e09d4172814f23ee0364121806719e605d46584037806e061c1948f0903c61d5417e85370a5600846fc84ef01b206720c3c2fd05ba001c14085d9030d1b4e0e987e8833b429c121418786520bf419d816b0da60b7400382810c5e0b8431493690c2a183c0c38d7f01c608420c3c2dd000e09fc140862f05c218a40ce8763030e491c88480dd01b2045486d81db002a072a3b1c02306f2086c6ed907d1c491b4e16e80071fc11b3612e91868d8f189437b44fd862a093c80141f38d7a1ac48fd41c383d64ce20d5c16b17061d8c0d58bb31bc213f20d5c16d177e2eac24584ab0e9e3fac6c88acb02d62e0c0b68bbf1756122c25587511fde070c5e2918116420c1c8a485bb0b724ad429b82ef0c4a1d3c7f5876310e20c5c8f2816521a2031402681210d9a050452f89e50e8a07f40f98b9f0dea2734056825b1d821b4c03b81b50356398a0e1c16b170605b45df8bab091612ac3a78feb062e47946c89325057a03145658bb916421d8c187848502be05b45df8871244247ac98b8bc70d8e3dfc5cf85730abe153405684dd1d82070c123476382da2efc24780b714be02e45cf87630ecb12b41e78baa8ec705ac5c1815d02da1d447f78745057a2f1459086c7262d1d4e2a086e88e973fb46c84747823e15cc86b4733823a1962386c019002a4be2374c2ef22de0cd2366c74d13c91b2e8d884e313511b1e5df8bab0a6e122c1e784ad0ea21a9e38d91648d0b078c34246a383c6409c342c243201241e410846138d623fbc93845e781e64d522d6cc8d0819165e25086548a4b12148d78d0108464b3a28ec6f70d7a26a2285c49d096d14062ec861a89fb0af459044fb8d623fbc6688ffd0c6d13ce99b8d9087ef040c1fb44eb824e106a271c7330d7d137e104820d05c9130e321845508ba1964805850888db0c242e9923a88d3134412e84d3099236e2211c30d253e48b4810854f09b9047628790210a560472202c5fb19690b5e0328370850f14ac28884dc84e733f4001424d889a185a119c0c726760b2416390670cae16148e3422d8cfa16920c6c49d0ed50626247902a826f00ec6f6835909e6191a04fc52d009702341cd404386e613441cd402d894217e432a4027804e3bbc1dd8fb0804f0ee41de8ee6804b017c38640238086008c30980268047027c025802d004a04dc06d8501000e16b435080230702000c70f84e5050d008e00381d305ba0b5c01141379b6e0e0406d8ca2813f00940218027000e0b8416b82dd0c26185415681d3048604dc0c4800705ba0b3c140809f138e0af44ec418985c20b5c121800705ba0b3c140862b1b0e36bc6e48d0b04de12d44e489d71366274418c8f64826f0b8416b8243000e074c16e82cf05020ab433f89e5026e361c6e4826f13a504de00382dd059e0a0404fc007052637ac6d48e5b1a5209bc11289b28097009400381d30086009c04f862b004a28143148a030086009c00382cf05ae0b7424684ab0e9e1d447f38fef0096178c15689db198a27f430a843f050204da025c62b004a281424684ab0e9e3f9c02582e105ae4b1c325824d1371012e3158025000e012c0eb8a050c52280c021802705c20b3c06c8211134e061c17c853700b2027e25a89fe80b312346d9404b804a010c0138007059e0b7402c81d3228609fc4e5861503610096003809f03b6012c012862b0319027e0258025005a08b487b80db000e027c0c48dff1b46139406e90cf19f21d9481f91388313001c2928765031240fc6c791390e95062600387650ec640fc8438f411a0e44e406e8cce813f001c6c58de51ba6343c2728df1219d012e0138043096a001c16e82cf0086009c30a82810c26012c01290f70c5e0b84231862908d2062433f80dd01b60844202809f0362071c0c384ef0ad1071e51880cd1491062600382dd059e010c01386150502184c87b846308d2062404f81b08313012c0128027005a010c87b86290c561a0c30a8613006a137c271800701ba036c211822d0b42071c8ba851d087e1d94018903f03f20622116c62f0c561a12025c02d21ee16b2012c2330086009c30990f705ae0b74025822d004a1a8c8b182ae804b010c013800705ba0b3c30a8281005a00942d689ca804b185427580250e8d027e201904f089e039c21c4025800e0b84167859b042616b401289a68097010c01384b50466001c16e82cf0c2a0a0401690f705c20b5c3158249018a036c06c85ad042209cc4d384eb0096027a139c9d725fe2742119c00705c20b5c0ed86e90c5a18bc0bf81b709ba06cc0138e510466166c3a342338ae6001c0ed8043004e1854167862b1b2e405433e8035000e0b741678281008611b422d862b01ba0ed40c38353080606c45238a531492290c52683d11b8d075601a8352838f13f427d8e56835b3d1415781c681e31e547f38fd0808703c4016800708da118c22d84691b2a13940218df3219e1d9481f90811a8e440471786a721c606240158a8306ca38147134043a1ee010a09bc9cb230227ea078c02d008643dc2614043805a) (ReplayFast.packedGroup 6 0x5f43d982c7060a19643e4875b889204543ad47c98cd20dd497785a68f6711640c3475b8c220a121fbc3df07ed005e00b865ba502201200bc017030e006c94082bb0f661fba2f3c17f0302196c945824485571d6c90385b90e06179c1424017830e1164163817f002e00740c182bb055621da3e2c18302fa0a56140829504fd1ece24d831905da05fc0c191f30f660b1c2f191d68f6705fc0c1817d05620ab408f82c702ca09fc35e80f324a90aae09982aa8f6349440b24375893e206a16ec49f234d006e3f087dd19f613540bf8017003a006c0c3867d0f6211d43e487e50ed2127c16e87bb026212dc3d98125088611343ea87c506ea1f3406a80cd06ba3b223e4c18710861ecc7f487cc8f63061c0c0817d0f9220f43f288430f661e843a292b50f6214dc7ef484382fe0aec3dd832d23e520f60bf876905761eea419c30508b1208633e8ca8903719b4654480984da1aea400c48f20ed1fd66c9922f20711f462c482448f17127421d84b68f1303cc7f84785891a193a3b5cd210f651d8e3e48d21108911ae1839348887311ac21c88488eab1c0490e46d3890a26ea147c28f107a0af4431465b9066206c12788928333066419382c70cb605ac137465ba502066419387ee8c2b15cc771822b044e3b7a2f0c6bd22f114d68f386ae83330664167833b0cfe4a0440141998332072e0bf817d0da506660cc81cb0302005c0c1859305c9072e19c81990a6a03740be81cb1b9a3ad40e5c17d040207f47a9419983964ba40cc41cb867606040c1833903960b9229ac02120164a040cc44bda49a33320ccc3010f5e0bf43f681710ffa348424786af1fd641dc0cc87ee887303ec3e8419982fe005c00e8183064e06640bf81831001061e0b6818708d6061c0b681710872007400b865b01f621242248535026621340938f3a8873061c0b8816d0cfa196c07d8856830f05b40b8865b02da05c40c3801d0022044c21c84bd057a22644438cd108e61abc7f585e10cd21b8c44e85b9064a48149a288888bc3112429a8615111210144d48325113914d6239850a89b711cc22484b6897b10e4424883f10b611cc66886af1fd64c9442684bd2409061e21c817f09b619a432d8187107e216c42e831709364d1c147811f024e20f489b884c830f4a0c0c344db899e136c21c83f10bc2007400881130a6a1edc3f085c11e3d14d63aa883f23f61abc7f59325109a14d441e90770932211a29ac3170a691d5621c87550b82061a3aac4cf09b610e41f885e11e3d10e621c8449089a133c00883568cb7196c3db446b81fa03fc3db443982da10e4008801d022611ac3aa876302e20af444347638ce611dc0b8850b0206005c00e81331dfa049c15e88888eab1d5421c446b8ce611dc235475582e2196e15e87be88d717442354615a5e6218a21cc43902da05fc0c1865b0c021854156465b907a09bc181828e8c2b19cc21c816d058e0c4c3aa86af1fd6196c29ac17f080a44dc42e811f249110e629a884902fe005c00e884d0c2a10e40b7831302660a3c2759189107918563db8535109219cc30a87550d5e3fac6e0883d080a3a9c42e47558f6e14d442486290302060c0e582e523f620fc193865b84de20f230ac2c705ce0c0c41f83170c2a32fc35e4615892a05fc0c18dc102ca427c41e4535802200748db81130a6917b62e892048a6b19cc23b85d1089211ae9a8840c8527128493d426f803a005c098826e851f0ae415d883e84df007400884590226072c0bf8181030609bc14782e506260ae415d883f06520cac410885d024a126c8bc8ef70d860a4c3d58ef9044e1942147cd39052234c2137c13f08b2072c0bf8181030605f41478d5d1e460b9413683130f6e03f4798826f10910a3e15c828f08b2072c3db82bb01fa20fc424826f0302060c6b782e5066e3cea137c43f089221346638850839705fc0088017003a051c22c8113039604c4137846b0f6e04946ad8d2f0526050c07e8d7d193235ac42485ed0896358c6b38d7106f6210a235c01d002e072c098817f02fa11ac1368d5705223612235cd37052234ba137c01d039600440a3845902260b540be87bb107a03ec69982bd04de218c6a78d450c2a0cea0e5c2d502fe005c00e818303951166008801d030605f4140827f0bb2045221cc1470c520c3c80542dd893e468216dc48f0936126463241cb8556066696082ac830f216c15e889882eb17dc2f891c72675053e2a3814f0cb611542309021059614d20a7c2c705a6408422c853480c7181c82c40458366414201cc1490296007c02291ca806f061c19482fd0676086c0f881e3006e00e423582db08ca0b3413f828302fa063c0a78f7523ee05d43078171017603641218067087209d40318a091c7e28441e68d5f20fa35c2031c063079e4d2c4ef4063a696277201cc0630176061c19482fd2016078c0e58fdf033637e40318f0900721d546c48e070ae6066400282dd0ec60f3c6279195173d1d8e634919517550b760f1818700c60ca417e900b1e1200dc06e80d9014e090c033827584ea39d40a18efa84eb04fc0a08e6a8397018c19481e305fa37e401b820f050a13b406c819d849207fc121419986520bf419d86750652078c0c38ff500c606644048fdf03363c2401c87551c0e05c40b58a29252a289a0ccc063017600dc031820f050a13b40cc83290ace))) (q (q (ReplayFast.packedGroup 6 0x11a600884688ff300447ba40b1802202c205ac0110169180e00886028977004425d47f1802247123f7c0111d81171e00885c68fd7004495747e980224ac2322c0110c89135600884d48f5f00446ee45d58022175230ac0112241181e00886068a13004428445b1802233022aac01123091376008861488db00446c442ab802236b214ec01123a10a3e00891c6834300442aa4199802240a2053c011014d061e00890f28307004426e401f8022007a0c0c4df034105fe29b8fc882fb15f411a401da27a05ca00bc49d06ed0046940801700221fc40cc801d1005004600b818306660604403817d0022093c0f887eb100616c419693630ce211b20bec181100e05f418b817f066a1c047f58fe70fea1fac7f487f88303005c0be831702fe060419a87011fd60aac32f81870ffa3e043f78fdb053a37047d285f90ff50606008824f0fd60a3c401417d830205f417582ed0fd21d7c3d74187865e061a00bc01702da201441b87f1062e20f43f48803107e093c3f5828f100e16c415d8832907f201441b87f11f461ff200bc8370fe2005c0b94837900a06040be8199106e0bfc04a82130a6e05ac83187ae907b0bbc0be81f100221ba419a85370e064c0c94c830b0f5d20de0c0817d226a06623a5c74b2099061e3bf85fb030d081604d82051a2900ae041802a90670cb43f74825893a110c410481b8402000a3f6cfe71fd6126c3f681648fef3fac7f392390fdb45cc67147e587ca10ec21947e18b8e11fc81492048c8f120432347dd8b4a14ac2d3450b8cfa142a019c1d90066074a3ecc2a5053e0b92004c04d010600223b7c263233d13a627481fb0edd1f462fa8265055d1f362e886710c2d1f262e8913a8f7f0c3c98747bb8416081c15047b7806641aa166c149014e0b323d1cf1b1a411e2e09f81548d470cb40f18243037e18a418686a3014e052493346a3861a18a419681e3059a415c3514233894217e432f83310cb105d632f81750ba208ca3b5c32d05b209940ce47639c363ac2126c67d0499137e00384de80eb306c03a44e189c2449a3adc2d124d10ace00382b28e6711cc3c5414f8cc2053a2f6c47d0bd9063621d818c8e1b003c38646c9864e414235ac49b261110e61698438880b06ac4a743ad8cd2101204fc3ad013d196e17d92708c2b0cb46dc459182923bca26cc30b2585135619691ee88b34de47bb443985c2392a19bc30306560cda1d3c2650b6d0cde33287330f4509be32f80c684db1984852426b865619ac125421d83c637420e5c31725e1061e0bf92c881430c342b28fd6803b0c3421c401b81764312008c1cb09b213540bf8181030605f4364801105fe4c0c10885370042028400d855b044216441938337003a036430a8ef5044a3e2a00ec2ff030205f4412875f04dd006e17f818102fa084405b801d003502860c081830c560cac172401d85fe116200dc01b0fc2216c179818102fa0bfc108809502ae1ad438e818102fa0bfc10880bb116202549818537003a05c446e401d874e22f200dc18102fa0bfc1088095260614dc83187b705ea028431c87951fd60bfc33f81871eae1f6440087ba8023072c0c0817d00224c0c7ef830d061600740be8215012a4c0c18587bf061a226468881811fbe02ec35a871d10fa061c446870b1105004636481cb030205f43b18011058e084400d80dd25d2200a00dc18102fa084404a85370ab606040be875f0036418c32d40118a6e00840c081830442087400842218c524a72008c17d03021d7c0508305057a004210ec537030205f42ad875f0036087441b9063199a02543cf82110d2e0c143b58010843b156c0be81810ebe196c18a855b00360bb429b817f02fa189466687950f3e1a5c3ad8cd1002209ac13686f5043a08847a4859b1e8d1d8e29b81cb0ec602543e4889920c602dc3df47c98ab6224a3b1c537039606040be8211061a0c2c18288990f7e12f441f46c98f92072c0bf818102fa1f3417f87630d911f360be81810ebe1efc3e887cd11311f4615581728f9b05fc0be92990f4e1af43fa889d051e224a3e4c1cb02fa06043af9281057a20cc3f647b386620b923b1c0d904211d7e1858ebe8b6305fc0c08245048615cc6e144cf9b2608ac81c40e38b6248e2050c4d9099e06040be821101c64c0a015c02b0142421221cc55b26050a3e0bf8181051d0aae8c781868023004441f428f86621f4200ec2bd00230aac00b801b10a2216c14780110e9e1d447f586b11fde3f748a480f30b721d7c992884c8023004421c85b90dc61d8c8a44011802200740894439851e0bb421c87b302ad10e614784390f671abc7f5875f191e21323afc3e5087e481430084550ebe10ca21cc2ed1fba1d8c21c8ccc8ec71e547f5813f1fb510e6647884d24e211ec21c8762851f0ccc147443987423e72155c01b055610e47ee86b10ea2179e24784aa8557005c00d88dd10a24a0c4624017802e110c32d801b030e09a415592810f650aae00d8017030e116416383050f920ccc0c3867d0cd2179c15547c98a8a12749408ca90fed1e262dc87888f8b462c25b42ab82fa0aac47247b38fda1fa43adc3050f89005e00b8669093e1f243d986590bc6061c3ad87cd0fab11cc25b47cd862e234c27588c88f670b1c3d9475b8cd2127c3ad92d308b11d6e008801d02fa1d6a3e4c0170cd2127c0c38011003a) (ReplayFast.packedGroup 6 0xe9444a816d0f82126c37d86af0f2a3454406900511360bec1c543a582e20e0c38c887f0c4e0d0419f816d0f82126c38b86fb0e3a1abc1d183a51a2a348429b8095101a210487d87f28e330e0c0b8849d1042225238ad039077a364a34ec39503051a1e3438cd08cef3fbc3588cd10f121e4225fc49d0fc9100612e909287070e0c0b684bf0d3a100442d8677116910061c1847308ea22ac20087ca8d3b110c224869c8cef11d425f887511b2142c47344bf82da0e0c33b87cb10ea100425f88ad115622cc37cc6730e6519de0b684750cee1a74285886c8d3b21d4461840110e119de23a816d0cee142c39986730fbe12fc471467790ea21c425f88d72682235225fc49b0c4e0d0419f86fb097e1abc8fd44c58b46171423643f38ce61a721c1c16d070619a41f944c186de0dc4264800b06a90fce1f984730706127c42784b687e721b41c1849f0cda0fcc4278815096e115c01685f90b0a10cc7fc842e87e70e0c33683f3109e0e0c33186490e72220a1f9c383093e19b442787d48707213c1ce881507e60e0c260867711cd13061c18673098a130233bc4730cee12dc22f85d126763c7420644c5909e0e0c33b87b889830fcc1c18743057a216225fc2ef067e0d0431386f90f3e18dc18c86f70d7a131425f89a9057a13043be85c2870720541a0833d067e1c6445388e71176189c18c849b079a21dc37d871502820e0a38cc81506820cfc38c88a911d2230418b886302da18941e6885d10221c5c3f3883b0d721c7468a8d211a220e8c417881c8e33205431383190a2a1abc24d871910ee05b43e387bd827e3f7238cc5150f2a1abc38c83cd117e05b417791611a221f3a38cc49b0a2a1c6419f83a30a6e189c1a0833f0df21eac7e490388a2b189c1a0833f10f10a2628a828888d71abc8fc43f390fa11ac1f987d309362054451862706820cf419f82ed0df61bdc35787150f2a1af49828d151b26025440980c5200a233406f806f22c20e0a1f9c46b02da0d04313833f09361bec39783f30b721bdc35e86af0cfa0c6442788770666100409288470f7a180430d446b919e11ac20087e688d7233c473881511520d0419f886b11d218944608863079a1bec38c872f074a0fcc1fa80950b8203cc235885e90d7205433b830f194a3402427c443109e21ac43a88d890e321d43eb486b889212d424f919902da21c420082bb10d5220e43a88d690fb05b4436c86d0fbd21e624d86fa90db1004465484f8892110c43a849b0632189c1a0833f1186100437d88770fae1cbc09282bd07e60fd4436884f0b7203cc183917a90eb12544249069264921c615d87bc90bb0334438484d857a217a417c0952092217a200c34101fa10048fd4815909a20bc40a844d0cc62172426c815089a198c4264871867a0cfc24c83c702cd213618b882f102a11dc226884d1352236424e88698ce612da426c82f02da1f9c40a86bd0d6247ec46786730e86217c07d8fdc908f26a444591fb0fad20be2268815105e1ee623b84b7093a05c40b68d69108e1f0415e87b8908f126c192862706820cfc37d88770d5e049c690884e905f19cc40ac869102a21c422688750e7211cc25b849f11b2049c243862510ee0c5c42e47398c4a0d0419f882f0e72230c3eb8cd50d5e1bec24c88b68e7312541a0833f0d8e1ce2417c62508f205bc25b8487093e236444f8127062e21da40ac86910ea18941a0833f093621e4093881511861bec3578cd5109920564348879024a049c436849b10e2113443a8473096e22dc423882f109a1194231862506820cfc37d86af1a420d0c42788ad000a345440a487989360c9443a862510ed21a6438844d093a12dc23c84570e66127443a8625089a0d0419f886910c61bec22986af0d8a41dc43c86010866047c91c88cf19aa1f9a43cc7bd19aa21aa434c49d10ea1894438844d0efe09ac12585f9062610cc08f88770932221415d886890ef0d0419f84530d8a059243ac871089a0d0443b88d7093a12dc399847508f2233445987e301fa05c444d8fdd0d5e1ae47f588bf0932204483b862710ea1dfc474487790ee23a424f8871089a05c425b889b02da11cc99287e303e6233243bc12721ae15cc11688e290e321c433e88e290e319a4431866910e205b433e87de8fa705b43e948718c4a0d0419f82fb0df61bdc35787950d7a3344690863720ee16e4438813f2472059418b889e90e303cc09f923910be23d443c47398e722122126c5e30b720932260c317098a13043d386bd19c644ac0b248638932126c460485d82e2227a42dc49f0cd212da42bc341067a04ac20c873f0d8a3702428c73f0d8a3a9a426c16d0fad21261a0833d024e1062423c33f108e12641a086c6908f1af46c8484585fa42aa421c3090ba643ba41fc515004920f60ac92b90231091619681b3048a0b64849450b8886142a267cfeb1fce133a41bc55b0cc246ba419c1e3140e199c34d80d90bee17c42aa8216900f063c8d9480585fe49f23cdc33f06821bda228d1810f361e7c22893668ec73aec3b148038aba407a3fec1e901251fee3348f588fc31f8407d80ff12cd1f8649a80fd16711ede2db8ed108ae119c1da9128839f073c3db401180221f820bac01102e91a8e00886a2859b0044166433780220cda031c01100c50a1e0088286823b004408e44238022108a292c0110a49)) (q (ReplayFast.packedGroup 6 0xbbc98848498b12386231dc18f2002085431d8e42908f181c34d4119802a002c08c4843828e078c41e80e9044117de18680c6898b19c42ad8aaf245a13120a7c589029e468422a869b0bee17c4420828f228d2106284933c907704945cd40bd817a007a41cc2ed05d224ea418c263003d108e32f922d08464a7c3d785f72679158607792148a9f15842a78182905f174c6da482999da162419886671b8a195c2f8855490430cb48cb45178a2e183240ec2f302ad205e7f588159b222faa21ec43d0afd204e33791a0898f0e4c263468d8d1a131a406c6b11fc9201e33e85a68f030aec52d45c38b861e0439647ff8c5a415a3f9c57304591f9e2d481758bde1d04396400982ea00221b0c17506c11a3e0ba868e898f05d4263475d82ea1d72396c1750e591a360ba868c8fcb0aec5dc47e396061f7e6c88c5a8fb7113431047d785fe18c23ead077174d1f4e2e092a48f9f0ca440247cd863a04943e5c0fd268d1f26226885a8183157406090468f8f2d94690898e8f8319fc65547b98b123e845d347b599262eea3cdc94b1a422c723c5d25f0e9d1e267a593230d911df62dc91488eeb201c30f43c9891a0f3c1c88d91019a15f41e44295860a063c12e829482ff01640bf8f7e8ec30f3c2be930a8e7f0c5c12792fd1b21195617e825d19b61952390c5d30cea4d3238cc67f1cfa169c6cc85a50a1e1552362c6af0f2a3594666469f8bc63d2a343c2d31da519661638ed28cab1af43d38ce3247219062f1811f1e9518c633f8f568a4b0c9c83842c18d5e1d3c3ca8d1122c212b20bbc641030505d60ba848f02ee1df425582c305821d4496f86b10f151456143842e898718047a544538b8e18621c1c5fb2332117c1c1813921a616142c0828f228e060a1c1c26514f50d06314869f10160c242e9845708aa154c2a384c30a120b442db86550b0a0a3a19fc5090cb109c63e685530a8e08a62fe85f3030505d61c18175045205da0bac38302ea2384313817706820cfc45c84970a2a22bc13884530d5e1b146c88d211a2a20c44298037102d14561c1817511c222e424b862702ee0d0419f851501e603ec42982fd0a4a237c13884530d5e1b146888d931b2245e404a80c511b620c4437880324e6097491a80de8a4b0e0c2924515870605d447088b9092e189c28a88df0a4b4cfc46d451582ee0d0419f868684e30e0c0ba851511c105d61c1827111be05d4657888e82eb0e0c18b863111a212540ba88c704e2237c0bb865f0e3221bc4218853117249643578feb02ca364429288308e330e0c31888d1092a215a0bac38304e2237c0ba88da8e2f0c0c33286428c630e0c13888df0cbe18c2320c3eb1c7518c62fc84a107061964163832b0662223c4188631070609c446f8643090222bc3208177070609c446f8537040a205c55788da8c630e0c2fc84a10cb20cac447877f10de09c446f82b70ba6214a230c581029d09c61c188b907061184447831702ee0bec3128341067e126437d86f70d5e1c043ca86bd260a33446c880951062452431c833504e214dc6b2885320ea205a292c331023e0e0c12588d1025621bc2fd91a90ffd11860bb86310c4a0e0c1a0833f04d619ac46884950df61bdc35786bd117234446e08d91012a21bc41887610bf6434c09c8c9b0d36118440b8d15115e40741da441f861636c21c5c30f0cbe00b4322829d0a5614920bbc1770e2e05dc20f816b0706223c3138341067e126c1c580c51b261bdc35e438b8936189c1a0833f071615cc7c4903887170e0c1c588b8887b1dd42f7438b87063fa41c58830879714dc64a438b87061ffc8da82bb10dd043e087923706ca3782087c48507ca177c087843d08190cf624587c282ef107c1c5838302ee1cfc19e83cb0e322344135888e8797235c135889a867b1c8446b88e309420e0c46f833d067e199c8d0802d117e20e418b8573091603341e5903702cd1c861c186250e32234446d84a107060cf419f8667234200b445c88310ae61264066879b0e420f2a39fc38b083e05dc39f88e88efb0d0419f848f1e051cfe1c1871911c105de0bb877d0cbe1cfc45a88d9061e1e24467921310991e261c188e1091e0d0425587510e620fd407989cc8efb05dc8d7877d116a1564473477d861e05dc3be88ad04da23523bed1af061e031c2428d690c52051c25081371bda0ebc36983ed209d1cfe33a865f113d05de39f81770cbe239a0bbc39d061e12148d78d01018e05da39fc39d0f9204da39cc5850059107e1c187db083e1c5e2468716883f0e2c3eb83830fb60d0419e833f0fce128424787390f820cac39f87e30cca19647818e09083e38ca39fc3830e321f6a39cc3830fb61f9c1c587d709421f7c38c87e30cc246843da87cf07061f6c395c0cd23751c6624787188e2f189c38b4719867e0d043128f028e2f0d0419f8f02866f11f419b43a5861e09ba09bc30f090a04dc369803f06d20d6427787be87170d0419f8495024e212439f86930d8a0594161872a87070e2c1c18171111612541d2889f10921cfc3629077075a21921d2c1710749147636289a8874b0c941c583831116124c3138341067e14721c5c443070605c41c5889f074a221438b882905ba225238bc32110b90e960b883830716227c1d2887f06ea22521d2c1710706205443d83cd11090e2e1c1817106820cfc313871910fe) (q (ReplayFast.packedGroup 6 0x12e44e144a9891e12b415e874f1fd641dc3a88fef15ea2b3c55d8b1304ba3fcc8a48a410b7234744e243f9891e0c5c256874f0ea23fac3588fef02ca0af43de892d124224644b38ff32292097447f85b91a3a23aa091c099003a165c76782bd02462aec985857320322ada091c48f095a1d44242913d262e14dc57d86a715e1026600e8597081e2b7c2478ad1104e0c946bb88a1095a140c3a787511fd61ac47f7907702ca2af4091812107f22b7404b891d01322aac17a86390c6e14e42de409995a23fcc51a830b016e0c94256874f1fd6059408f87510e3622842f190db05a6085c569853722c9025e3c885a91a22333404c80970a7214f434643f9803a123c56884ad0ea21cc438d86b115b609c456a84a9123a0fe456944a99a2a496447043f9a2ca1c2c29b80950f7e1b4c2dc80f307f100763b78597003a12a4246930b095a15f43a782bd099e21345ab884d261615f447484a502e626d625c8a14895300743b783150b2e123c96d84ad019a1d3c3a887591fd61ac47f7869920ee059447382bd0f7a071c5ac8a910972285a0e3c99f11fa245c4a989412292063c12e830523d900763b784a5091e4b6c25680cd0e9e1d647f5869920ee239c15e84a9099e348c4da801d02e62b0c0e349b5880a2d5454685ed905e284a254c76f0b2e123c25687590d320af447387510d6226d433885ed14a62b0c25445ed91ce449489e8a870bda245a4dac76f0b2e123c256874f1fd61d6434c82bd11ce41dc96d80cd16b22a3450b882f175d26c647e8917105e254a3b7c48f081e12b43a787511fd63f9c7f7876f064635dc4508fd10aee15ec83b89b1136a26e64408bdb16562fc417a86390c6e16f629e85bd02e926d64d8876f091e12b43a78feb2472047c83b83231142178c7f38fd10ea226cc5ed8bf104ba3fcc86d8a67058e0b4c8118cdb12b2484c8fa49b18ede123c256874f1fce3f443a884a517de09c400e87310d622fa459580ff1a42256489d85b907f11dbe2cb848f095a1d3c7f58d9117e51bf63b780b08ddb02dc87d45979372123c18b86ed0b2e12b43a787511fd63fbc0b2811f19260af437e82ef256a18dc29b85b913622b044078aac93630af437e8ff313621dfc4078667156d26c64d88a330e9a26d237ecacd101e2ae22cbc6ed1372123c96d84ad019a1d3c3ac8feb0d32239c2fc8c93057a1bf433387390efe165c12589df14b22c6c2c082d111a6347237ec48f095a1d6418b82bd0e9e3fac6498165023e17e496d80cd17560cbc4078b710c4a3434177821f0dfa281612b82ae93770aec5cb46ed93720c5c24784ad0e9e1d447f586b102ca047c64982bd0dda22141498aa9158a48848fd891a8ddb123c256874f1fd626e464987590d324b6c25280cd11ce1bb433089bb0efe2962376c9b9091e12b43ac869911ce4b6c06682bd0e9e3fac649888514be221425086ed163648844a44753862a1d4a4dcc9b9091e12b43a78feb20ee2af43bf866715b5280e08f880e93fb123c256874f1fd6276c3a88fef20ee27ae5c2874514a9276e83b8b789373123c256874f1fd626e43bf8d910cce2fba4e5cd9117dd26ee41b81729137171444d49b9891e12b43a78feb20ee26ce6c88b7a91330c8444c48e998d623a45474753849e1d4a4d8c2bd05762aa24d3c43f20a5269615d8b2093430aec20249678576246a254c5f70952253e2ad85a6895326742548c7491cf0c5447348e985d6093c98848e7849e48722f6c4fd1fba47ec07985ed152d1bb6256875116aa1ac437691fb18a5239615d895291c70af45a548e19556449451a475781361d5a46fc5370b4d09c621f8271267523765bd82b91655236e053821691b308a430c48d795a628d4568848b1fe5235698a88d3a3d6175c0c1480d9fde2032468c03506b12036866880c919f42d410848cd864e1ffa465c4a11d9923269a58ba2918f0fac1d748c5945e336c47e48c382823cd2460c2170b42079c9bd48bf8c160ac2302c1e50125017e02d805f20e510c6302818286db0734218406d86da01b23b7c12d0edd22f61c68035265522ee17a893e9173078c17f913f203d22de2648eda916b0ca40f182ff203e229c11885668e7b052439e48b3831e390c80048b18eda430421a48af8b4a1f742cc48ad895e1d3c7f5848f20ee2aa4562845115991bae6cc86ea827b3c44746813d1e6922ae08f84c2915308a430f48a7842e13c410848a39f0e158a44fc1bf025e44da44ec3910e1640441d1489b8e7211840c14899819a21da21bc4370955225601a838c9127429c10c488f8a9e202a446c1e72239222e1f2842f00d243d2444c43f0bf2199c30b46ed887e47ac1f292370dda153c1b5804e910f0c6418a8afe8fe312043f848858942197c8cc46ed861a17442f6906d0dda3c72441cffb085d21fe887821490fb156c99d487b806a3da2429c149243d02be42980af003d0a461488f828f6718ac0f187b290f3085c10a803d216921de24792d890eb04bc096801e90e3063c7ef486f863232843a7486d863221ae177817e90cb115c83d486384ba0ad22b1c5630aa2060a429c853003d217e2e986ec8d9f1b3c1da485d8c1e0a0a42cc00723b5215e15d82bd1649114607f84508087010c2384853a16a3f8a427c3eb0b6d02f600c83ed1e7902ae05580bc887b140c95a9149057614e42dd843c909b) (ReplayFast.packedGroup 6 0x134072826b16220074143804d01ca05ac32040e584d6123c256874f0ea23fac7f780e516261d1483b8a410fae2b3a072c67f091e12b43a780971fd61d443fc8fc1087e22b417e8cab05a2336c0b591791235025e1938f5705923b4a026c89b108a00741358287009a0bf425787512696259c5e2880d080901360b5804d0f764d2c475404d864221dc97a804d095e1d447f786b1258e3dfc45d857b02f60a6c0728bc5012e101244dc01d02d612bc3a78feb1b22007433f826b113612bc3a784cf1f2d211600e83270c02236c135816b108922ee257874f0c4e3dfc11786f511762dc43cb899a91770bec45d48db864e19fc19d82c9055e047c97a48a1a1ee4c02444c5571be91fe69a58acc8f774d2c4a9475d855e0ac416c826304ca06ec0dc855511b51d5e2898ed68747268c3a289d4850f00743dd82870eba0e8c1e9867906063d5c3ab934b17291d5e33c83250b3b3dfc2adc5730b490e8e00e87bb0eba12bc3a78feb0cf205ac1d1855b1b22226a2adc16b060619e47ab84af0e9e3f9c7f592bd06463f447bf857323e212348bc8ba512921d5c52c43a38cf2228425783a30ab61d3c7f390390ae616721d1c4af0ea21c6c358874f1fce222481c83910ae6167429b83a28f77007495e82870eba1eec1e988e918462b9c0b5848d09564b1c191896b0ea2178c9a592df01fa1ac45c8811f263e3d2c59e47bb895e1d3c7f5801d0eba05ac3fc864111c20a2c3dd4967895e23fe3a886b12696101468a8a5e91d71e5c59248e987a630ca1b6c36d085d1906257874f1fce3fac495876f0f2e48e46718641156d1eee257874f1fce3f445d5832710890a1e3ae801d0f76111433a8287079e31a457d848d09561d3c2678f9e91bb05ac4c047bb8eba0074222828711ba4afc24684ad0e9e3fac3dd48e1891a12b43a78fe71fa22132143c675257a169c2d2855321fa0a1c44a835891bb31a424584ad0e9e3fac3fc48a18efa24bc6f387971575226e4c2934b0f2e2ebc6f38b588ff31fe458848899246345451c4845895e1d3c7f38feb108921662458cc2908b1fe47e889810f2e3b4c12e8b548ff3364463447db9f7a3e441158ee88f7721346c8876e8efb4d2c567476fa6962b2a3aec26b00391ce617582ef15091a3609f8eaa830313c40c04617800e1eea13cc27910b1184e33e87da8a7b0c9c4224469853e4b120a7c65f029d0d0632f83408707199c39c43618cc20e0a174c1e310590116196804482ff0cb4234412385f6184a087c4e706c100e616a803880eb0c143fc401d82460074087807502fe14f4574831505d230ec177934b25be3e3c5cb811f057a30f44078b4285d30c5430b8c3d1f1e0bac1748a7d224a2d0a30bc6610efe26ea29ec123003a043c1e8848b0c2e2b82091c17f003a0f4c08783cf15c60c5403a8123183a0bbc29e8f8f183d14f6333877f26962e22091c17f003a0f4c08783cf15c601d41388c17091e12ac3a887590d621a648fd82bd11ce259459b8a77097227e2087c53d021e05fc3468c3b088a30e4091877c8d1b14f4087817f062e1a343858af3024621ac57a470b8916185a346c72b15e114f6087817f0a7a11143b7453d821e05fc222868d0ce214f4091870b0eb91a36245861715e104de06691e4821f11140bf801d079e043c09b81230d19221e15e8b568d1b1a343bec317091e12ac9a5886b0ea22ebc7f786010efa1872346c31715fa31ac7c782eb05d20bb45478b57136a260a091c445024504de18b83cf15f6319c17781371f1e31a209bc3cf026d17b615e8b54826f0c5c42682bd25be280c5aa41238bf2199c30f410f803a0f3c0bf81230d1a2bec2f68981110e0ba45aa810f026d221e57d8c69110e3e3a2f6c2bd09fa0aec5aa8a8d0bda2eaa091c445079e17e4442865f024621369a58baa906b0aec58c482b85762e6240fc2bb17411f9e15d8b9e8edf0af45a18c390ce214f23aec2bd155a40345a6470b862a0c6457a417f803a05fc353c6a717b60f445e546a787a60f3c5e644a9a6962e120bfc4a9003a123c0bf8ad117b6185e8dc8d9082ff0fe40bf848f079e2b4c5f88445081e185c5f986a717d2484c19084ab26964b1c7bf87510aee15ec7f789b88d4f2b4c190845109564d2c96f8b2b0e9e1d445bd811f1fde44cc3f68745197a12e453346178cce17e401687390efe185c2c088d311b905fe1fc844502fe2b445f28bdb12ae364417d86bd0d6234848fc8b2917ba17644448fe917cd05fe24783f9079e2fc4569895906420bec353817f17e51a9e33385f9005a1ce43bf86170b022dec46981250f622caa254c4a90d1b3b3c13881368b7b178c30f459785722dea29ec5d323d6202c30b85fd051d12a600e83f997c60f3c5f741238c2e173c44d40999a2a29ca00ec40f0b2e007404c812307f2123c256874f0ea23fac7f79077057a12a498584a70a0616f455c881f155a4ad48a485398a7214f43f345bd894e4c2c281848f095a1d3c7f590770ea23fbc20792130b7a2bcc4158aeb256a452429385bf0b520d8494745bd894e4c2c2818627062e123c256874f1fd6059409082bd20ee1d447f7840f0b7a0bbc95a91490a7214f42d485ef0f0e096c3ae81790de916f6253930b091e12b43a78feb20ee1d4420788350b7a28fc57e853f8a06189c38d83910aea1bdc2d585ef0f0e459429f875c8b7b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x147c2f0888f12f21e5c5a6488f891a12b43a787511fd61ac404b907710e72c6469089468ca315cc2c186510b8e4aca146c28d0db91d7e52f875f09163fcc5e2484385722cc2418c3dd0df5064e0c981da8f1b38f468a47878576297a3afcbad0a8a25223a0c75110b11c6e15d890282c706cc8d482ad023e058c3ad4633865a42aa2b3c30b016e402421e85668c530aec0d5443d8616078c05b88a687f3078c3af41e1808a4902086c32d028e0c2c0f180b72012229c3ff855508da4192083c10d020e077606880d3003d059e44781dd091e059c0f083f9198606ac15d8bee87f307840b3848f111e1d3c7f590770355078624784ab03c2059c00e874f1fd63f6c15e811f0c0246a483f89d2874706cc7b3882c83c3059c24781dd0746007444781e1044207740b38885081e0fe421e8c0e8bdf06cc29fc07f03b110f63a8874f1fce0a2c247903919c62fbc448853f14dd0886110830f0c520cb40a380b7000a210c3694221865a051c0f186a3044233ac06880d3106107860b3848f111e077400e83a30ea23fbc1fc8c0d091e078419681470616078c05b87ff2012229c29b819d0c72031415f887687970c2c0f180b719d61d7c80488a721f2159c29592908747330c5f7425b87f230340f0cff314dd059e44781dd003a18cc14e83a3091e12ac424848f0e9e1d447f58fef20ee059c5e48745256a0f2c53141678e9e3fac7ed8121062e0af4247816720ee1d447f7871b1fce086c20786272072338c2818741087a0e441e780c90aea1bec2d585ef0f0e1e3412d81e110e62c8c29f8307113a29820f0cfef05de1d140f086dc887b2e9421e8bac8e8310fc9098b1b16460f3c9a143a3891e18042558317091e1d3c3a88feb1fde3f6c0b382bd023e03148d4907f11b60e8a319c633053b0a7433886f38b0e1692319c48f09562124247840f0e9e1d447f58fe71fde41dc3798b8713d621845c2903919c6325428185370c7218cc17a85a9162a17bc909874116fa16fc5bd85750e591bce3a88fef0e9e21240a386f30c2a497c608874514e51bce3a88fef10921bcc6088b350e8a0bd453983cb0c711bce3a7848f081e1bf437386f316562ccc3e18a448de71d3c7f3903919c6140c7f592390242189c24790770ea223741c883cf0df616ac2f787870de6114453888970a7d23765f8845117d1236e19681470616078c05b8c950ffe229c0ce46fd865a11fc7f58fe725121fd416581e9037e066437e815e911f077476747bd891e078c3a787511fd61ac47f7907711b63f6c15e87bd1262223c4a882d105de18dc2dc8d1d11dd236e0f18b87170a250c94482c724ad22ee35889631822348492b83051669026604c896283bb05ac0ee48ad8e9e1d447f586b120ee348468a8a428ecb1d3c3a88feb0d6241dc6908b228843348468a8a5083bb077400e88bb04d61d941948c8b0cea4afc65584208ecb123c1948765115a078c4cd92bf11fe12aa3b2c48f04d60ca446d8675257e32ac46e8feb251241dc0f187190ec92376247905c91b7123c19488db1fd64a2483b82d91da62f1246dc6af1a4234545b88037154922ee13581dd003a22ec46d899f257e1eea46dc48f0cfe147c13588db098a1c6425548db891e09ac5ba88c99c7a348245dc01d03ba0ca445d8e4d11924d2c4a848c9891e19fc04b874f1986260a45dc3291c9a147c1948813059649f238cc75125ce1c62409c48f06524a24357874f1a42330c5ab41dd902600740ee826b091e22ec4648feb20ee101492f899c91931e543a28912917709ac19481e3133a22b624792890e9e330c4c041dd85f615141358329091e22b455382c12512077416c8ed314bd0b0617d82c0915b123c13582ff24ae49743a88cc318d1226e092831d0f61204e00e88130f9e19fc135848f09561d3c3a88feb1fde41dc3a28903012e245a447cfeb251241dc4a9481384d617f42a2867f0a3e09ac24784ab0e331d3c3a88feb0d6241dc6908a53012e290a2fec2ff0fae495c35e8751091e497483b8cc3175d17862508812867b267c4c2833d122d0a6e8f585d30536223a210cb7305722f1a026c44500990f4e49b82b9128d06261e9818886d743dc2109136853717f430c404d8c0239f200ec36b0536013400e84af84d6313a1b5c29b009a2bc414d804d1fd230e214dc04d003a0dac14d801d009a12bc2f0429b809a007414d836b8e320dac33f80971bce05ac3578845955a3484490429b85360be400e804d095e09ac61e867f1b221af47f788df0c711fe6143867f012e379c0b586af168634844b845e184d6314495f88c88537013400e829b0bc228da38cc26b15e917863eb836ba6962b0214dc01d009a0a6c1358a870fae232214dc01d009a3fa453e87d7050f4d2c5cb404d85360a1c1b5804d079e0074633854511b90dae00e829b03e20a1c135867f06d50a6e02683cf0bc22bec2f0804d003a0a6c1e7826b15fd0a6e00e85e1009a0f3c1e9828715fa28e4571844502d60a6a2f0c04d079e00742f0826b18d2178402683cf050e007463383cf0c820f5c46e4641891a42322f0c04d003a12bc1e783d304d6307c54884450e3112be191801d0cfe16721b5c5a7032e22ba14dc67f04d61f5c14d85a50b4e22bc2b987e906d64c0486b429b92ca2e241eb85e081cb0a6c3a280e485374d2c5d640e5a6962962026c01d050e) (ReplayFast.packedGroup 6 0x26400e825d0bc22c0c3c187390bc6121402285d324811d8640684a70ec244f439ccc9d0ea23fbc3c185e30e7201144d5874514411ce639c8a3a8ec3129c47383191f1e0bbc89e8a9a8bc3239c54c44a7894e1e0c64e85e30ea21ac42f0804511ee34544d544a78ec2129c406c7070dfe32723e7cfdd01e623b23e1ca3b160a151449344a791ce2a2212ac29d0132007412a84a70f861e0c2f58c9d0ea2449435889e5080a174c37347c3a24a1f92398ccc318b5129e12a829d003a1fe4892882f143d095614e8099003a095425387e50f0617ac0d58730894f0a7404c8255003a1fe425380b718fe32743a88fef0f06178c3e14255853a026400e82548e6332743a886b10f0617ac3a6895113ce1cc437385d917691d367f782ef229218e42dc85370e9a4c8447742558ff209523e1c30505de452431c85b90a6e45ec386821710f20b4c10c806721b509563e187cf101a0aec5dd8ac713c2252c0f1887104aa40023e7c7610f9d203615d84b913c11f5625c8a208f9f0aec5d347c38f861f1c253c4a70c811f1e08684b913791f0e64e8751094e12e418c8f951441129e7f786b104ba0c14253818f050209fc2dc80f322923f744c844a7860a288440688f6853b026400e84a70ff20a722cec6710632167214ec2bd16ca32743a887590d621a643e18ac31496239c14e8ab28f8720e449d8d1523f2292c43e8b5a8a7316e430c44a7813200743fc84a7079e0af45a844a7891a129c256930b0a061d447f782bd10962d9c17782bb0c7214e431b43a187423992398c73107be03f41fa4765a57a2d7a2f0ca3b1a2a249a04cc0990bc21d943dec16b181d1eee7578b7e8ecb1d9404c801d0ff230023b2c16b0bc11ce63a28b048e3341dc56346238e8a2a622f0c0990bc2188c60746e7831e22cc6bc82848c4700744ce848f09561d443588d211a2a188c5b98037154d188e64081671621178604c801d094a17840b94615966229bc18286a324ae30322f0c7f90af208cc2f045fd8f1612aa2f0cb03091a12ac97a92c70ea2047c2f186b11e961f1a2bcd34b1771131663f898f0a8a2a6213bca890e8a317204cc01d013209dc0b591c30af212ac3a88fef02d613143fc8a730e8a0a7460844c582d604342628c95095214dc31c82bf198d15e60b591c302d615e4535816b053a300c1e4c3c91fe515e608683d796fe049431183c9879e2faa13bc099003a05ac13b433d97e21d14533427790561fe413b42c180f2037a13bcad707922faa04cc01d04ee02643ea801d0f9e0b043dd87f906790b063e783291c9a1f0a04cc3d7058215e4647874f0ea23fac3588ea7013115e68e1878d14d50b0626282c1191e1d3c3a887bd0dce22ea160d1c3180a300c1608feb0dce45e45bf43d78cfe147c24785fd07ae1c6464743d787ae15e4353861487af123c28f83d70d4e22b425543d7891e19fc28f85e1115a12b41eb881e8bc3123c28f86310e720b2c66185e10a8a2a222fec48f0a3e078c3eb84c50bfa17843b28c8e8bc3204c6414277803a178413b486792a23fcc48147c39322264c4be890f091a1f0a3ddc6a70ff21eea3eac9630ff2256a13bc7d50ff209da3eac993124e0f244be45e1803a17823bec671129d170e2f485c28bc3123c2f087d510561a9c3be861490572b7c0b38c048fab1fe43ea84ab0e9e1d447f586b122f2348468a8b1d224a296a3eac4a50d4e05ca2f0c48f0faa20ac2f0877d82ce1df22f0c48f177a1784641482b9056323c3a886b11a42331c0b3831315be1f0455d482b980a1f5c2bc47d58faa1fe6647874f1fd63a9a3eac7f90fa9207e3d3855b20711f56255874f1fd641dc56384ab0e9e3f9c7e88feb0fa91fe639c84aa87af1ac41eb84208e731d3c3a886b11a42345439c8c0314d6150c59647398cfe025a362c16715bd1a9e193867913d918569a58bbc8bc341dc7f582c08af3320c2a28a9c850f122c62f4277925e059e1908cc680eb1c04362921c809b18541718074803b1a9c2f08167003a01344248629109209da026c1670bc21a9c00e804d0c5209de08588e2809b059c35385e104ee013489e8796809b09dc0b386a7062e207c3fc8167009a1a9c39c85e1081e12343cb9213050e20ac2558f7f121201643a882bb0aea15e47f7886714ae4cd441ac5a9021f043c9474797857a20d213bc01d0bc209dc085c601065a051c183817f04ba47ac83f889f2222060c09684d52432042c00f828103d209e213bc1670d4e007411982bd169908ce3c58c9c809b00742f0804d0466212470c858b0acd013600e81e30bc202dc353804d02ce09dc110879684ef225c0f180b7094a1a0c3cb81e306160fe40038147065a180400282e5079609dc30c489783c602dc0868797857a0aec58c900113b91a9e00e8167009a178424786a72372276a353cbe30c022124086829d17ce29945f2832505f21e5c3538bdc8f2f114496f879716511a9e300848f0dfa1d3c3ca84ad0c721a9c29b85a1069249942364891a6962de2346c48f062e12ac34692de8ff30aec5d14797823e41fa2f0c04d1d9d12be33a8d68809b01340b384af091a0074026816720ba0ca47f5928920ee0b647698b9e809b05ac00e85e102ce1fe44bc851f169a34843578feb0f2e123c83b8ba3009a30541e88c3c8ff31e5c0b387f9111f0c9480791e48f2f05ac00e81670cfe)) (q (ReplayFast.packedGroup 6 0x348407d86af268e025c41d427fa1a61da43ab880e82bf1fbc0af4277891e226a094c1290bd63ffa12ac5eb09d508862d285a70fba154c15586190b8a10a4936414f8ba6202c2a985470556186209cd2bd22521c8204cc6c30f56488a000c01d0132000409c8221029e0cf400e8099000204e4110868b029e0b0c3a88fef0c4631fc1e2865f1a0217142e787af21a615e20a7c2550e021c0c3838feb1fde1bfc42c8c8f04ee324c1b0814f04fd09563458255078a053c2c48fa105762eea1e2c2bd04b6488452588e71565096e54d88e71609095624782bb04aa1ee42c483cf1f423fcc52d42558576123c12d827e844304e40008099003a095411084852442108c34582c30e9e0af47f58ab31b222d4219ec7010e0e3fac37f93250587123c39842218d1602dc185848f0e621d3c3a88feb1fde0b0c58185672012162c29b92b50f6a18ac19785fb11b6034c11042c3891e1cc43a78feb0fbd095609c80010132007407282550d160af415d8ab30f8e09fa12ac167057a039441b848f04aa096c15d827e84b7199c2fd86190b721a448a442558faa2d9a110d05f08aa078c18580b707f203440af803d0e7a007a0cfc5850305066e33385a68273337400040e58cce16244148fa12111000604c8139000248840728ece827303940008139013218ac00e8ecf060e066c24484ab0ea23fbc110832f04ba203c2fd87691826019c8638133244e01140e385910e8a3e84537419b94d6300c24787450f2a30047f590771c522dfa072c0011a860262000c09902720004072819b033e007432f8d01235e173c2b5852b21a604d4663812706263cec3088656833f066c0728139000205ac0cf4221a69627aa0cfc48904b5066e072800102d602640cd848909561d3c7f58361029e095415c87528337039409c800102d6122425587511fde026419e83cf13fa059c7d0858911ae071a072c139000205ac04c801d14d603946018c01090a0c3c33084611a0240842768beb091e0f3c66187bb0e9e211c7f58d9115ad039624783c8800312940b98139013232bc00e809901ca066c2448167198e12ac3a886b11fde0884495874f1fd6349c06282c326961c7c4c08391079e1bec3af866b0ada17ec8698d25259a15cc6098571033e0f142088f7d0002202479042218842348435d8ccc8337131433284c50606123c7ab822081cb066c657848909561d447f783cb115a03941e7934b10cd0f2e33784a507fe17ec7d08d250a261a6c2c081c598263b5c229861f0c32113c8d6807f03b5066e247819b09561d3c4568feb1002252a0cdccaf091e19bc2fd869b0f8612ac3a787511fd61ac40cd4139827207142f08615003a02dc0a3809907ae300491083cb03c60cc421e85672002381c2688dfc87af0f5c2f383cba6960f2a30ac1c50bc23b3a2f3c62b06623c240f18305140e457406882cd014e1bc470a45e181320cac182833b0cd6026213fcac7174e0f3c44c41c58272026400e81c507ae09fc2f0934b170517860f1848909561d3c7f585e1140d0f2e0b38abc84ff1d4c24484ab0e9e3fac15c825593662af20e5c5570b4d071609c81c504aa026465780990396122425587510d621d3c7f58cc72696349c15f80c5116a02540ab840484ab0074247816b044312ac3a787511fd61ac483b879a83970bfc41941c58272007404c81c5194e059c3b741c582d6179c247874f0ea23fac35887190337364412a4139813218ac2528139033600dc002814702e5066e09c81cb050e0264197862b060a09740a382e503ca066c407876904fe3b5c0e287ee83370a1c05b832f0c560c1412e814705ca0794819819b0c0e436c8288ed7038a144c3f78e5d0cb9072e3b08ece838f059c56e41398272071c0b581cb091212ac3a78feb0bc2236a0e5c01d165a04341108c03079611445fa41c78272026400e8761038e122425587510e9e3fac0e585e1818a349a0e5c6b103c607c4503872d0c2a24ca0e3c1c70d621d045f54139813200742f0816b0dce02dc2fd830b065e1d347d086670b0a160409c845302be046466381cb218e1d72373c16b0dcd17862f08761091212ac3a886b10ea6059c690891c8ec3129c04c45e1813200742f0475382ce2aaa3a6c16715b51b9e56b848f0dce205c3a74739819a2faa396cd2112bd17862f0848f0dcf330c2538bea8bc31d4435881c7094f0bfc681425592fa34845a841c792b63484596418983d218ca04cc255013200740c4868b0bc106260e382550132007425386e70d16097418b8a23199217bc08f818918551b9e373868b153a2c1c3a98c83227a3202253c01d0132095434584a68dcf1a2c15e8b6914460a1e05b818f20021e940f287ef00ee06e48bf41c7803a026412a81c70d16264c54e82870f19071e0e388570bc21224472872d09561d4435882bb0ba61b9c4f4472d89561d4415d874d1791178615d8bbc838f1784396848904ba0a2c0f881c7136212ac3a886b10f9d071e25587511fde09a40f881c709561d4435883051fba03cc13f818f11891cb634689928bc31784345c48909561d3c320cfeb264917865b489931a421ac43a8885918bd129e15e8b6884ab1fe412a429d8d161cb212ac255053a026400e84a70fca17842468781057644f45dd8ff3079e2e9a2f0c7810576252c68a86b10c81129e14e8099003a129c3b0880d053a) (ReplayFast.packedGroup 6 0x19d44a785e6840b002c089417b82f61df4063417b8716301a063c17b0442031c101c4810ab24c5a0a8c3250c4e077c2be80cd0dba0a5c11b414f9fd613f43f68d930372031405a8fe3003d04e699f8172818f088409c80c7044205ec536814f0bb5031e110813902f608840a780c704062f82063c34102f619c41108309018e0814147815105762fda0a8c09b05ee081407e81510d5e1cdc094817b0ce2088440585530a8e174c46c82bb17fd04a62498128851f0d04102817b044244f415d895c840b189c0bd86710442202c29b8309018e44f40a78b81176225348fd82050d722b245d484970b1647ac379828e868305ec33882210612031c1a0913d189631c44cc809b05ee03f40a886af1fd60d040a78bc30b1b0b6c83b436186c2302a2afc3092171118624086710ab218fc2e290a5058e49dc230850923fe060a29ac0d123910c0e42980b484430884181858d14990c0e0bd855f267e0c0c95e85eb195e184449e8b6f0a6a172a30ad1132471184615c830382f6157c99f8221173a0c0c33c85eb129a3454357924f1fd62b246c88ba88bd705ac2afc221114a088415e855e844305ec35382208ad725d44bf83cd12d108862b5822113e1178612789be8ad7088415e89d087470c947f58fe71b2648e4062811f236a44141d1422182f619c411043619fd22fb20bdc5e1190e2a7c0bd8c070c2215ac2f585e1190e05ec6038a9f04ba0d84636825d064e05ac4ca8e2d1da61aba2b5c5e1190e2a7c0bd8c070ad618465df816b132a45e435e86b11c5a4af463645eb82f6301c2f3cb6b0cea0c0c7ab82b9177d15ae2f08c8724e615aa2f0c17b195e301a2e7c3291c99172e7168d15187d167609390d68b1b0ae452e455f85722e020bdc5cb0b1a321c2af817b189212042e7838a8b1b05ec62481c30abf2a7c584859d062a1d547278b0883d707ac80d41e18ba6097415581e0890b126c93c426f8382060a0e1c3310cbe49dc1378645059212143d781c30305121632f85c520cd09be268858d1081080e15d8b9c830b157c3f8417b830a2a7c4ca8d150d5e3fac1998317135231e41018c8702f645e491c8bbf023e18048d48a24840722142e541858b960c5c1378c87061e121454f838b0ba64c5c12e85cf0a6e0a0458481850b3a077c473870504050e2e15e8b6a84df0c3c1ce865f244209bc8d78d0116d631b40fa838b0b7203fc3658c788bb70aec52e45cf84ba174c20092408b970aec5df43a3865a0e8a15ad12f056916761278a9e8b230b440cec2d904c206722c5cbb1176e0f7c4088ba8829f19c40a7456b96123fa463044fd85b21a1a0bdca9f09fa26520bcc17902f61bd227ecb0909fa301a2b3c71d22c913ee24891aa852f0a5c35a44c58cce466223ec1351e65114e19681b305564a4a21ec49b0c4e20c4677442388e6103204cc0991b81108617d84fa87af0c6435786b1099e3eda1e9c3d306dd05f6127817c87a70b5c1e7c51121ee091a1e5c00b01a90f260a3830b0f650f162fc87fa867b047c25f41c58bf6129c86985850b12160469281c507fd0cde0ed807f089d0afe19b82c3057e0004647874f1fd622440938fda866f0b0c15f8001003a0cf2161c2771a86025a13bc277057e00041e282bf003a04d404b8001094a197c161812702e64af408b8f01066e0f4a13bc277057e00041e2c16b0f2e2242161cb9b05722d1a13bc2bf0002007413b8c8f0ea21ac49a5887284ef31145cd897304ee2d1a031c4c900c50afe16183c9057e025c000801d101e047c1e58cd317bd0b0e15f8e29012d0afe00e8001057e0f14161816b0797323c3a78feb07ad0f1604b8001003a0f241e28c8f0e9e3fac2fd86670d360f3a1e2c3c517bd0f260b582be866f03ec07e8b44857f0f2425282bf02e6025c3328de6857f0f2404b8001057e24dc15e8957060619947ab40638b0a018a15fc001003a0afc19b8c8f0e9e1d447f586b11a420f2a19bc68d17bd0afe1e48097065e18ac000801d0cca0c0c2118421191e1d3c3a88feb0d62348466381671a4e0afc42280c523f22d1419b847d08ca1c5c8ce85cb0bb61a8c3b581f51c051086247842088471a9c1e4442191922d1a208c04514150f261e48ece87af4c945f143cfa64a059c56843cba64a2ca21e4c01d0002025c1e483cb04ba0bf46478751079e336c4bb866f249e059c49043cf989a19bc927816715e50f2e00e8001012e0f2464787510d621d3c7f581671a4e21140628cb9079634845a543cb92ee19bc8c843c9988a25cc24788c9168e0bf412e830199b6423204bc0010602025c627433d867a2f7a1b0c47d0bbe4902180c0970ff2000400e8c4285872d1c15e82c2812f00740008301188e323c3a78feb012e4c945f3409782d6025a180c097060216741b043018002007418083c90d16311a1e4c301000200743fc8319091a311417782bb173612ac7c7874f24be2bb21e2c2bd168d0c0600083c517ce19fc04b8301003a00046238167249e2bd21e2c09706c3000400e87f9058705ac5ef4097803a000404b868d058625ca19ec2bb1735025e04b8001191e0b0c3a787511fd61ac4690833d191e1d3c7f58ea702ce2f9c28f8af4867b3a9c5a642c38ff225e204bc01d091e0004623897317be00740008097188a1a9c9a58b9a812f19fc04b8b471bce0bf46558b9b05a23c144004097864a))) (q (q (ReplayFast.packedGroup 6 0x672306c9911b8225420c2c4c9099606122f3c25d0c66001c14045dd82fe175c2e484d50872068423690de8bb738f40aa43839c6e0e0c70845758cd615d22e6c37d1f5d16fe22b916c8b77444426a458583b2074c03f910e832701ec0c9457b85b20b2c91f44179e6a105c7d3457787a63e9a2bac2fd249d157e1848559241217742e6846d0b4114960f183050de10e0e26684c90c190c066b08e76803b0074146c167021d09f618389cc83cf120c1ef86c70172161200ec1e70706007415f827d0f81007608781e7003a0e0c190848f03ca0bf433d828d0cfe32ac168830125be047c641934b12121a7c5dd428d821e079c00e838303ca149433d832105fa243c4c8899303be189417c86311296200409286bd051a4362292c16b03cd00061ce80008707043c00e832123ca033462d433f933a3fa44c0401d821e079c0b5833f0cf6007433f85d9087e188200ec01d267e0c848f280cd091e12ac3a8874f2696157c29283831749157e24784ab0ea21ac43a7934b0a4a0e0c66a89488a4b2eb42928c6a8987059483b811f09862f1219fc33f021d13f624784ab0ea21ac49a58bb514c238b44a8433f82d609ac19f8321091e479425580cd0e9e1d44426838385fa0c9c12e8ed319b6261219fc33f019a319c257801c867f0c848f242eb81e6154a0f3c1e7057d096e3b6836c83cf0bac08781e70706096c177832123ca4b7c7c780cd023e317c407934b174d096e1018c5d04063fa46c88c831fd6199c380825b0aba02ec13e8889111a411c19f438386421ce48f24299853208da0a8cfd10f4e1ea43d586e50d8605420f3cecf05d6079c27e8203021e00b41c144cf899e31520f3d21303cd133e7f48c768707123c8dd84ab019a1d3c3ac869911ce2a4454784cf1aa100b68f586670bf20e0c01685811c22060a27ec2eb021e13f4101855f07ca10fc23d8321091e479425580cd0ea225642108bf08abf0c8424784ab23ca1d4406686b10c76256227ec10f09fa484c29d820303ce0c8424791e509564b7c066874f0ea222045f98a6717e23f9c7f786270f0a4d2c09081df05f24cd42bd85770dea16fc2dd829c8a772fa47f48bfc84fb0b4c1638fd883cf02e418389cd0aba3f6444485df042a079c222827d0452187227ed1eb0cce0e0c0d085a684db0c2413642eb821e13f460082bf05d631fc177831526964b7c7c78bb9023e203c64042eb862a0c242e9848110be23cc32386431532320412781df05d6239c31387010e061bd437082570abd13f600e810f09fa14ec395868d130114ee08784fd0a7615d4177831523764b7c7c780cd023e31a440786288aeb1cac633453b821e217c29d91bb049e3a7229dd1bb21a203341758a8c89fb0c8409b8bee84ef24b495e892483cb4cfc15f410f83ca043c2528ab70cfe09dc55987f926962aec0e28aa884ef043c0f28277156e4cfc55c848f02d6246421b85eb156107960878aab03ca043c13b868d12322afc55c8317198e2acc15d8aa9058621ac55d42c3894213120f2cab7021f043c2ba853b0586080c0b581e5091e19fc17e84ab26961d4427e891b0b97336c1688caa83cb123c58981e520b915d6087867b0a770b0c2578d4302d62c3c24784ab0ede13f63a8874f05fa0c9c12e84f51da624ba0f2cfeb10021494566414f8cca1e52087c2bf0cc2043c0a7868d0576246c71485db125d053e24782bf04062b7448e8675086e38a456a8adf08f61fe42f38ad6821f0afc1838a0d0cf2043c8dd80c5029e02dc6ec81e5020a177c0de80de829f123c15f8203141a12ac3a88fef060e19e408791bb018a120c05f839d09fa09740a792b5229214dc2dc870d050202e41da80df09ee0d5c1cb81bc829f1d3c18b80bf060e2c4c4e689c3020a053a27ec48f09561d447f7934b062e331c56785cb159a208c51987831efe4ad48a4850307c314ec41a410f8406123c1ce882715ba2b7c33a8ad50c4a0c943fc828b095624247bf91e50e9e1d4428184fd1fde2b4c1e085751fb23c0c51a92d507c24cd408780588cf338a433a83170cce331c9a58ac70bf20e0c016858111a6186233ad34b1579198676782bf0cc20c1c4e68105017e123c255874f26962b2c58889c10ccb0c940a74661891e12ac3a78feb0ede203c08f8fdb15b5197617b8eac895f1204257464583a600cc965463f888a22a231dcbf119aa2fa2311c723095518462be8bee8bd711ec2f3c1232119177e887801a8bb70c64101886b1259172e15d8ac489171234245898483cb07947f1458b8bea49922c2c38f0769154e2ec92248a9f15742d3454783660cb42fd92cd23520ab406880d301da00cc00f4297864203347e8857d0f521eac37286c3046e0a5c1e5c32122890e2e33385fb1f4218642c085850b8d0d0633385890b490a6e29b8f24852f069c8b8413ba0aa0d3434e4061801e002c09d402f80c2412c0174255807e0d52110c00d079506f603e8079003d05ee78c81431d2d04a607390a8818f04a439d92228167031c059822102f60a5c3a181bd224a0a6c69f8cab06262efc5148a1904aa28720dec30d031e0cec16981bd20010a5e33a80b2837b03740ed40b3844245640bd80c70ba61e6468e88b304be02dc0598115037a1d0a147c50f030506f691b85df0c763474053826100ee153c0de917e8443031c0bd882f224a28920bdc0c702f6) (ReplayFast.packedGroup 6 0xa346c886bd1fde0bc412c8b7d11be1f4a13bc2b91709032e15c8a54800300046018bdf0a9e29ac065895b1a421abc7f582768197189456b80b9064209dc35e8fef05e209645bf84c50196411c5fa85370fa5058617d8625024e0f7c07e91f9268e1abc7f5873709f6058469344898a8e23ea101c75109121ac41018b2a89b30b2499844af8b4e169432285132416191495181a5001640c2244c74f0ea23fac3588d9109b224721dfc01d081e06ac18789cd074a046486391af0a9a340427685090b8a434c0ff82b08357210c0d5428d85722af2100c0bb0aca0c348044031838e00c41a0828c8063071c01b848909561d3c7f5803102d61a2c7538b348063071c24483bf09561d447f786b10e9e3fac01b82bf081e1a2c3fc8b35128219fc6888ccd1a4e153c04a80c514a6037c1008030877f0efc0e38037057e2afc25745dd8ab21efc20586d2877f071c01b83bf03ca12be3fc8b74877f071c01b83bf0ff22cd21dfc1c7006e1a343fc8940806333f401841c7838e0bd424484ab0ea23fbc31c85370336071c17a8df704d20afc24484ab0ea23fbc31c8537095e02e40b587f90bba087415e8bfd14e60d0c1df82728bbb0af436242738ec609ca257c1c705ea122425587511fde18e429b84af0b1319fc2d344af8f461fe42d541c78b12176c257816b06820af40e344af881e16242ed8269057e12943d18127057a25843378341038a153c496813512a2183448a83211b0212ba2edc461057d162615f85db02d62afc3fc85888bb71e8c15f82bd0bb607943fc899e8bb725842ac85d38ce2169a2d5c2bd12c5162615e8c108b0b0af45fe43e3857a250a065c6671f4213142fd80630b02411c2e38f3f0341032610e81b319fa074a004c0090782032c06486fb0d1e104c2d583e289e70cb48d1436b888a0daa268c49909e5114e2668452890b123c242406389a2018a2bfc10f15690076134801c8af340244604575862a3e3a2afc83d022d02f60a480bc8a4b1d8c001410385e6040c28145218a423acc0fe8ea88a433dcc3528f9a8a07123c2ed44f589ea2fe227ed25f0f2913d627a8c0c872714a42bf83930ef113d63b98c8e89b3043c92c8ad4895b0c943138d77095a21dc3a78751078220c421044c38d5e1ac41e4910c895f096495444a98d5e1e5432d43e195be2f641608bf287933fac7f38714877f2f641e88bf28663093c3a54309925e2614160896e85d7272c56d42c1864203341e8887684ef205456b4203a4b22fa20f4ca4f14de0adc52f41e784ee2472030c061265e40ec061419d8cb213d2095cc0302562e120c4c48f09561e2c24784ab10de10120b0c161077e10620c2cce324721fd42f188a082430c5c19a40ad8296062201bc0ad006e18ac134801d06623c2415f818507920c140f180bb0c52149410b88a7033a007a01bc2bf015a0c14134801d03c63f642528269003a02b401b82bf02e636f405682bf04d2007418281e30176085c2a888a72002129401b885f0d06061424184d90242188446c844e830b09a400e80ad094a00dc0b940ad815a0afa0bacf7f121247947b692de824318a413e80b90fde034c16040ad830a09a400e848f02421a3418b81e70c4a0bbc255934b2376331c96f8751018a047c7f78521256a452429b817503d2283413e80ad0fde1b34101826d8b12199c2cf420393d206d42c241e983d209748c98cc911f907a64a98849129505d627387831efe140c2d4852702e9079e090868d030a09a400e81e703d209f434681e9062e4d2c8dd8cc725be031408f80ad0fde080c3668bc910922eea0f4c2bb040625448c9899e83cf09a400e81850242079c13e831726961e0c8dd92df1efe178c062811f0ae602b43f784c30406091c0da89e683cf0c5c346934b0f064b7c2f1811f20fe25449a0820309f9048624782eb030a09a400e826d269612ac3a787510e6e04841848a0d04fa07a48c98589141a3fbc52a8b7d05f2386431c8b7f0a6e079a0f4c307028e2e1c5fe810b0bba0cb42f38c0503d2049c3f78d2b037e178c8284121891e09b425587511fde1d3c7f5934b05d60e74134801d064a1fe47bf89092472364c2f18503023e048406284a9141a09f405687ef098629544308b7d05f24cd41f080588953178c134907f0abd09b61758185095e15d41368e29095115d61018c10895f4d2c257455f9fde1ac452a8943053a34440fb8ccc895f0bac0c2830904fa041405f832504d2007496f91e51212047c06285e3015a007c25784c3865a06fc43144af8abe2e12240c1a10b3d0c261758ece853b140c7f787910b523fbc31282fb199a1e4429086f509ce149c14e42eb830a09a428f801c830b0afc0c2827d020a02fc1838147029a09a400e934b080a0cb412e911109aa179c14081e9003e06fc8c3876920a2047c2f182ab21b2065451641e1a69610120c2c4a502e609a400e857505fa06140f082eb061226746408c8f26961d4427a8bc686131fe44c786550af10bae63f87f919150786134801d0aea061424781e11916267421b85eb18e907860c2832503c20bac9a592df11561012175c48f0caa17ac247843726962eca0f0c48f13362a9426186bd0d6238b498c82eb18e5061615f8481030a09a400e83090ba6191c2a681e1095e4d2c0d544af895e3b3a31dc135021118a60f480d1072e02a4049419d81a6)) (q (ReplayFast.packedGroup 6 0x5d601b80c901960074000831723764b7c0ba80c5023e49bc4eb4175819600dc0008856812f000404b8abf020f032401b8139019605340c4801c8197032c0b580c9006e05d45998001166a123404b80b9003a12ac3a78feb1fce041c86a8059166214dc0188343165a411c1f286fd03cd041e0b58001012e120c08381aa819705ac064803702ea2ccc0008b35012e02e400e80cb148a435402c85371656223c13940cb82d6000404b848301960cb40d54175806e05ac0648001012e2afc59841638bfa0072064c2bd02d6000404b816302ea0bd4064848d095601643a787510a6e3fac7f38fef0c6e16e40e180b900620d0c82a9047069a119c1ca81e503cf007440092390fea338c5bf811f21ee485a0f2c01d05563cfc13787f4838705d417a80c900b214dc24684ab0e9e0074000809702c60874228803714d202e467e8be9079214920bac163038605d413b41c3819212340e184ab0e9e0074064848d074627d20e1c16302eb000455f809682c7058c0b3c2b91705058e0648325003a05d40d989f2819305ac0b18037003a000404b934b13ee03245c3416380021ef209bc32d02c5032e1fc80070195043e225861c803b0074087816705ea09c400e813702ce07941928cc7021e070c493892b03ce0af448e41e7857e10fc491867f0686247c1e88fc083870afc00e813702ce079405c81c307ca043c17a848f087e01642558537074a1d3a0e1c16b003a04dc1928cc7038507960878451091e2bdc2618d2103ca24920b3c01d021e0e5c101801d02ce0fc408782bd03cd080e00e8167021e0af415f816b15ba0b1456d41e582d60af456a4167821e059c49682bd123a07944954167891e05ac08782bf09560af43a781671fd62afc17541c3821e0af456b4137803a043c00081c316260bd409b8271125d070e00e8001026e24bc3468adf03ca2c4209bc01d0002043c0b582bd15bd00762478321026e080c00e82fb0386140c7bf84ab26964b1c8f280f50e9e1d44117829c8387007410f8136803b080c7f48137003a0a3416081c312720bd4184857512b10c263fc8fe912fa10fc190867f1efe47941158f9e8387007409b82031fd205ac0e182bf0172007409b820305820bd41878308874b411c677430f864210fc96392df00b2178c08f8537237a4152184c16b0ff23fa42ba8bea85833fa4160893908a225ea160cfe902d60b040e1c1c316550b060008451057a14ea146c2031fd200745aa81370406000417a833f1fd205ac2ba8bee840704dc00e82bf0002080c187828d043f0bec1384203857e0004101821f06860c2210fc01d057e000410f82bd051b2d641a182c11681087e0b582bf00020d0c1f04203803a04dc000821f08a2080c4c5421f8642000410f420382d600042288584827300045b94137803a0afc09c81371fd20e941019341072e2d5a101c28d027204dc1d28fe9003a000410181e5099e040c5ab42038d1a123c10184aa874b00747f48b55072f0bcc138c0fb0a0504de09c801d00020e9409b827116ea34843578feb1b2231aa138c031003a09c41df413780020e5c15f933f0d1a04da1d2c001074a322c000868d257a303a1dfc00116d20af495e8c04874b0074187c70b061d0e5e5ba810318ed0c3e0008c5702062d6209cc28d061e3fa41cb8983057e129409c4397851a000419f430f851a007415f8001133e2504187933f0b550c3e000899c851b0a347f4801d057e0c3c1cb8abf110d0e5e7f482bf02d62afc5f8430f9fd200742f6816b0c2235ea162c0b90bb90a360b58321003a000409b82bd043f47940668b58826f0c84000813717e5070e177857482cf043c56e845115a9000601b8167068200020d5d34b16290006000810f038606ac0b38031057e0004333854f043e0aec14682c314860cc458d428d94960cc45a8421f96ce0aec1618b22838f21d421941c38642000414691e5019a2caa0d5c5db02cf00dc00081ab134a00040b3854713a506ae000828d1661059e00e8001021e06ac18a848f03861a345b8862505de059c15d8b65080a17e419784ab1f4646ec96f86ff043e047c50282c4838700740d58001021e070c527873f16a9070e67f82be83570004146801d16610666822843f072a44c428890e08003122415e800081970c2c20f81e30e7a157a008c32f0fa1000615f8001019617e425081470c560f94822843f085e0e541cb888b0022066428892eb1399032e00082bf051a06ac42484610cce0b0c125854f0626032a0d5c28d035611445fc41ab851a30340008269051a22140d5400183860e94187828d038e199c1a08000861f0a34600828d0e9a4d2c5c1854713e5070e14681c3091e12ac3a88fef061e46045fa803117f10c3e601803109e9070e15f828d0cbe0c3c83781c3077e3002083c41f020e236a244cecf051b32bc01b84890aca1534135848f0cd605ac146893f16ca331c21b831d16be2c8486985fb0baa18622b2c28d091200dc5b84489891e12ac146816b04d615343a787511fd61ac4690898f1b821224202454d803a1534087828d04d6059c5b2454d82d615342b2828d04d6263a2b2c26b1a421abc7f5854d051a1f8a2a6c28d02d61e8c0b3892a851b05ac0f2826b006e19bc252848f057e00c40e283410a9e12bc4e7828d11ed13ee358881c851b288444d89e08197165c06582770c4a) (q (ReplayFast.packedGroup 6 0xc5c24a89a90d7a1b0c3588fef0f56173c5b985c5149e34545a584b716aa117c0be808716e2174432e91508b9f10dc24f84b68b8b17dc5b89183250a45222dec171086d000600092868ad700042b545ab80021782059c0010165165e0008e3e8b0b0004953457780024562259c001096515d60008bb68acb000458543d580020f522afc0011909155e00089968a9b000461b43db80020f6a1ecc00107b1151e0008ac88a7700044a6451d80022c7a28ac0011739140e0008b8e89f700045c044f580022f02267c0011785130e0008bb0895b00045fb44ab800231ba254c001131912960008bfe8927000463c4491800231ea247c00118f912360008c08891700045f0448980022f4a23cc001180d11860008a4c88bb00045a4445b80022d72228c00116c5112e0008b2e886f00045b5442f80022db220ec00116dd104e0008a5c87f3000455043e380022a2a1f0c00114d90f5e0008a9e87a3000454943c7800228721e0c00113a10efe00089be874b00044d643a38002278a1cbc00113e10e4e0008a2686eb000448843618002257219ec00113310c3e0008968861300044ba42f7800224f2179c001130d0bb60008a2885d7000447c42e98002282216ec00114490b1600089fe8583000463142bf8002318214ec00112fd0a360008ba884ef00045f6427380022842138c00115dd09be0008928849b0004580423380022c22117c00115f1087e0008ad8840700046244201800226520f3c00118d907960008bbe83c300045a941c7800230b20e1c001181506ae0008c86832300046254189800232220c2c001161905e60008aa282eb00046174163800230620aac001167504e60008ae4826f0c9424d86770f4e1af467181650bc60cf2095c00116d6127449f8b310ce619a42218b7116e604ac5af847307ca33bc254412b927e0bb415d8cd516421abc1eb87f7156e06cc4e94123800205b45b5410389322d5202cc0590366076202cc0db05d1006e2ab8190800b0004604801b000a110c601400582062e1418e840f0256125400d800517ae26a435f869326be0162081c00517ae4d7c0008c09092a006c1d68c11024e214402cc001181210641ef844917f5006e6068001181201645f2837518220c9400d8c0317e212440028bd706ba05b44b089a9024e1afc34980c9083a2fec2f193450cfa140459940598036300c0028bd717e20d741e680590aee2b72080c609038d006e0008c0900362fec239850b181903e68ab8214803700040028bd7181212740b683f112c203f407c8023003603748a083ab10a642a478b8f11070239b200dc00517ae03e4011910f020214dc97183a900421b3c7518f071e1607e4606801b14e10406290821514e1001660680051806040c0808c10800b0004002850b1811040e000832517e21264604844d0cfa040c4d48bfb0d861eac0918add0b7a483a091c4470cfa08b43798650820f11b421c824882070004604810302da2582081c001020230440028c090206142c6014103800203f419281031811040600080050f923022002c00117e2302423a847908e62f944b08bfb000a300c0808c1105ba2b7407e8321020d00160008bf118120014608866d05ba2b746c886bd0d620004604847912c211042398bfb08aa115c841925923f20254599928d23d622242d285a70fba08a428a40058002302423c8961088211cc5fd845d08b6115422b8bf11fd233bc56e86af24b247e4599928d000a2e1409287f321ad041e0008c0908e62fec081c4eb049a1b2a07cc001181211d4239912908f225845f2837906a645049718035042a29c404d8ebd1cca0e0407c410187be124c31383250a3a204207cd1411d7103de23b886881eb18b4317818281970b1c7b740c989220f7c1ae8418812f00044b492831841021e24983190c4e01d42a28feb1fce48e46c98ce3207217a420986fb010e0f041c94059892a36441c8835d079a03341e3403780020d8456c40318002319200ec601214500263088ada800300dc04b8031057e03d4004834308f60074000843f02461e9c35e81848013007404b8001091a03d421b82fb00b2086c0048b4e8063025c000848d01ea10dc17d801d01ee00c402c821b16a20026261815500123442000c09701ea007415f80f70196032402c800114a6123c21b8b5916c20d0c5a083d109561d443588fef1a22333467e881a81eb007415f80f70196032499f809700b2086c0008b7514a2123c17b8b570c46130c0aa9333001303e407a800920b903de080848d012e0afc02c87f901ee10dc5b28b5f08f60d0c5aa8b3d07a210fc25640f78202123407b8097057e016400e8b710402293c17b8b55098647e43b2410180b204e207bc09700b21a345984097812e01640008941003a1234255934b0e9e497c49840c98176200a02cc0c9020e058c07b8101064a025c7bf934b0ae6254417a805903c214dc70e4101891e025c09b84aa81ef123c00e821b05e6040c28184ab020203dc3a78751001213ea0b1c01d0b9e032a09bc74f1fd620041f1410781920e5c04b80010572254a004cfe71fd6189c1928d93247240e467181790011032606482330039032e04b8ece81930e5c04b801d000203244c9848b09561d3c3008feb026e23f2064c001012e00c44ce40978196041c0ba886d019600dc064809702ea0aec24681631645) (ReplayFast.packedGroup 6 0x47c17583c11a421abc7f5923905da32e416e40c5909e342409940398362031419c8038818b0cb48aa403982e202cc0d8816b0072003c062810f042606cc0e8421382e202cc196816b0362090c06d81d903a30e4c17483a4836308ec10c410f8072003c05a8047065a1ffc087803501bd043e01c800f018a05c406d8241021e07441a7846d05b9043e0ec8d04818b05c40598573065a05ac01e81e3059a029c3ff90090422229c34285370b3641e430180c51fa60804308818880730cb40b5803d00720b6413282630226007c0ee862904861d6c41681c10426043c05388b8821f05c4059849103620204194810e83630e640d8432981660ca21ccc59b0ad9043e1fc80c92506043c1e8432987260ba6175854505d1084e0b880b3206a10a410981b101ba024c1cc8328892310bc23082f70a8a1172194c66b0cfe163a0d8c5cf07260e942a082e8807300e40b880b30ae60cb40b5803d055a0abc0d9823b023e15c4172862b065206c42dc82eb01f61952194d0d7083900f617e816b02e202cc2dd80f309221b24022803d047619742dc8654807b124436481bf0b761e247a5825d05fa0cb429a8875248e00f402383288923379c32d82a9092119760df825d050235242f3465b8b76379c12e82fd065a47a4073865b0c02183c3b88281048614cc27b82aa8cb709742dd922b0cb3180486345bb85fa379c12e885d05fa09741418f55065a1b240df91e10b7519561c986e305d51246248867f02e205ac33581ab0caa0802248cf4b02e202cc248866b031112462f1832519c61eac30086c31352124215ac32d056903fe08180fb01fd19462258323857213ea18ac315043e0c8c0e1431586320c540c2424b84960552323c2b90a75116e07e845a8c87112c1b084ad25061232311c2bd05761472308c4bd0839183615e841c8c0f0af428e45fd8572112a2f6c2bd085d17ae24e844301ed17a65e88955092a049c9a345e58f26284a130c30504c2172414045e18a620ed22eec37b1d2517361c085cc8bb7181c15645d5843e0aec2a345ad9382284c2be8a2c8a53002460744c7936e27bc7f489f68807100c0944411982643921e2c7d92335080e10183c502e22f8a1e2c41104060f1410184430892310c62081f383e64c92208cc39098e313c10185290b5a05b44bb80f7189a04dc20845ad84061274208cc43264a1b0c3d5849705763fa415e9183173e2bc408185e3082114a66208c39098e313c101816d12ee125c18c91fb0d5e3fac6c8907702ca3a9c5788b9f023e310c300907f0a030af408144e788e6216a263c203075a1f9a1e2c16d12ed03fe08180ff13110e7e059855e86eb0af42bf42d5816613d415d848c852709dc15d828c84970af4244419da5c621fa0b0c25d0e020674381408582c22a641eb84950526032416a8a6f062e049c992824b0d7a1b0c08186b11fde1eac8c791fb154a2a5431293471a2211cc2ec80f3081a0f7437b8787010a0f5c8c78aa5062e125440c83ad04ba2a9c1428d05212619343278791199a28f42f285e90a52139c1cf8fe9098d0b561eb86810526092c08182fd1bde0f5c149824b0206463c5528a99019205843408527152a1764310416195320f5c2248a9502c20324149c16d07ad058624a83d7029a092c081918f154a0584546424b8192092c221844915322a541fb85c1268a0af455283131c9a29ba125c0c904962a5492c86af1fd60a4c54c924b1d4e297c1d68aa685270a4c9418aa48527127407b424b819203ec13483751532092c553832509360a4c9a386f915490a4e08f8125097e180452f424b87ca127423986690bf20f141258293031a144416a85ad239a171a1bac375154e0eb415c8a5e86eb049c24a80c901f60c949a38aa5257a0af453740c9922614042ea890506ea110c2268449121e241c486890b024e032499245018baa24141ba85db121a11cc33e850b121e216c48b93250d861eac15e8ce31202178c28045db8bb6175448283750cfa142c22b8477122a177448b82c30e3517761ba849d19de0aec3ca89032292180492d45db8baa241418b8375121e4c9427586bd0bc63fbc33e85db231e0af448045db922a4b8492d8636819341a406445d582e20dd2194c32905fa09742dd82808b9f173c77f81431cf5173e0a0813f1ce112be2ed81e0859705c490082fd0596173c25780c5140e175415c85db819a15fa2eac0cd0a8d12be90082fd02e2173c0b584af057214ec1358d210932165c3bb86ae895f480417e866f02e2329c1e08341095d173e14682b903c105de0ca81768b8b13bc2d344138576104a0d1c1a31e9d170e16491e28b7b443c9a745a98466364415f44378be20fc62e486188257087c6c88276824703cc35b4103824624fc21b85bd16620c5c081812b16ca19cc5b883f116be149e24a81270f950fc621b81030b7a19cc5b8866916e6048c0958b65092a2cc418b893f10aa0fc409389a921ae1af43618fef0f5633343c891830a4e16a427385c28207048c49f85bd16620c5c21b81030b8a2d944d486bd0d6247ec2248b5e8b8b10dc2218103886e16f45988123127e17145af91fb0d5e3fac9928b65093a040c5b9923922f2047c59086010f89040e2de8b31024624fc2e28b5f23f61abc7f5932516ca1dfc590810320ed171621b85c50e662d922e2c43708e6048c49f85bd1662))))) (q (q (q (ReplayFast.packedGroup 6 0x40848b5922d265637b446891f5001a002c8bb80de843304fc0a08e6c84270b4c0f181ac83f7119c1f68605003d07ae1ae8052838f00e486983ff0eae34920bac6ad0b41058e36a81631d4a07ec75b416383f207f47ad4161918e06820afc5230429041e2eb85c9020d04ce1c6813282af17141ab41338266014a0aac6230ca104e6183815e812f11ec17d86b11fde10840ab8ccd08ce0a6a029c053012e04e4244816117b205545e8843b09cd04e60298097091205845ec83ad03d62f3c09c821902c62f5c3e6849917990556029809702c22f6424483ad03d6025c029816317ae0c740aa4161812e014c0ba8bd102c207ac18f816317ae05560aa8bd482eb014c04b848902ea11cc2858bd482eb025c0298bcf093605840f581390432058c3e68bd682c3025c029848902c20b545eb416380a6025c1224161812e014c192849b091204e410c8bd50cfa05545e8860108860994399811f0f962f3a0aac40f027208640298097091219f42f493450a4e03cc59382d9179d05360c7934c812f05c403381610d7a025c6f3814d03d5025e0b087a700ce011409c821902aa03ec0e380970dc60d8c0b181eb0b724a8429b859f0c320e2c2b985e302ea31643254163857205520b0c13904321ac40b08d2102a90586033813904320bf46f385cb035505360b19076827305b4029816b0911014e0b0814d0272014c619840f088619f415d93590c3d05be2a585810b4505861098138829b08b408e816f05de04e40b0849d045a0c6415d81eb0466086409b82bd088619f430082bf086633bc08f86af00ea48e48fc814d0d7a150c53c423382da04e20b7c161027208b40b6896d043204e424e84430cfa0afc3998cef08d630920b0c139045a05b433e81611852049c2ad90d682c3086409c822d02c20d8c29b880682c3086416185b9057607ac1168139046603cc3f080fd027e0a140b089fb21ae063c2b9816e85871b8c8a4813f01c508ce24d81390cfa0c6423984db0892117c21087a70d7a338c0b285e30c3616e409f86e2845b08cc618822d027108ce09c82bb03d6280415e810308020b345734139827205d411982bd02aa38a4022424b858601120b1c49902c504e615d81eb0666058c7f481390496100416241c78166071a16ac171048b04745ea422d857a04748c7810282df0914116808511ce2b9a029c17500a6086417482d51682339c0f5816f05762f6216ac2d505b90ba616a8bd905d20af45a042e99856014c10c8c2705aa2f64183823318660ba4079910f1ea90ba60ba867d062e049c20d85e30a721b2a16ac053043205bc0ba4053985605d416a8c35231e2d041748c2707ee16e402982dc85d305d48c78b41257a0b7615e8bd885ab05d416a817117b10b5616a8c2a85b311cc22482bf192d0b5616a8ccd0c821e5216ac1750a6e201c61942cd9fd205b410c829514ee058447342bf88ae4d42132c49d0f89047680c811d016509861cb82bd07810006000845b05ed0476338826108ee174c132863d023a187a132c6710c42098622684490ce2169c2ac92e284af14cc44941c18bfe161c0e0851a84670aec0f54219861e08640b88954843308644b782bb03d625947f482bd123e24d420088f084330c3c109c2bb075a07ae5c8850304322e3424e821316ee07ac221850b26b22e5422b87fb1106219210cc50302da25141098b77062e08645c98527171611cc0f5844910b62e5210cc50304262ddc8c782bd162d084e0b8850284030e4426841eb8a0607ac81c8573045a2e420f5c503057a2c5c8c78b930f4e1eac35886c3247204fc66881ea83ef0d549b58352829b05343f08cd1167d07ae0b6894483cf1f5c0d541e5831e09820e8d25920261f4a0e4c2ef05f20f820d5c04503560b5405984f503920ae421741c981660e4c17e80b309ea0c7433d833b02d606241698557093645e435e86c30d621eac05981c907f2368406e9000839302cc71684ab0bb248342d241ab816613d403382bb0009019e33f804580ce011415c81e480cf040c03382fd252e06ac0e8839f02d6080417d923903921af20e8c045024a07920e4c39f1fde18e43588d11008a079418e862519b6095c36e81f70a860f5a033c04503ca0aec23c404583d607440b981d108f20c5c67381e700ce124c99284eb1fd6178c38082dd050e01141eb88e70465019e03381ab021608cc7f482be80cf0c1c0a3825d065e3b1c30488cb04320abc28981b10a66019c0e4817791a605dc14041d1816607420f5c10303d605ac01c82011a421abc7f585a883d7040c15e847883a305ac100803904ba0bf42af8cdb0d7a16a20a2c3cf0da104ce97285cd0bba3a2201cc1710071043e12181eb048d00f617f9032807300f408780390bc617ec300813308a210748ef8ea6826705ac17582ed0e920f1a087c10f036605ac01c803d24e60cf420e80fb1a421acc3009061091e049c0a2806f03b1043e0d983fe818b11dc0594039818a05c401c91a505b9031633f8171016600e427981c1037e4694196816b007a326c32b833b05920b9c157811f0b4614dc0998481018a16e4087842f083a3dac91c410f8166043a099c13303a2043e1c982eb05da03ec16d8325268d00e6196816b007a00e419d817105920ab415781b30482043a0e8c2f708ba107430a8d1482670fe4064846102f240f419287b0821f) (ReplayFast.packedGroup 6 0x79c0b582d1194e1f5c28f85d9087e0534141859701e6069417540c78b4a14dc06382830c3203cc2f187e90b2e06740d2ccd10d5e3fac0b3d23902cd0676179841b0951031e2b985b903420bcc19e853b033a031c22284a883430bec31a87950f3e3fac34b8cd50b1a130a0cec309053a09bc2b5820082f70bec17c80c882cf123c968818482bb42f442d415982b2108a0adc5af051d0566287818682630b4c93080ca825b00d40fb409d88e60272095c1dd0ff9046e1bc83d4822b0de41ed411386f20d9a039c379215d014e039805282030f34029407180e2014a07fc37f00a5039e1be805281870dec02940b58702014a058c66b038d02ae333843681530cbc2ed401d865a0072053c4a1020102868a0819c813f135c2294091a31e02ca047c66b0389023615e82bb138d005600a8204809300b45dc82bb180100b6024802c8117112c13b84fb06c2126444d4089885e02cc15e848c80d73fac095402d805a1284135806b08960114262832280d700b4035828b0c4501ae016824b0c0d01862d583a4805b0124016804480970aec28a40498bf219a4221861e808319cc059403d8a760ae417b401981ce19640984017808213dc003806b0a323634012803d00321db406f804b06b2005c1038617016e082c05387d904c60abc97d8173097e0dda00bc04b0092001c0208d8d007a146401280df00321db467e801702d614f40f680c2802f006467e84f70082012c01e800706b2363428c802501be1db4035902507ca018400f80b1011a005c0b990bd08e1018609681088097001c0208d8d007a146401280df00321db403580b9017602d41d983b119fa024476c853d00960fb41bb404b802e447a024c0070082363487b803d09ee146401280df00321db41c2806b0306012402580b9017602a405a83b119fa07bc1f784710a7a005a025c04109ee0d640258cfd20b63b540e682a701420862025c4f700820d641f38007040e185c10583a70fb20da410c40498a3200f401280df0756012a00cc03d0082363487b838500921464012806b0366023c0558061047608fc00c406189ee010400390f7007a023c0558359009206cc28c802500d6037c237820f0b22027c030863b016101866c68519004a037c1ac81b3070a01ac03080c30212022c0448f7b002d027e06f8d8d00d6027c07f80c3011614d47bd82c7002e0ff41fd8282802f005c0b940ff81620574084842b10a502ae28c80250766037a00cc0df0142010400c82188143010427b800704f205640d2811304161cf2047c03d0a32009406f80a1000e13dc0208d8d21ee012401e81b3011e08fc11d83850a320094035821904f20694105873d0156044a050c00709ee01046c690f7009200f40d9808f05be028407f911f084e158207fc03d0a32009406f40a1800e13dc0208d8d21ee012401e81b3011e08fc11d8519004a01ac00cc00701be40bc09882e50032082c0ad408f84360e141bc8d8d0a32009403585a1008a42f400b816d01be05c404480190122030c047902d02f64b5c0f882510dde1ca483e8eed1f720ef41ec409187560b32047c5a106b204240b34089803e02d4098808d06b20ff410c403d8082022412080910b4201140ee808909ee01040358049000e363487b8385048206cc04885a1047200f489490df0a32060c1bb823d1f0e099c1f5821b073a0de401290bd002e05b4429911f011e46f43db902d04f606940f892d704a241f4377872907b603fc789408f885a16d4047811681231464875803d2252022411c823d000e01046c684f70a3202f40ee808f034a0834451408f84be09e48cf4089800e01046c690f7053e00f4894811b075213dc024808901221db41c285190466335c0478115031e028410685630aba1ffc46683eb065e11c400b86830dd5045602090f722520e1428c802519fa045428c91eb0341045610c811502da011214fc51921d5046e27b90f7007a44a40448091070a1464875876d0a320364074c5bf208e0ed42198395086102463b683850a3243ac300886481131db428c8089025a43aa044c0411b1a00f43b682a501220a7c0e69129000e43dc1c2806b003e023c3ec808919fa09ec30e40bd884e10ac1d740898112376426f82ff22ce11d40b94091808213dc00380e70976023c3ec82790236069201ec0bd0082363402484f7007a090411e8239036609e40d281dd04f2001c074873d09be0bfc16e403d80d6001c0208d8d007a02f420590f7070a035428c806b06ee0244212861c817b43dc1c28519004a086402480070082363428c90f7070a0d0c152803d00d611a416c80ef04661034120823903660b541bb82e5002e05c405e827b08e214b416ec5a102cf040c15e816685b33634035801f0ee202441f2911685ab363428c806b03ba09041bb80ef085602f4238852d01db1684022403d800e01046c690f7070a1464012847308fe102401e81dd047a08e410c80ed02e60b9417f82fd19f900f628c802521ee0e142048473080e11fc22b82190eda01046c6851909ee11a415281cd02e616dc47a8183007a0692152c23d054a1db200bc51900d6005a166c5a1008a0ddc24e885280f701ec03b801e858b0774123400f801e005404042c3814e233a14dc33f125509964618e8c848b049c06b42338032005406a421984320c02116c0b30ce617dc1f980c5061a)) (q (ReplayFast.packedGroup 6 0x199c33f80ed0ae601d2052c5a70cce19fc076857300ce01d60188dc300b1019e0e1859d094901660528030803702dc185801b0af2085a018c2ed011600c40338185065a0b6c0448317036601640bc860d04ba47a408f81650d7a3fac00e8fef00ea07640c8803d1d3e09f2033c08901160bb40568179057a10740338287007902b61988088814b0114056808902e6022c05f8fd3014a0af425740a5862e0b6c32787ad0d321eac36187a71fde029411780f1023214dc37680cc814b097418390d7023e0bbc7f48127049a0efc6df91490c0244dc86181bb037214dc2dc90db02ee03b497c82d30a62029404940bf815a02240b982ef062e022c2b980c11ec203b429b80c904fa02fc08286e90c72053c03040f1845e038e3d092b481930dd47f480c8818315cc05c822f0f424ad429b80ec817302e42b982ef01da14dc31c87950f3a0f242b340b984e23fa42a640ad82e6022c46d832d028e02e41308045060e09740bf824b0c6602b4083870d242215ec00f80ed0e8e1b3205cd2cd24de0a8c84940a1874a0efc176817d04e5022e02584fb0386022c8ee84a4811715dc022804b03860494071808b022a008c02581c309f60a4c04480a1017207241f081510baa04e42fe40b98172051c185855d0bbe08747b080c10dbe15e40cc40a189160284078408b822a0a4c02581c3092e049427d8585011200f404582fb0f9a4d1c0cf8637095a03cc2dc90c90aa604441aa4115809604940e181210526161404481930ae6063c2be80450aee01fc2d082530a6e1bbc85087290ece11148e78d3d026613bc07a811502d233340cd803c82d31e543ce81690acd045629b80210916045405e8f3683371d1431c83e105ea12e422541938096049486b81c281e31d141f0404b8aee05cc078804b082602dc87d815480970a4c145849701e202242c2819300961d143ca8fe70c9e15cc07641938242093c2ea828f02e503c60788172827318a424180b904fa04e40828077032503c607881210336104c147824f0ba90a3e0aa8629090602e409c80d301be01dc2bb419b85260a2c29b8089256a1e547f3879d0e3a3fac025871522c903c629b8045052602242a5819b05164ad407885d4833702240cd81e38d7a3fbc95a419b83c60c2c04482ef0526161414584970c721e547f3864d0bc60aec99292890aea1fd4168857702aa06dc0bb4121852615dc044812105de0bd40e482fb089612e401e41218516125c2c28089024213ec0cd8795247a193c2b990b101d9066e8f384fa82430a2c24b85850576066c19a81210e023fac7f3828f0fea375432783c302823e3474186ab1f2105a624b8feb1fce48c40b44125824a13ea147c29305760f2426741b58b2e11f20c8c1790e8a06420c4c5f507e10226059800503120b0404480b3057613d47f4839308021592044c0b30111064e0ec819303690a362ec84ac8517070c15d84ce83db10e40f6427ba64a3a9c0e14279a08646fa12bc41d0572133a10bc257042d06d60da801e8237046c039426f89de2342125c62f05c20b8c16784d50bcd08d687b88bf06e508361258cb083c3126c44d414d8fba05320cfc7951fd60aec8bc81c28337151c1468fe9099d028605080b719d6006c1aa418f838609dc2be821e8247112c25e848c802300440cd41199b22239c1f14011802238a400886670156039469f857681cb199c1a085a50fba4a8c0cf4011802209bc047816b005a03948c98fa10ae6046415e846103c215fc1358234823312b4252844b04ee087c09385c12556138c1e540e5811e05ac0aa408f82e600b4047802d0cde045c0008597026a3c02008c0e50cce0044016811902aa15dc3ba818f066d046600882ca80c7067c2d24011802209bc312802d098a38a4253820d04ee11542438173095a1294225848b0722107c2e081228023199c19981731c52131422a841f023200b486380631f4216040e58011030509be016826f035602cc71485ec84df02cc0d5848d0cf6023a135c57f049e1182100ccbd06d90236046820084cf11d48b3425987620c0a119c12516fd004e264823300260dca125ce0d016a388a11cce6f018639a211bc67324e904867ae81208467132c1a6839a841f3a341d08e94834f115422b844322f905ee01c8172823b18044d340cd84e60bb47f483be80c301841cb40c9857a0782033c41d052a0bb201ec173007a09bc03382f70a3e0112033c11d0c8d00f608e853b00ce0bdc12c803d01920c6c05985570c4a0bc435e81a680cf03340338caa819b00f406481df023a14ec18d80b30aae05ec312832b067a45e435e86c10dba1b9414e80cd0afa0a64907403d807a031c022403d823a00f20d3cd910539047602283270cfe32ac3eb803904de0a741758321019a364435e86c11fde1b942d380c903be0bdc08e85570a6e19143e981a705e608dc1c5857d06790836333854e84170b1c896420785720e8a102c4171f7d08064ec82b9139107de7748ee701863bb20f7cff1260e108a0f6c46d1041079e39982bf093a0ebc97141cd845a22da0e3c4150225071624e904482371c9408d41a580160d5a0cece8f1f8a03fc7d5415b8a861af2063c67f1956031c2c4854b05a2408c0a6c6210c3e056c2d240c78cfe0bfc65582d31fb205c40f3816b05a20c4c65387d70a3e053406385a6829b19fc17f8cab02e2) (ReplayFast.packedGroup 6 0x3a4a025c0990109009e16381308027009c00940439f723e447748f511f05009e035801d0016012c368401390f60042006c0270085002e04e84c100460f94052808b041a11c4009835504aa002c006409d86a207541a984c9035e04ca021c1eb1f4d0036045809d041a0034021411d80b2052c803411b89da0532082c105107e02fa00bc1d9002e076a08ccfcd1f7a030c7d8400184ce000208ac1a70001044611b8000821b0564000410b83ce0002083c12d000104169a9800081ef057400040f18dae000204ec09d000103b60e2800081cb07bc00040e3904a0002069c5eb0001034607b8000819b04dc00040c9900e0002063c6130001030642d8000817f12fc00040b98e66000205bc3ad000102ce0c680008163198c00040ad9fe20002055cca90001029624e800081431124000409f888e000204cc4430001023e2208000811711cc0004089889a000203ac49f000101ae33e800080cf19a40004063896e0002030c4b10001016623a8000809707340fa40458002144c23a81ff0bc2060a012c511004900f60b8800080730ee4282811a806f1c9c00040338486092480a90a6806305b4000401d896a000200dd10b19be3662008c001096a04ca000c045003a00041308031003a006c04580110cce05bc0e5850920b6018a00dce29003600040664031803a006c018800101420e5a018c0310002007400d80610cce00b413f81b48063012c00ec001003a02c4165401d8cfe169400e80330cfe05ac01e8031018e0bf465582d10002169c1c18537006d00c60b5803d000200cc01881aa8067007433f8de702d600f400d8001078e0efc65b83c0803b006c000801d064e18c430082c909b20ab4097877a803b19fc2c48537006605ac3f5801d007a00dc30c40338b1214ac33f80b3003a031c655856f032e13c446a401d82d600f40d580010061006e00d826d003a00cc28f808b021605ca019c00104c2006c000826d007206ac0b5803d00630e8c17681e10781007600d826d00020074019808a803b006c00e826d007200c412e806700b20344069817b060e4bda033c01d006201340bf801b04da00e404481c3094a0f84192827b0d7a1ac4033803d0a4e345468884ad091602542c5813a80cf00e400d826d03860c940a38ce7060e12b42f384eb01da178c0d840318072012a00ec01b04da0074033808b0a3e00c2033c01b01da160c000803909aa098200ec01d007209a4025c00104c1007600082068037006c000834101160074019c51f040e00c6045867f0a3a1074228855b0131007600d8341011619fc0b5803d035614dc2d2852b0b0e007401886210c3210fc3f592e2806316e42e381a0803b1114795863e803700e48c98089003600c429b84fd2569006e01c83970003006c01980010bde027c0d9801d07a6074c0e084f103d900060008333009602240188033003614dc03385ff03760ac429f811f00d6191412e90d70fee15cc3ca851b211633342dc803d0c3a39541b5844e80d700cc03381bb00020ccc02580890062006c29b8f2d00d5019e000833300960224018801b0a6e019c2aa81e500d7038c1ba406780020ccc0258089062e006c29b86e900ce0004199804b0112006c29b813f06c600f415e826b024e01ac000833300960224018801b0a6e03c405c807480d700cc183825d00020ccc02580890062006c29b85b10a9205dc07880750afa0932033c0010666012c0448031003614dc0f19238809700cc1c5801080670004199801b0096055405580e48003006c019800100ce022c00880e50be2416a033c001006606ac00d853702d619ec17e851f0cfe32ac01e92a30fba0b4401b8619050608a40798cd10d621af42cb8166806f06ac2dc85d90341000601981ab003614dc01b867f02d600f417d8067000218642dc86350f2a1e7c7f586971a42023a000c06702d600f433f87dd0b4a06ac00d85370a1e01ac885818309da188421f800119a21abc7f5808f05720744261408f883a45e428e406b8be616cc035859700ce06ac0b5803d0cfe16942b98805062612143d882570a3a0264228406b8c5a019c00d8537004202cc6a684a3075d019e00d8011252e039416485f124c500de0aa8033803614dc0598033007a00dc0338123003600e43eb867f0c8a16943ee81bb085218642fd859880cf00dc01984d3013e162c04788af016619fc3214037806600f40598e29006e027c2c5818923d619fc2528005062a149c256403784ba019c0358fe1006d01ae01982fd02e5019e12e8e29003614dc0598195006e0b1c17382fd000a070c98d8638806f0974019803d003614dc01080b30c62001401b806719a201ac357406781e603f4146917a806f0cb488884dc8067006c29b8021006609741838037065a027c0d991111b4a137201bc0b302d6001401984b9039238a40e1801b0a6e36fc0b580331c52063a019c16b0166001400d8537089600cc252834b095a0e2c033818f03660434322403382d6007401680368037169c076867f0cce15cc044808b014a180400e80ad043e070c81c87a70d623fbc01980bf08964604256858b04ee006c05b40bf8b4e19fc33380890116029405680ed0ae6070c81c87a70d6200cc00e821f0c0212e413b80b787c2077c14b4033807a0bec69091f908960474256401d8c0200740d992cd04c600cc0ee40ad8b4e))) (q (q (ReplayFast.packedGroup 6 0xf143ec823d003e04d2023c50d038d0116008801d007f008c74840378036052c0a481bd195900460a0806f0022003c00e82648023050c0378031002204cc2018f14802301bc00840359f4e00747d64025a25209bc10a402380163f0400580db1f9e3bc401184b31f65008e1c3801a801f002c79d40018016000403f800e803f029400f81fb009d00860938232803f01640c1856326c9006e0058000802f002c0068000802700fc01b400f802e04ca006c06b0b4e002c08d80c680170224050801b00160754344801f0025002e005801d003602240508157006a003a005c01d00360224050910f007a008484884ef0062002c9a780dd016e0224050804b009200340b14021803a006c044800e8037026405080890035007e04c8089003d0056052808f00c5004e00a8012803f0284887801d003e075c609813505521c2430c40158286004c13a813f1cf2030c7394013802a004c78780e71e25004e00a8013016a3c3200fc38922c60074007c021001e007c0738e9a80433f1c7d680ff1d21007e061800e80370dc41b784c90349005611c8e6a802703fc0618e6a801713dc00580d901ba405400a801301ce030c74d401380060674748805301fe3bac7c980131f8500560078e87000606747c68fa91dca014c009c22b09d1003e7da80b51d15002e80a800b069a13dc2de8031007a000404c804b02c61494061800d18b60ee47ea400d83d6260462981f317dd002e0189041042a000405082030096149400581011301002e0b185250136030c07381d51ccd00060058001208221ec06e800d0b4e0092006c00b0002037443d904100d60092000c00100c2187c007800108be01d4030800b01ba411c006803522ea13bc2328463006200f431082ab0ba217642a8852f06220a84322400f8002018403a800b00263fdc06d8135001e04642d2861f1b32145c1238014801f004c005800100ea018406e801b208d0036005803522ea00c4009800f0102104402e801f001a006e00d861e801b0034158401f8016004c7fb8035023216941628015848a3cea006c52b0a1e04342cc86cd00290006055806b0016004c7fb80010232036c018803d00b20304068801f221e073c123852901ae0c5c4d4800d0d7a3b74491809715f9007e06880590016004c7fb8001004600d406d81f701ba009429b84ef075245d4010847107d2007c30280af00f6011200fc5690a5e024c03d801f008b017412385e4804b004c10a8521010900060058013006a036c06e8059004a02042c9804700b616fc00091cd003e030480a90170b2a163c1ab80450a1e082c9669009026a0424936861c80bf098c054405b808e002c0128593006a020401180dd01b60ea48ba83af07d201ec057812b203a02c42ca404780d602aa01dc2fb21ae40e409f935c804b02ac035800b00ba00d406d80590026030480a859506ae0094019cec3065a043a012c00b00ba016c03b80db007a0ad4829808c8027002c01a80130066041c06e8025221e0d5c8ba81d3099216fc872803a804b02940058033020e008c02c805f07ca164c23883af072a00942d08175021a00da012c00b0066041c2a9800b002600d4052805f0102074c1f28033020e02ac0118593075e011c08e810510ea02b42dc80dd01b600f4018860f24da00dc0658025028a48a414d810301f61b8c60682b71789011e116923719f900ce00980a50062002c01a803f0066017c0408023008e41040e94047814a017c01a811d020a21d48164033801600d4018803f06ae04a4264803a802700c400580350066004c01fc3e501d5004e005803500ba020400981b3006640b40db803b8da203c2019c00b006a01740408013036606dc2c981cf014a041c02c80ab0c5200f406d80dd003e008c1f68853075e0e5436882150a4200dc078818701ca0a141ab84cd007608ec11f865301c600ca01dc5a103d1004e00580a50026041c06e803b07ca43dc1b6403b814a00d41ab9175099216fc368836c8027002c01a805d0062004c09480eb01e208d44584013801600d402e8081014a0f9412d836d03761b42005c01301be00ec018800b06ae13240998373248601a410c400b80ca011c00980df06ca044409080c1007e002c05d8031026643dc7a683d30b42021476e8b111256021c587400b801604ca032c013007e00f4032813321ee3d341e98edd15b5019600980df06ca0322023c01301be0484060803f06ca00f4099800b1e9a0f4c05d85a101ae02145818c5b141e300201fc01301be02941f280230266083488f800a802704cc0328371007e3a143508e9700ca0364732804700260e7403880011d2a03540fe8e930436138434a825080e3029406c803f1d0a011c0098cb319620ebc1f2910f22ea088410d809c802732cc6588203041e004c08540478d4200fc06c800b014a3a1474b8cb3196216840b083af0a320f94740910f044e027201fc13300e200fc05a80bf05ae036403286a1008e43dc0058f991f9a3af47c28e25014602f47e540bf807e02d406c81330d420b5c05f910f21ee3e647e68ebd1f0a3dc40fc8506817f0a2405f403f80e203640998065008e1a847078f911d723ef487b8f8301463eec2778125027a00fc12a8357075203b416b41259f76383c06c8065008e0b5c08580bd0025048e09480b3218d04860458059228102767328e7f0352) (ReplayFast.packedGroup 5 0xe00580170062006c1a180091312000c00c80070012005c018829b00222682001c009002e00c44c7801f00321264004801b068a005c1ce8031264a0f7c09386bd0d7e1a4c20c835b06be000c01c83bb076e1bdc3138e2b1ada346c09a802f0ee226746e5824100bd007e00480170062260200cc031007a0024009c01712bd0046314801b068a0d1c008887501ba036491980f50025004602c9167076a21d4074860b2379002600d8347002e016401e8011003e03f40049047076a459c2df838f17de126401380251802006401e8feb087a41dc60780a71705009e01e80fd0e5e1cd47f586b91b2238b498f8adb14de41d4081402587be0fd200cc03d0d5e335400c4009802e004400f80fd000e02540a986af1fce3fac06c80dd00360d1401e8c0f1d4e45e491c8c011706047c91980f52072004c004401f807a004400d8343002e2fe200cc0d30009004e052801b01ba0eac12c81bf00d9004600382bb057a006c1a18017020600040488a1b1456279451691fb00761abc92f85ac800f006c1a2834701ed000e0018045006a006c099807f00f2036c06e8fb91dd23ae427f8051010601cc38787130d521b6c067804304361dec3ed4003808a001c1328003006a036c008805500360a447c18127008d004602280071f22000c008803f002e00d400d8ecb1e5e01441e1850d1a323ce436c87110226103c102865300664452003c003008a00d40038013003601e47c88f831e22143402b80db01ba3ba475c8d19044a020c01486d904461c440708cf70225004e00d807d00f2431c01880190025001e00880451d19000e0228025000e006c099807900fe005c06e801f1e8a086c0228f91003604cc03f8d0500063ee40d48eb8804b011400d813300fe001c682800300f200d43c7803102463c447dc908109fe139413c4007806207c400d8045026601fc44a800700060124013878f0ae200941ce80bb0686062c7898ea101b613940158ec4804b0114099803701ba009201bc22d008a04cc008803f002e00dc04580b31ebe03bc03080dd01f1009e0228007009200c400d813300fe225400b804b06860d24116801b00f201fc06d80dd0b86085401381a3046206b2025c11703163c42024c01b026601e403f8895060a0b0c12f914f02120a0445e80bb04260842003c01b008a04cc03f8011002e00dc1598007003f10d41028a1e800f011400d889509ee04cc03f8011006e01e41599253045a00c401f801708d2048c976803d00ce3c9c05d800702be16fc82384c70402287c515829b02b64c92003c0bb008a006c44a84f708d204cc03f8011006e01e422c84d324a60c1400382090302)) (q (ReplayFast.packedGroup 3 0x19c0108135001d001e00382bb000228b405b89e4800f001c06986490006080c15e82bb020600040048545007626bc4f2804d0b5900260008a2a800f000c1018317000e4c949a286bd02061ac404880011a2a02140ad8a2a800f000450f40038026004401e8009000a000c29b8017000e0d8c07e8bf88013002c00380310011004e008803d0062004a008c01b001a004401880030a6e016400580c1133a00644c780d313364ad414d82bb0f2a497c2024019a64a0af435e81031fde024495a899a8023000c008855901221402008c001002e000c29b801b0686286c27c8a2a80130244020811700463a62003c3430035) (q (ReplayFast.packedGroup 2 0x34541ee8a6f045a00149a380f3001e149c5fc400f8116027c64b400b8016002600380088017002c00e8061000e000c01e820317de30046078391087a1abc68a8a6f045a00140668cd517f1002e003803d00362fbc6008c0f0932005405c8325018a2fe400280fd0f9a4d1c5c1811f0229002601e802d016e) (ReplayFast.packedGroup 1 0xd800d000600c400088fa8007000c01e801b000e002c09384950012080c5f78c0f0722189c1928ea7268a1af408186b10dee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31377 : (runProg 6 (evenMask 217) (s31377,get4 s31377 0) p31377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h20 h28 h44 h46 h56 h64 h72 h76 h79 h80 h88 h98 h103 h104 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31377 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4297 u20 20) u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,(R (R Z5378 u20 20) u56 56),Z1114,Z1114⟩,⟨(R u98 Z2176 98),(R Z5739 u56 56),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u124 Z3035 124),Z6592,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4521 u103 103),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1355 u92 92),Z5476,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2363 109),(R Z5859 u56 56),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3309 124),(R Z6811 u44 44),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z476,Z5089,Z476,Z476⟩,⟨(R u93 Z1529 93),Z5572,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2579 49),Z6106,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3614,(R Z7187 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5168 u56 56) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,Z5658,Z1837,Z1837⟩,⟨Z2815,(R Z6291 u64 64),Z2815,Z2815⟩,⟨Z3847,(R (R Z7577 u64 64) u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z35,Z4370,Z35,Z35⟩,⟨Z1152,(R Z5406 u20 20),Z1152,Z1152⟩,⟨Z2224,Z5769,Z2224,Z2224⟩,⟨(R u124 (R (R Z3104 u92 92) u116 116) 124),(R (R Z6628 u64 64) u104 104),(R u124 (R (R Z3104 u92 92) u116 116) 124),(R u124 (R (R Z3104 u92 92) u116 116) 124)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4558 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1401,Z5501,Z1401,Z1401⟩,⟨(R u109 Z2420 109),Z5978,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3357,(R Z6909 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z5106,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5594 u56 56),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6150,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3682,(R Z7292 u64 64),Z3682,Z3682⟩⟩,⟨⟨Z932,(R Z5313 u20 20),Z932,Z932⟩,⟨Z1940,Z5678,Z1940,Z1940⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),Z6386,(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩,⟨Z3879,(R Z7680 u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4427,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1193,Z5430,Z1193,Z1193⟩,⟨Z2273,(R Z5798 u56 56),Z2273,Z2273⟩,⟨Z3206,(R Z6664 u116 116),Z3206,Z3206⟩⟩,⟨⟨Z293,(R Z4647 u103 103),Z293,Z293⟩,⟨(R u29 Z1472 29),Z5523,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2497 49),Z6018,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3464,Z7029,Z3464,Z3464⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5126,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5616,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2754,(R Z6202 u104 104),Z2754,Z2754⟩,⟨Z3733,(R Z7493 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z980,(R (R Z5336 u20 20) u56 56),Z980,Z980⟩,⟨Z1993,Z5700,Z1993,Z1993⟩,⟨Z2965,Z6430,Z2965,Z2965⟩,⟨Z4147,(R (R (R Z7802 u44 44) u64 64) u104 104),Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4469,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),Z5452,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2319 109),(R (R Z5828 u56 56) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3292,(R Z6712 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z406,Z4707,Z406,Z406⟩,⟨(R u93 Z1497 93),Z5542,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),(R Z6056 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3528,(R (R Z7111 u44 44) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z741 15),Z5146,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1786,Z5637,Z1786,Z1786⟩,⟨Z2778,(R Z6248 u88 88),Z2778,Z2778⟩,⟨Z3773,(R Z7538 u64 64),Z3773,Z3773⟩⟩,⟨⟨Z1065,(R Z5357 u20 20),Z1065,Z1065⟩,⟨(R u45 Z2089 45),Z5720,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2997,(R Z6474 u88 88),Z2997,Z2997⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4314,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R Z5385 u20 20),Z1128,Z1128⟩,⟨(R u98 Z2180 98),Z5745,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3044,(R Z6599 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u65 Z221 65),Z4530,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1359 u92 92),(R Z5482 u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2383 45),Z5868,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,(R Z6849 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z495,Z5093,Z495,Z495⟩,⟨(R u93 Z1533 93),(R Z5577 u56 56),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2589 49),Z6118,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3619,(R Z7209 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R Z905 u20 20),(R Z5174 u56 56),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1853,(R Z5664 u103 103),Z1853,Z1853⟩,⟨Z2822,(R Z6354 u88 88),Z2822,Z2822⟩,⟨Z3854,Z7625,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4379,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1156,(R Z5411 u20 20),Z1156,Z1156⟩,⟨Z2232,Z5777,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6638 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u72 Z277 72),Z4587,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1406,Z5509,Z1406,Z1406⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5994,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3385,(R Z6952 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z522 12),Z5110,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1581 93),Z5599,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2693 49),Z6164,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3694,(R Z7312 u104 104),Z3694,Z3694⟩⟩,⟨⟨Z953,(R Z5318 u20 20),Z953,Z953⟩,⟨(R u98 Z1956 98),(R Z5682 u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u49 Z2895 49),Z6396,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3884,(R Z7771 u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4442,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),(R Z5435 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u124 Z2280 124),(R Z5807 u56 56),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3211,Z6676,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z315 15),(R Z4658 u56 56),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u93 Z1485 93),Z5527,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),(R Z6026 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,Z7059,Z3489,Z3489⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5130 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u98 Z1752 98),Z5620,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2763,(R Z6210 u116 116),Z2763,Z2763⟩,⟨Z3739,(R Z7500 u64 64),Z3739,Z3739⟩⟩,⟨⟨Z985,(R Z5341 u20 20),Z985,Z985⟩,⟨Z2001,Z5707,Z2001,Z2001⟩,⟨(R u124 Z2976 124),Z6440,(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨Z4154,(R Z7810 u104 104),Z4154,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4483 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z5457,Z1307,Z1307⟩,⟨(R u109 Z2323 109),(R (R Z5834 u56 56) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3296 124),Z6755,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4731,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1501 29),(R Z5551 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),(R Z6072 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3545,(R (R Z7145 u44 44) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z5152,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1791,Z5642,Z1791,Z1791⟩,⟨Z2782,(R Z6264 u104 104),Z2782,Z2782⟩,⟨Z3799,(R Z7542 u104 104),Z3799,Z3799⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5362 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2116 109),(R Z5725 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3016,(R Z6484 u88 88),Z3016,Z3016⟩,(R Z4254 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4334,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1142 u88 88),(R (R Z5392 u20 20) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2203,Z5752,Z2203,Z2203⟩,⟨(R u124 Z3081 124),(R (R Z6606 u104 104) u116 116),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4537 u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 Z1368 28),(R Z5487 u103 103),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u45 Z2393 45),Z5956,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3331,(R (R Z6862 u64 64) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z505,Z5097,Z505,Z505⟩,⟨Z1552,(R Z5583 u56 56),Z1552,Z1552⟩,⟨(R u113 Z2613 113),Z6134,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3649,(R (R Z7265 u44 44) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z922,Z5181,Z922,Z922⟩,⟨(R u45 Z1873 45),(R Z5668 u56 56),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2835,(R Z6371 u104 104),Z2835,Z2835⟩,⟨Z3866,(R (R (R Z7660 u44 44) u88 88) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4403,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1165,Z5418,Z1165,Z1165⟩,⟨Z2237,(R Z5784 u56 56),Z2237,Z2237⟩,⟨Z3158,(R Z6648 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R u72 Z284 72),Z4614,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1410 u92 92),Z5514,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u80 Z2471 80),(R Z6002 u44 44),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3452,(R (R Z6974 u88 88) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z5115,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1594 93),(R Z5604 u56 56),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2719 113),Z6172,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3708,(R Z7325 u44 44),Z3708,Z3708⟩⟩,⟨⟨(R Z960 u20 20),(R Z5326 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 Z1968 98),Z5688,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2928 113),Z6414,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4130,(R Z7778 u44 44),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4450,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5441,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u45 Z2302 45),Z5816,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3237,Z6683,Z3237,Z3237⟩⟩,⟨⟨(R u72 Z329 72),Z4675,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1489 93),Z5533,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),Z6034,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,(R Z7087 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5136,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5626 u103 103),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2770,Z6224,Z2770,Z2770⟩,⟨Z3759,(R (R Z7506 u88 88) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5347 u20 20),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2035,Z5711,Z2035,Z2035⟩,⟨(R u124 Z2984 124),(R Z6458 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨Z4162,(R Z7825 u44 44),Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4498 u56 56),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u28 Z1323 28),Z5462,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2328 109),Z5846,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3301 124),Z6759,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z455,(R Z5078 u20 20),Z455,Z455⟩,⟨(R u29 Z1505 29),(R Z5555 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),(R Z6080 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3555,(R (R Z7157 u44 44) u64 64),Z3555,Z3555⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5157 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5648 u56 56),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2786,(R Z6270 u116 116),Z2786,Z2786⟩,⟨Z3818,(R (R Z7546 u44 44) u116 116),Z3818,Z3818⟩⟩,⟨⟨Z1095,(R Z5368 u20 20),Z1095,Z1095⟩,⟨Z2136,(R Z5730 u103 103),Z2136,Z2136⟩,⟨(R u124 Z3026 124),(R Z6574 u44 44),(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R Z4270 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4353 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),(R Z5398 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2211 u44 44),(R Z5763 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R (R Z3100 u92 92) u116 116) 124),(R Z6614 u104 104),(R u124 (R (R Z3100 u92 92) u116 116) 124),(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩⟩,⟨⟨Z265,Z4546,Z265,Z265⟩,⟨Z1375,(R Z5495 u56 56),Z1375,Z1375⟩,⟨(R u45 (R u15 Z2397 15) 45),Z5966,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3339,(R (R Z6868 u44 44) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z509 u76 76),Z5102,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1557 29),Z5589,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2617 113),(R Z6142 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3671,(R Z7274 u44 44),Z3671,Z3671⟩⟩,⟨⟨Z926,Z5186,Z926,Z926⟩,⟨(R u109 Z1917 109),Z5673,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2839 u103 103),(R Z6379 u116 116),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3875,(R (R (R Z7667 u44 44) u88 88) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4415,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,(R Z5423 u103 103),Z1186,Z1186⟩,⟨Z2241,(R (R Z5792 u56 56) u103 103),Z2241,Z2241⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6656 u116 116),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4631 u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5519,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u49 Z2490 49),Z6010,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3458,(R (R Z7009 u44 44) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5119 u103 103),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u80 Z1648 80),Z5610,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2742,Z6184,Z2742,Z2742⟩,⟨Z3718,(R Z7373 u104 104),Z3718,Z3718⟩⟩,⟨⟨Z970,(R Z5330 u20 20),Z970,Z970⟩,⟨Z1983,(R Z5694 u56 56),Z1983,Z1983⟩,⟨Z2946,(R Z6422 u44 44),Z2946,Z2946⟩,⟨Z4139,(R (R (R Z7797 u44 44) u104 104) u116 116),Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4455 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),(R Z5446 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2315 109),(R Z5823 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3260,(R Z6700 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4691,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1493 93),Z5537,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),Z6048,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,Z7092,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z708 80),(R Z5140 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5631 u103 103),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2774,Z6240,Z2774,Z2774⟩,⟨Z3764,(R Z7533 u116 116),Z3764,Z3764⟩⟩,⟨⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R Z5352 u20 20),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5716,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u124 Z2988 124),(R (R Z6466 u44 44) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩,⟨Z4170,Z7846,Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4511,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1350,Z5466,Z1350,Z1350⟩,⟨(R u109 Z2359 109),(R Z5853 u56 56),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3305,(R Z6773 u116 116),Z3305,Z3305⟩⟩,⟨⟨(R u12 Z470 12),(R Z5083 u20 20),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1509 29),(R Z5561 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2575,Z6088,Z2575,Z2575⟩,⟨Z3594,(R Z7176 u88 88),Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5164,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,Z5654,Z1818,Z1818⟩,⟨Z2804,Z6280,Z2804,Z2804⟩,⟨Z3824,(R (R Z7556 u64 64) u116 116),Z3824,Z3824⟩⟩,⟨⟨Z1107,(R (R Z5374 u20 20) u103 103),Z1107,Z1107⟩,⟨(R (R (R Z2162 u34 34) u44 44) u46 46),(R Z5734 u56 56),(R (R (R Z2162 u34 34) u44 44) u46 46),(R (R (R Z2162 u34 34) u44 44) u46 46)⟩,⟨(R u124 Z3031 124),Z6582,(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R (R Z4282 u20 20) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4298 u20 20) u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1117,(R Z5380 u20 20),Z1117,Z1117⟩,⟨(R u98 Z2177 98),Z5741,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3038,Z6594,Z3038,Z3038⟩⟩,⟨⟨(R u1 Z195 1),(R Z4522 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1356 u92 92),(R Z5477 u56 56),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2364 109),Z5862,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3314,(R (R Z6821 u88 88) u104 104),Z3314,Z3314⟩⟩,⟨⟨Z478,Z5090,Z478,Z478⟩,⟨(R u93 Z1530 93),(R Z5573 u56 56),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2586 49),Z6108,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3615,Z7206,Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5170 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1840 u34 34) u44 44),(R Z5659 u56 56),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨Z2817,(R Z6292 u64 64),Z2817,Z2817⟩,⟨Z3849,(R (R Z7605 u44 44) u104 104),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4373,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1153,(R Z5407 u20 20),Z1153,Z1153⟩,⟨Z2225,(R Z5770 u56 56),Z2225,Z2225⟩,⟨Z3105,(R (R Z6630 u44 44) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R Z271 u8 8),Z4563,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1402,Z5502,Z1402,Z1402⟩,⟨(R (R Z2433 u79 79) u103 103),Z5980,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3359,(R Z6910 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z5107 u103 103),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 Z1568 29),Z5596,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6154,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3684,Z7307,Z3684,Z3684⟩⟩,⟨⟨Z933,(R Z5314 u20 20),Z933,Z933⟩,⟨(R (R Z1945 u34 34) u46 46),Z5679,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6388,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,⟨Z3880,(R (R Z7684 u64 64) u88 88),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z88,Z4430,Z88,Z88⟩,⟨(R Z1195 u88 88),Z5431,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u124 Z2274 124),(R Z5803 u56 56),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3207,(R Z6666 u116 116),Z3207,Z3207⟩⟩,⟨⟨Z298,Z4651,Z298,Z298⟩,⟨(R u29 Z1476 29),(R Z5524 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2499 49),Z6020,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3465,Z7039,Z3465,Z3465⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5127,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u98 Z1749 98),(R Z5617 u103 103),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2755 u56 56),(R Z6204 u104 104),(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3735,(R Z7494 u44 44),Z3735,Z3735⟩⟩,⟨⟨Z981,(R Z5338 u20 20),Z981,Z981⟩,⟨Z1996,Z5701,Z1996,Z1996⟩,⟨(R Z2970 u60 60),Z6432,(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z4149,(R (R Z7803 u104 104) u116 116),Z4149,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4470,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z5453,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2320 109),(R Z5830 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3293,Z6718,Z3293,Z3293⟩⟩,⟨⟨(R u1 Z408 1),(R Z4715 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1498 93),(R Z5543 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2524 49),Z6066,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,(R (R Z7117 u64 64) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z5147,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1787,Z5638,Z1787,Z1787⟩,⟨Z2779,Z6258,Z2779,Z2779⟩,⟨Z3793,(R (R Z7539 u44 44) u104 104),Z3793,Z3793⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5358 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2107,(R Z5721 u56 56),Z2107,Z2107⟩,⟨Z2999,(R Z6476 u88 88),Z2999,Z2999⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4318,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1138,(R (R Z5386 u20 20) u56 56),Z1138,Z1138⟩,⟨(R u98 Z2182 98),Z5746,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3045,(R Z6600 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z226 65),Z4531,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,(R Z5483 u103 103),Z1360,Z1360⟩,⟨(R u45 Z2384 45),(R Z5871 u56 56),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3321,(R Z6855 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z502,(R Z5094 u103 103),Z502,Z502⟩,⟨(R u93 Z1534 93),Z5579,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2590 49),Z6120,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3620,(R (R Z7231 u44 44) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R Z906 u20 20),Z5177,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u98 Z1859 98),Z5665,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2828,(R Z6356 u88 88),Z2828,Z2828⟩,⟨Z3855,(R Z7629 u64 64),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4385,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1158,(R (R Z5413 u20 20) u56 56),Z1158,Z1158⟩,⟨Z2233,Z5778,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6639 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z281,Z4595,Z281,Z281⟩,⟨(R Z1407 u92 92),Z5510,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5996,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3432,(R Z6953 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z531 15),(R Z5111 u56 56),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1583 93),(R Z5600 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2708 113),(R Z6166 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3699,(R Z7313 u44 44),Z3699,Z3699⟩⟩,⟨⟨(R Z957 u20 20),(R Z5321 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u98 Z1957 98),(R (R Z5683 u56 56) u103 103),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2907 49),(R Z6400 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3885,(R Z7772 u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4445,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),Z5437,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u124 Z2282 124),Z5810,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3232 u64 64),Z6678,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4659 u56 56),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u93 Z1486 93),(R Z5528 u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),(R Z6028 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,(R Z7060 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5132,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u98 Z1753 98),(R Z5621 u56 56),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2764,(R Z6212 u116 116),Z2764,Z2764⟩,⟨Z3741,(R Z7503 u88 88),Z3741,Z3741⟩⟩,⟨⟨Z986,(R Z5342 u20 20),Z986,Z986⟩,⟨Z2003,Z5708,Z2003,Z2003⟩,⟨Z2978,Z6442,Z2978,Z2978⟩,⟨Z4155,(R (R Z7818 u44 44) u116 116),Z4155,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4487,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1310 28),Z5458,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u109 Z2324 109),(R Z5837 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3297 124),(R Z6756 u104 104),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5074 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1502 29),Z5552,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),(R Z6074 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3546,(R (R Z7146 u104 104) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5153 u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1799,(R Z5643 u56 56),Z1799,Z1799⟩,⟨Z2783,(R Z6266 u44 44),Z2783,Z2783⟩,⟨Z3800,(R Z7543 u104 104),Z3800,Z3800⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5363 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2121 109),(R Z5726 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3018,(R Z6488 u88 88),Z3018,Z3018⟩,(R Z4258 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4343,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5393 u20 20) u56 56) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2205,(R Z5757 u56 56),Z2205,Z2205⟩,⟨(R u124 Z3084 124),(R (R Z6608 u104 104) u116 116),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z244,(R Z4538 u56 56),Z244,Z244⟩,⟨(R u28 Z1369 28),Z5489,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2394 45),Z5958,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3333,(R (R Z6863 u44 44) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z506 u76 76),(R Z5098 u56 56),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1553,Z5586,Z1553,Z1553⟩,⟨(R u113 Z2614 113),Z6136,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3651,(R (R Z7266 u104 104) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z923,Z5182,Z923,Z923⟩,⟨Z1894,Z5670,Z1894,Z1894⟩,⟨(R Z2836 u103 103),(R Z6374 u44 44),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3868,(R (R (R Z7661 u88 88) u104 104) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4406 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,Z5419,Z1167,Z1167⟩,⟨Z2238,(R Z5785 u56 56),Z2238,Z2238⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6651 u44 44) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),Z4615,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1411 u92 92),Z5515,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u80 Z2474 80),(R Z6004 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3454,(R (R Z6975 u44 44) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5116,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u113 Z2720 113),Z6178,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3710,(R (R Z7342 u64 64) u88 88),Z3710,Z3710⟩⟩,⟨⟨Z967,(R Z5327 u20 20),Z967,Z967⟩,⟨(R u98 Z1969 98),(R Z5689 u56 56),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2933 113),Z6416,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4134,(R (R Z7781 u44 44) u64 64),Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4451,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5442,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z5819 u56 56) u103 103),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3242,(R Z6686 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u72 Z332 72),(R Z4678 u56 56),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1490 93),(R Z5534 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),Z6036,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,(R Z7088 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z5137,(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5627 u103 103),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2771,Z6228,Z2771,Z2771⟩,⟨Z3760,(R (R Z7511 u64 64) u88 88),Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R Z5348 u20 20) u56 56),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z2041,Z5712,Z2041,Z2041⟩,⟨(R u124 Z2985 124),(R Z6460 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4163,(R Z7835 u116 116),Z4163,Z4163⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4505,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1327,Z5463,Z1327,Z1327⟩,⟨(R u109 Z2356 109),(R Z5848 u56 56),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3302 124),Z6770,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z459,(R (R Z5080 u20 20) u103 103),Z459,Z459⟩,⟨(R u29 Z1506 29),Z5557,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6082,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3559,Z7165,Z3559,Z3559⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5159,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5649 u56 56),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2787,(R Z6272 u116 116),Z2787,Z2787⟩,⟨Z3821,(R Z7547 u44 44),Z3821,Z3821⟩⟩,⟨⟨Z1099,(R (R Z5369 u20 20) u56 56),Z1099,Z1099⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),(R Z5731 u103 103),(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,⟨(R u124 Z3028 124),(R Z6576 u44 44),(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R Z4271 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4354 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,(R (R Z5399 u20 20) u56 56),Z1148,Z1148⟩,⟨(R Z2212 u44 44),(R (R Z5764 u56 56) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z6616 u104 104),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z267,Z4547,Z267,Z267⟩,⟨Z1376,Z5497,Z1376,Z1376⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5968,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3351,(R (R Z6873 u64 64) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z510,Z5103,Z510,Z510⟩,⟨(R u29 Z1564 29),(R Z5590 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2626 u116 116),(R Z6143 u44 44),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3672,(R (R Z7277 u44 44) u64 64),Z3672,Z3672⟩⟩,⟨⟨Z927,(R Z5188 u56 56),Z927,Z927⟩,⟨(R (R Z1920 u97 97) u103 103),Z5674,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2868,(R Z6380 u116 116),Z2868,Z2868⟩,⟨Z3876,(R (R Z7668 u44 44) u88 88),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4419,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1187,Z5425,Z1187,Z1187⟩,⟨Z2269,(R Z5794 u103 103),Z2269,Z2269⟩,⟨Z3195,(R Z6658 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4635 u56 56) u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5520,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u49 Z2491 49),Z6012,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3460,(R Z7011 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R Z564 u79 79),Z5121,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5612,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2743,(R Z6186 u88 88),Z2743,Z2743⟩,⟨Z3719,(R (R Z7382 u44 44) u64 64),Z3719,Z3719⟩⟩,⟨⟨Z971,(R (R Z5332 u20 20) u103 103),Z971,Z971⟩,⟨Z1984,Z5696,Z1984,Z1984⟩,⟨Z2952,(R Z6424 u44 44),Z2952,Z2952⟩,⟨Z4142,(R (R Z7798 u44 44) u104 104),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4462,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1278,Z5448,Z1278,Z1278⟩,⟨(R u109 Z2316 109),(R (R Z5824 u56 56) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3261,Z6704,Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4695 u56 56),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1494 93),(R Z5538 u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2519 113),Z6050,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,Z7093,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z711 80),Z5142,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1765,Z5632,Z1765,Z1765⟩,⟨Z2775,Z6242,Z2775,Z2775⟩,⟨Z3765,Z7534,Z3765,Z3765⟩⟩,⟨⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R Z5353 u20 20),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5717 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2989,(R (R Z6468 u44 44) u88 88),Z2989,Z2989⟩,Z4171⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4515,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1351,(R Z5469 u56 56),Z1351,Z1351⟩,⟨(R u109 Z2360 109),Z5855,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3306,Z6774,Z3306,Z3306⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z5084 u20 20) u56 56),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1510 29),(R (R Z5562 u56 56) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2576 49),Z6092,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3595,(R Z7180 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5165 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1824,(R Z5655 u103 103),Z1824,Z1824⟩,⟨Z2805,Z6284,Z2805,Z2805⟩,⟨Z3830,Z7559,Z3830,Z3830⟩⟩,⟨⟨Z1108,(R Z5375 u20 20),Z1108,Z1108⟩,⟨(R u98 Z2170 98),Z5736,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u124 Z3032 124),Z6584,(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R Z4290 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4306 u20 20),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1119,(R Z5381 u20 20),Z1119,Z1119⟩,⟨Z2178,Z5742,Z2178,Z2178⟩,⟨Z3041,Z6596,Z3041,Z3041⟩⟩,⟨⟨(R u1 Z201 1),(R Z4523 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1357 u92 92),Z5479,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2365 109),(R Z5864 u56 56),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,(R (R Z6822 u44 44) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z491,Z5091,Z491,Z491⟩,⟨(R u93 Z1531 93),Z5575,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2587 49),Z6114,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3617,(R Z7207 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z883,(R Z5171 u103 103),Z883,Z883⟩,⟨(R u98 Z1846 98),Z5661,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2818,Z6350,Z2818,Z2818⟩,⟨Z3850,(R (R Z7612 u44 44) u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4374,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1154,(R (R Z5408 u20 20) u56 56),Z1154,Z1154⟩,⟨Z2229,Z5772,Z2229,Z2229⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6632 u44 44) u116 116),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z275 72),Z4565,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1403,(R Z5504 u56 56),Z1403,Z1403⟩,⟨Z2435,(R Z5982 u88 88),Z2435,Z2435⟩,⟨Z3373,Z6950,Z3373,Z3373⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5108,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5597,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6156,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3689,(R Z7308 u88 88),Z3689,Z3689⟩⟩,⟨⟨Z934,(R Z5315 u20 20),Z934,Z934⟩,⟨(R (R Z1946 u34 34) u46 46),(R Z5680 u103 103),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u116 116),Z6390,(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R (R Z2891 u88 88) u104 104) u116 116)⟩,⟨Z3881,(R (R Z7687 u64 64) u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4434,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),Z5432,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u124 Z2276 124),Z5805,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3208,(R Z6668 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z300,Z4654,Z300,Z300⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5525,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2502 49),Z6022,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3467,(R Z7045 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5128,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u98 Z1750 98),Z5618,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2757 u56 56),(R Z6206 u44 44),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3737,(R Z7495 u116 116),Z3737,Z3737⟩⟩,⟨⟨Z982,(R Z5339 u20 20),Z982,Z982⟩,⟨Z1998,(R Z5703 u56 56),Z1998,Z1998⟩,⟨(R u124 Z2973 124),Z6434,(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4150,(R (R Z7804 u104 104) u116 116),Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4471,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),Z5455,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2321 109),(R Z5831 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3294,(R Z6724 u44 44),Z3294,Z3294⟩⟩,⟨⟨(R u1 Z420 1),(R Z4718 u56 56),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1499 93),Z5546,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),Z6068,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3540,(R Z7137 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z5149 u103 103),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1788,(R Z5639 u56 56),Z1788,Z1788⟩,⟨Z2780,Z6260,Z2780,Z2780⟩,⟨Z3794,(R (R Z7540 u104 104) u116 116),Z3794,Z3794⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5359 u20 20) u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2110 109),Z5723,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3011,(R Z6480 u88 88),Z3011,Z3011⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4327,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1139,(R Z5389 u20 20),Z1139,Z1139⟩,⟨Z2185,(R Z5748 u56 56),Z2185,Z2185⟩,⟨Z3051,(R (R Z6602 u44 44) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z227 65),Z4534,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1364 28),(R (R Z5484 u56 56) u103 103),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u45 Z2385 45),(R Z5907 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3325,(R (R Z6856 u44 44) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z503,Z5095,Z503,Z503⟩,⟨(R u93 Z1535 93),Z5580,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2591 49),(R Z6122 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3642,(R Z7257 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R Z907 u20 20),Z5178,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5666,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2831,Z6366,Z2831,Z2831⟩,⟨Z3857,(R (R Z7652 u88 88) u104 104),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4390 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,(R (R Z5414 u20 20) u56 56),Z1160,Z1160⟩,⟨Z2235,Z5781,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6640 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z282,Z4599,Z282,Z282⟩,⟨(R Z1408 u92 92),Z5512,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5998 u104 104),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3434,(R Z6958 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z554,Z5113,Z554,Z554⟩,⟨(R u93 Z1590 93),Z5602,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2713 113),(R Z6168 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3706,(R Z7314 u116 116),Z3706,Z3706⟩⟩,⟨⟨(R Z958 u20 20),(R Z5322 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1960,(R Z5685 u103 103),Z1960,Z1960⟩,⟨(R u49 Z2908 49),(R Z6402 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3886,(R (R Z7775 u64 64) u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4446,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1200,Z5438,Z1200,Z1200⟩,⟨(R u124 Z2285 124),(R Z5812 u56 56),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3234 u64 64),Z6680,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z320 15),Z4667,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u93 Z1487 93),Z5530,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),Z6030,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3493,Z7082,Z3493,Z3493⟩⟩,⟨⟨Z671,Z5133,Z671,Z671⟩,⟨(R u98 Z1755 98),Z5624,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2768,Z6214,Z2768,Z2768⟩,⟨Z3756,(R (R Z7504 u88 88) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z988,(R Z5345 u20 20),Z988,Z988⟩,⟨Z2031,(R Z5709 u103 103),Z2031,Z2031⟩,⟨Z2979,Z6444,Z2979,Z2979⟩,⟨(R Z4158 u103 103),(R (R Z7819 u44 44) u116 116),(R Z4158 u103 103),(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨Z139,Z4491,Z139,Z139⟩,⟨(R u28 Z1321 28),Z5459,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2325 109),(R Z5843 u56 56),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3298,(R Z6757 u44 44),Z3298,Z3298⟩⟩,⟨⟨(R u65 Z446 65),(R Z5075 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1503 29),Z5553,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2553 113),(R Z6076 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3547,(R (R Z7152 u44 44) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5155,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1800,Z5645,Z1800,Z1800⟩,⟨Z2784,(R Z6267 u44 44),Z2784,Z2784⟩,⟨Z3811,(R Z7544 u104 104),Z3811,Z3811⟩⟩,⟨⟨(R u93 Z1088 93),(R Z5364 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2122 109),(R Z5727 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3021 u60 60),(R Z6570 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩,(R Z4262 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4347,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1144 u88 88),(R (R Z5395 u20 20) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2206,Z5760,Z2206,Z2206⟩,⟨(R u124 Z3090 124),(R Z6610 u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z247,(R Z4539 u56 56),Z247,Z247⟩,⟨(R u28 Z1370 28),(R Z5490 u56 56),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5960,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3335,(R Z6864 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R Z507 u76 76),Z5100,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1555 29),Z5587,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2615 113),(R Z6138 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3652,(R (R Z7271 u64 64) u104 104),Z3652,Z3652⟩⟩,⟨⟨Z924,(R Z5183 u56 56),Z924,Z924⟩,⟨(R u109 Z1905 109),Z5671,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2837 u103 103),(R Z6376 u44 44),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3873,(R (R Z7662 u88 88) u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4413,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1172,Z5420,Z1172,Z1172⟩,⟨Z2239,Z5788,Z2239,Z2239⟩,⟨(R Z3180 u64 64),(R (R Z6652 u44 44) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u72 Z286 72),Z4619,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1412,Z5516,Z1412,Z1412⟩,⟨(R u80 Z2480 80),(R Z6006 u116 116),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3455,(R (R Z6981 u64 64) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z5117,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5607,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2731,Z6180,Z2731,Z2731⟩,⟨Z3715,(R (R Z7370 u44 44) u104 104),Z3715,Z3715⟩⟩,⟨⟨Z968,(R Z5328 u20 20),Z968,Z968⟩,⟨(R Z1974 u104 104),Z5691,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2934 113),(R Z6418 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4135,(R (R Z7786 u64 64) u116 116),Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4453 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5443,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2313 109),(R Z5821 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3258,Z6694,Z3258,Z3258⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4679 u56 56),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1491 93),Z5535,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),Z6038,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3501,(R Z7089 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5138,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5628 u56 56) u103 103),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2772,(R Z6232 u64 64),Z2772,Z2772⟩,⟨Z3762,(R Z7531 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z5350 u20 20),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R Z2052 u8 8),(R Z5713 u56 56),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u124 Z2986 124),(R (R Z6462 u88 88) u104 104),(R u124 Z2986 124),(R u124 Z2986 124)⟩,⟨Z4166,(R (R Z7839 u64 64) u116 116),Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4507,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨(R u109 Z2357 109),(R Z5849 u56 56),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3303 124),(R Z6771 u104 104),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u12 Z460 12),(R Z5081 u20 20),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1507 29),Z5558,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2557 113),Z6084,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,(R Z7169 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5160,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1815 u97 97),Z5652,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2801,Z6274,Z2801,Z2801⟩,⟨Z3822,(R Z7554 u116 116),Z3822,Z3822⟩⟩,⟨⟨Z1101,(R Z5371 u20 20),Z1101,Z1101⟩,⟨(R (R (R Z2158 u34 34) u44 44) u46 46),Z5732,(R (R (R Z2158 u34 34) u44 44) u46 46),(R (R (R Z2158 u34 34) u44 44) u46 46)⟩,⟨(R u124 Z3029 124),(R Z6578 u116 116),(R u124 Z3029 124),(R u124 Z3029 124)⟩,(R Z4274 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4367,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1149,(R Z5403 u20 20),Z1149,Z1149⟩,⟨(R Z2214 u44 44),(R Z5766 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 (R (R Z3102 u92 92) u116 116) 124),(R Z6620 u104 104),(R u124 (R (R Z3102 u92 92) u116 116) 124),(R u124 (R (R Z3102 u92 92) u116 116) 124)⟩⟩,⟨⟨(R Z268 u8 8),Z4550,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1380,Z5498,Z1380,Z1380⟩,⟨(R u109 Z2409 109),Z5974,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,Z6876,Z3352,Z3352⟩⟩,⟨⟨(R Z511 u76 76),Z5104,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5592,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6146 u116 116),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3675,Z7285,Z3675,Z3675⟩⟩,⟨⟨Z929,(R Z5189 u56 56),Z929,Z929⟩,⟨Z1924,Z5675,Z1924,Z1924⟩,⟨(R (R Z2887 u104 104) u116 116),Z6382,(R (R Z2887 u104 104) u116 116),(R (R Z2887 u104 104) u116 116)⟩,⟨Z3877,(R (R Z7669 u44 44) u88 88),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4422,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1191,(R Z5427 u56 56),Z1191,Z1191⟩,⟨Z2270,(R Z5795 u103 103),Z2270,Z2270⟩,⟨Z3202,(R Z6660 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z290,(R Z4642 u103 103),Z290,Z290⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5521,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2492 49),Z6014,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3462,(R (R Z7016 u44 44) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u12 Z567 12),Z5122,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5613 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2751,Z6198,Z2751,Z2751⟩,⟨Z3722,Z7390,Z3722,Z3722⟩⟩,⟨⟨Z972,(R Z5334 u20 20),Z972,Z972⟩,⟨Z1987,Z5697,Z1987,Z1987⟩,⟨Z2953,(R Z6426 u116 116),Z2953,Z2953⟩,⟨Z4143,(R (R Z7799 u44 44) u104 104),Z4143,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4466,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),Z5449,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2317 109),(R Z5826 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,(R Z6706 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4702,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1495 93),Z5540,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6052,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3525,(R Z7100 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R u80 Z712 80),Z5143,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1770,Z5633,Z1770,Z1770⟩,⟨Z2776,Z6244,Z2776,Z2776⟩,⟨Z3767,Z7536,Z3767,Z3767⟩⟩,⟨⟨Z1042,(R Z5354 u20 20),Z1042,Z1042⟩,⟨Z2083,Z5718,Z2083,Z2083⟩,⟨Z2990,(R (R Z6470 u88 88) u116 116),Z2990,Z2990⟩,(R Z4174 u56 56)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4518,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1353,(R Z5473 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2361 109),Z5856,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3307 124),(R Z6798 u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u12 Z472 12),(R Z5087 u20 20),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1527 93),(R Z5564 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2577 49),Z6094,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3596,(R Z7181 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5166 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1825,Z5656,Z1825,Z1825⟩,⟨Z2807,Z6286,Z2807,Z2807⟩,⟨Z3842,(R Z7566 u64 64),Z3842,Z3842⟩⟩,⟨⟨Z1111,(R Z5376 u20 20),Z1111,Z1111⟩,⟨(R u98 Z2171 98),Z5737,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u124 Z3033 124),Z6586,(R u124 Z3033 124),(R u124 Z3033 124)⟩,(R Z4294 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4310 u20 20),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1127,(R Z5384 u20 20),Z1127,Z1127⟩,⟨(R u98 Z2179 98),(R Z5743 u56 56),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3043,(R Z6598 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u1 Z207 1),Z4526,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1358,Z5480,Z1358,Z1358⟩,⟨Z2382,(R Z5865 u56 56),Z2382,Z2382⟩,⟨Z3319,(R Z6848 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z492,Z5092,Z492,Z492⟩,⟨(R u93 Z1532 93),Z5576,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2588 49),Z6116,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3618,(R Z7208 u44 44),Z3618,Z3618⟩⟩,⟨⟨(R Z904 u20 20),Z5173,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u98 Z1848 98),Z5662,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2820,Z6352,Z2820,Z2820⟩,⟨Z3852,(R Z7614 u44 44),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4377,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,(R Z5410 u20 20),Z1155,Z1155⟩,⟨Z2230,Z5773,Z2230,Z2230⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6636 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4575 u56 56),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1404,(R Z5505 u56 56),Z1404,Z1404⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z5984 u88 88),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3375,(R Z6951 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5109,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1580 93),Z5598,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2682 49),Z6162,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3691,Z7311,Z3691,Z3691⟩⟩,⟨⟨Z936,(R Z5317 u20 20),Z936,Z936⟩,⟨(R Z1948 u46 46),(R Z5681 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u116 116),Z6392,(R (R (R Z2892 u88 88) u104 104) u116 116),(R (R (R Z2892 u88 88) u104 104) u116 116)⟩,⟨Z3882,(R (R Z7769 u44 44) u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4438 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),Z5433,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2279,Z5806,Z2279,Z2279⟩,⟨Z3209,(R (R Z6672 u64 64) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z314 15),Z4655,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1484 93),Z5526,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),Z6024,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,Z7054,Z3488,Z3488⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5129,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u98 Z1751 98),Z5619,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2762,(R Z6208 u44 44),Z2762,Z2762⟩,⟨Z3738,Z7497,Z3738,Z3738⟩⟩,⟨⟨Z983,(R Z5340 u20 20),Z983,Z983⟩,⟨Z1999,(R Z5704 u56 56),Z1999,Z1999⟩,⟨(R u124 Z2975 124),Z6436,(R u124 Z2975 124),(R u124 Z2975 124)⟩,⟨Z4151,(R (R (R Z7807 u64 64) u104 104) u116 116),Z4151,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4477,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),(R Z5456 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2322 109),(R (R Z5833 u56 56) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3295 124),(R Z6725 u116 116),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4719 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,(R Z5547 u56 56),Z1500,Z1500⟩,⟨(R u49 Z2527 49),(R Z6070 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3542,(R Z7138 u44 44),Z3542,Z3542⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z5150,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1789,Z5641,Z1789,Z1789⟩,⟨Z2781,(R Z6262 u104 104),Z2781,Z2781⟩,⟨Z3795,(R Z7541 u104 104),Z3795,Z3795⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5361 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2115 109),Z5724,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3015,(R Z6482 u88 88),Z3015,Z3015⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4330,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R (R Z5391 u20 20) u103 103),Z1140,Z1140⟩,⟨Z2189,(R Z5749 u56 56),Z2189,Z2189⟩,⟨(R u124 Z3079 124),(R (R Z6604 u44 44) u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4535,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1365 28),(R Z5486 u103 103),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5954,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3327,(R Z6859 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z504,Z5096,Z504,Z504⟩,⟨(R u93 Z1536 93),(R Z5582 u56 56),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2612 113),(R Z6124 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3645,(R Z7259 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z920,(R Z5179 u56 56),Z920,Z920⟩,⟨Z1871,Z5667,Z1871,Z1871⟩,⟨(R Z2834 u103 103),Z6368,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3861,(R Z7655 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4399,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1164,(R Z5417 u20 20),Z1164,Z1164⟩,⟨Z2236,Z5782,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6644 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z283,Z4603,Z283,Z283⟩,⟨(R Z1409 u92 92),(R Z5513 u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6000 u104 104),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3451,(R Z6973 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z558,Z5114,Z558,Z558⟩,⟨(R u93 Z1592 93),Z5603,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2714 113),Z6170,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3707,(R Z7324 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5323 u20 20) u56 56),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u98 Z1967 98),(R Z5686 u103 103),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2921 113),(R Z6404 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z4126 u20 20),(R (R Z7776 u44 44) u116 116),(R Z4126 u20 20),(R Z4126 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4447,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,(R Z5439 u56 56),Z1203,Z1203⟩,⟨(R Z2290 u76 76),(R Z5813 u56 56),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3235 u64 64),Z6682,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z323 u8 8),Z4671,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1488 93),Z5531,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),Z6032,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,Z7086,Z3495,Z3495⟩⟩,⟨⟨Z688,(R Z5134 u56 56),Z688,Z688⟩,⟨(R u98 Z1757 98),(R Z5625 u103 103),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2769,Z6222,Z2769,Z2769⟩,⟨Z3758,(R (R Z7505 u44 44) u88 88),Z3758,Z3758⟩⟩,⟨⟨Z1018,(R Z5346 u20 20),Z1018,Z1018⟩,⟨Z2032,Z5710,Z2032,Z2032⟩,⟨(R u124 Z2983 124),(R Z6448 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨(R Z4159 u103 103),(R (R (R Z7822 u44 44) u64 64) u116 116),(R Z4159 u103 103),(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨Z141,Z4495,Z141,Z141⟩,⟨(R u28 Z1322 28),(R Z5460 u56 56),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2326 109),Z5845,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3299,(R Z6758 u116 116),Z3299,Z3299⟩⟩,⟨⟨(R u65 Z447 65),(R Z5076 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),Z5554,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6078 u116 116),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3550,(R Z7154 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z819 80),Z5156,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5646,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2785,(R Z6268 u44 44),Z2785,Z2785⟩,⟨Z3813,(R (R Z7545 u64 64) u104 104),Z3813,Z3813⟩⟩,⟨⟨Z1091,(R (R Z5365 u20 20) u103 103),Z1091,Z1091⟩,⟨(R u109 Z2128 109),(R (R Z5728 u56 56) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3023 u60 60),(R Z6572 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R Z4266 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1145 u88 88),(R (R Z5396 u20 20) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2209,(R Z5761 u103 103),Z2209,Z2209⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z6612 u104 104),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z256,Z4545,Z256,Z256⟩,⟨Z1374,Z5493,Z1374,Z1374⟩,⟨(R u45 Z2396 45),Z5962,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3337,(R Z6865 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R Z508 u76 76),Z5101,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5588,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2616 113),(R Z6140 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3668,(R (R Z7272 u44 44) u116 116),Z3668,Z3668⟩⟩,⟨⟨Z925,Z5185,Z925,Z925⟩,⟨(R u109 Z1906 109),(R Z5672 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2838 u103 103),(R Z6378 u116 116),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3874,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4414,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1174,Z5422,Z1174,Z1174⟩,⟨Z2240,(R Z5791 u103 103),Z2240,Z2240⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6654 u116 116),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4627 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u28 Z1414 28),(R Z5517 u56 56),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2482 u104 104),(R Z6008 u116 116),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3456,Z7004,Z3456,Z3456⟩⟩,⟨⟨(R Z562 u76 76),Z5118,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u80 Z1642 80),(R Z5609 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2734,Z6182,Z2734,Z2734⟩,⟨Z3716,(R (R Z7371 u104 104) u116 116),Z3716,Z3716⟩⟩,⟨⟨Z969,(R Z5329 u20 20),Z969,Z969⟩,⟨Z1978,Z5693,Z1978,Z1978⟩,⟨Z2942,(R Z6420 u104 104),Z2942,Z2942⟩,⟨Z4138,Z7789,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4454 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,Z5445,Z1254,Z1254⟩,⟨(R u109 Z2314 109),(R Z5822 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3259,Z6696,Z3259,Z3259⟩⟩,⟨⟨(R u72 Z380 72),Z4687,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1492 93),Z5536,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),Z6046,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,Z7090,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z5139,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5630 u103 103),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2773,Z6238,Z2773,Z2773⟩,⟨Z3763,(R Z7532 u44 44),Z3763,Z3763⟩⟩,⟨⟨(R (R Z1039 u92 92) u116 116),(R Z5351 u20 20),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5715,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u124 Z2987 124),(R (R Z6464 u88 88) u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩,⟨Z4167,Z7844,Z4167,Z4167⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4510,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1342,(R Z5465 u103 103),Z1342,Z1342⟩,⟨(R u109 Z2358 109),Z5852,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3304,(R Z6772 u44 44),Z3304,Z3304⟩⟩,⟨⟨Z465,(R Z5082 u20 20),Z465,Z465⟩,⟨(R u29 Z1508 29),(R Z5559 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6086,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3591,Z7175,Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5161 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5653,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2802,Z6278,Z2802,Z2802⟩,⟨Z3823,(R Z7555 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z1105,(R Z5372 u20 20),Z1105,Z1105⟩,⟨(R (R Z2159 u44 44) u46 46),Z5733,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 Z3030 124),(R Z6580 u116 116),(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R Z4278 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4369,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1151,(R (R Z5404 u20 20) u56 56),Z1151,Z1151⟩,⟨Z2223,(R Z5767 u103 103),Z2223,Z2223⟩,⟨(R u124 (R (R Z3103 u92 92) u116 116) 124),(R Z6624 u104 104),(R u124 (R (R Z3103 u92 92) u116 116) 124),(R u124 (R (R Z3103 u92 92) u116 116) 124)⟩⟩,⟨⟨(R Z269 u8 8),Z4551,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1400,(R Z5499 u56 56),Z1400,Z1400⟩,⟨(R u109 Z2411 109),Z5976,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3353,Z6887,Z3353,Z3353⟩⟩,⟨⟨Z512,Z5105,Z512,Z512⟩,⟨(R u29 Z1566 29),Z5593,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6148 u116 116),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3680,(R Z7291 u64 64),Z3680,Z3680⟩⟩,⟨⟨Z930,Z5192,Z930,Z930⟩,⟨Z1934,(R Z5676 u56 56),Z1934,Z1934⟩,⟨(R (R Z2888 u88 88) u116 116),Z6384,(R (R Z2888 u88 88) u116 116),(R (R Z2888 u88 88) u116 116)⟩,⟨Z3878,(R (R (R Z7672 u44 44) u64 64) u88 88),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4426,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1192,Z5429,Z1192,Z1192⟩,⟨(R u124 Z2271 124),Z5797,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3205,(R Z6662 u116 116),Z3205,Z3205⟩⟩,⟨⟨Z291,(R Z4643 u103 103),Z291,Z291⟩,⟨(R u29 Z1468 29),Z5522,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2493 49),Z6016,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3463,(R Z7017 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5123 u56 56),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5615,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,Z6200,Z2753,Z2753⟩,⟨Z3724,Z7492,Z3724,Z3724⟩⟩,⟨⟨Z979,(R Z5335 u20 20),Z979,Z979⟩,⟨Z1990,(R Z5698 u56 56),Z1990,Z1990⟩,⟨Z2963,(R Z6428 u116 116),Z2963,Z2963⟩,⟨Z4146,(R (R Z7801 u44 44) u104 104),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4467,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),(R Z5450 u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2318 109),(R Z5827 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3291 124),(R Z6708 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4703,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1496 93),Z5541,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,(R Z6054 u88 88),Z2522,Z2522⟩,⟨Z3527,(R Z7106 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z722,(R Z5144 u56 56),Z722,Z722⟩,⟨Z1783,(R Z5634 u56 56),Z1783,Z1783⟩,⟨Z2777,(R Z6246 u88 88),Z2777,Z2777⟩,⟨Z3771,Z7537,Z3771,Z3771⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5355 u20 20) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2084 45),Z5719,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2991,(R (R Z6472 u88 88) u116 116),Z2991,Z2991⟩,(R Z4175 u56 56)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4519,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1354 u92 92),Z5474,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2362 109),(R Z5858 u56 56),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3308 124),(R Z6799 u44 44),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u12 Z475 12),Z5088,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1528 93),(R Z5565 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2578 49),Z6096,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3613,Z7183,Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5167 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,Z5657,Z1828,Z1828⟩,⟨(R Z2810 u56 56),Z6288,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3843,(R (R Z7571 u44 44) u88 88),Z3843,Z3843⟩⟩,⟨⟨Z1112,(R Z5377 u20 20),Z1112,Z1112⟩,⟨Z2174,Z5738,Z2174,Z2174⟩,⟨(R u124 Z3034 124),Z6588,(R u124 Z3034 124),(R u124 Z3034 124)⟩,(R Z4295 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31377 ok31377)
