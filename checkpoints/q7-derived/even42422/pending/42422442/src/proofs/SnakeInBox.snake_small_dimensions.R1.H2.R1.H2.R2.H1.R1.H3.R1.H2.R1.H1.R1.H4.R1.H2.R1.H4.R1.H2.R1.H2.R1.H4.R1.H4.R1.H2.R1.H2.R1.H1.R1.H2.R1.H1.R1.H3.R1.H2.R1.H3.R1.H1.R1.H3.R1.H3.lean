import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s31983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033090115) (lf 91266445082662) (lf 57349)) (node (lf 3288719405) (lf 8855392017465150701620) (lf 3288719405) (lf 3288719405)) (node (lf 121510599237781) (lf 138003206307928) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056435) (lf 891813890819145742) (lf 2056435) (lf 2056435))) (node (node (lf 1006739467) (lf 138551351181436) (lf 140753863868464) (lf 1006739467)) (node (lf 106115288719541) (lf 123158993158220) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 140754334695542) (lf 15101305037) (lf 15101305037)) (node (lf 3391803) (lf 1098979474081218580) (lf 3391803) (lf 3391803))) (node (node (lf 98966046916740) (lf 116561118740564) (lf 1153051260133146692) (lf 98966046916740)) (node (lf 1630403) (lf 85221546786828) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 101164197412872) (lf 16040911047) (lf 16040911047)) (node (lf 3539327) (lf 1071939182068629526) (lf 3539327) (lf 3539327))) (node (node (lf 3288653861) (lf 1080958476085805100) (lf 3288653861) (lf 3288653861)) (node (lf 5302231115) (lf 1130494776941264932) (lf 5302231115) (lf 5302231115)) (node (lf 62129856946257) (lf 1098955282677366796) (lf 62129856946257) (lf 62129856946257)) (node (lf 123158389964846) (lf 891813892295540772) (lf 123158389964846) (lf 123158389964846)))) (node (node (node (lf 1335443) (lf 12886196368) (lf 1153056755678101542) (lf 1335443)) (node (lf 64324987297813) (lf 9298059833138968330294) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1130534361507938372) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640652350) (lf 1062927584633618446) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 112709673787525) (lf 123159530569812) (lf 1107994372333289542) (lf 112709673787525)) (node (lf 2056381) (lf 138546787303502) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942040) (lf 8781316786604770230280) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178833) (lf 972858889278717972) (lf 3178833) (lf 3178833))) (node (node (lf 5972877333) (lf 1135019266887614540) (lf 9003074066341757288518) (lf 5972877333)) (node (lf 7822338331541218279556) (lf 738675560569667598) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772246187) (lf 8707754990291166740488) (lf 15772246187) (lf 15772246187)) (node (lf 107213927727148) (lf 9076680872263355498518) (lf 107213927727148) (lf 107213927727148))) (node (node (lf 15772016811) (lf 123158188638254) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 1071946881670430756) (lf 130306960629957) (lf 130306960629957)) (node (lf 17181843694) (lf 8707754992490189996044) (lf 17181843694) (lf 17181843694)) (node (lf 123158390030390) (lf 8781541981979301953572) (lf 123158390030390) (lf 123158390030390)))) (node (node (node (lf 13221666949) (lf 1080958478233501740) (lf 1107993268392067120) (lf 13221666949)) (node (lf 134702859460757) (lf 1080973874617516104) (lf 134702859460757) (lf 134702859460757)) (node (lf 15034163412) (lf 10402725968) (lf 15034163412) (lf 15034163412)) (node (lf 3482023) (lf 9002686729286012026900) (lf 3482023) (lf 3482023))) (node (node (lf 96216999387271) (lf 954857689606422572) (lf 130854232637544) (lf 96216999387271)) (node (lf 499757) (lf 698139315229851656) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 738665108900970504) (lf 1990891) (lf 1990891)) (node (lf 3539291) (lf 140747421319188) (lf 3539291) (lf 3539291))) (node (node (lf 999903581552459926) (lf 7379481350381815316524) (lf 1099008059235991632) (lf 999903581552459926)) (node (lf 126457193447558) (lf 1130534357884059662) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507057823949) (lf 140746616012808) (lf 132507057823949) (lf 132507057823949)) (node (lf 116558836432963) (lf 9076770944255903072278) (lf 116558836432963) (lf 116558836432963))) (node (node (lf 130303739125925) (lf 95663283617838) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 1062940781927301158) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664576181) (lf 6051198666989325418510) (lf 139104664576181) (lf 139104664576181)) (node (lf 131954281152579) (lf 1071946878650482724) (lf 131954281152579) (lf 131954281152579)))) (node (node (node (lf 13355835527) (lf 1135006071808557108) (lf 118754235842608) (lf 13355835527)) (node (lf 101717107957927) (lf 138551351017558) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827019) (lf 1130538760896692312) (lf 1827019) (lf 1827019)) (node (lf 3309861) (lf 882786895388868628) (lf 3309861) (lf 3309861))) (node (node (lf 9731932296) (lf 98966650404916) (lf 1153030369411907652) (lf 9731932296)) (node (lf 12819292335) (lf 85221278810120) (lf 12819292335) (lf 12819292335)) (node (lf 15906676901) (lf 8781397851398063046664) (lf 15906676901) (lf 15906676901)) (node (lf 3506553) (lf 7969732112650693017622) (lf 3506553) (lf 3506553))) (node (node (lf 810742502000967812) (lf 105564659695660) (lf 1071986461069115496) (lf 810742502000967812)) (node (lf 48933166948361) (lf 137998642249748) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211023) (lf 738667307924226060) (lf 7584211023) (lf 7584211023)) (node (lf 918841537910636588) (lf 747687705076613156) (lf 918841537910636588) (lf 918841537910636588))) (node (node (lf 61026049810471) (lf 900825490670551092) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916691) (lf 138003205521456) (lf 14295916691) (lf 14295916691)) (node (lf 16577872102) (lf 7969732108252646506510) (lf 16577872102) (lf 16577872102)) (node (lf 1135019269370642508) (lf 1098969576328527910) (lf 1135019269370642508) (lf 1135019269370642508))))) (node (node (node (node (lf 1106053) (lf 131956428636227) (lf 140748629082150) (lf 1106053)) (node (lf 1466419) (lf 1135030263480287284) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 138004682702958) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436585663037500) (lf 1071957875914293262) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 11476787339) (lf 1080973871396290632) (lf 972885284000301124) (lf 11476787339)) (node (lf 12886417588) (lf 1008922878454431820) (lf 12886417588) (lf 12886417588)) (node (lf 16980353229) (lf 630578719991365640) (lf 16980353229) (lf 16980353229)) (node (lf 3178821) (lf 7969876226739257507860) (lf 3178821) (lf 3178821))) (node (node (lf 116560313360516) (lf 138551351296124) (lf 1071965570347958342) (lf 116560313360516)) (node (lf 97926681079912863791333380) (lf 1130511268005314572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 1107986672530669576) (lf 15503777959) (lf 15503777959)) (node (lf 98966986424372) (lf 891813891356016662) (lf 98966986424372) (lf 98966986424372))) (node (node (lf 7046832167) (lf 7379508373079091216430) (lf 7046832167) (lf 7046832167)) (node (lf 1679437) (lf 882795697320525860) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 101164465651724) (lf 62129856716849) (lf 62129856716849)) (node (lf 105565197197364) (lf 1062950678135930916) (lf 105565197197364) (lf 105565197197364)))) (node (node (node (lf 4630585349) (lf 116558836924500) (lf 118759604551728) (lf 4630585349)) (node (lf 11363716799950764670996) (lf 123157516763190) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 103367511405016791359471638) (lf 138001997496390) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141304224686305) (lf 9003074035555431710734) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 918813498284261508) (lf 131951059927126) (lf 129754720993360) (lf 918813498284261508)) (node (lf 2056383) (lf 123159530094676) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 6051207670890045292552) (lf 843877) (lf 843877)) (node (lf 3391829) (lf 1098959680724140052) (lf 3391829) (lf 3391829))) (node (node (lf 172041) (lf 131951999451214) (lf 1153055658313941062) (lf 172041)) (node (lf 1630279) (lf 85221681004558) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 74773770665992) (lf 68727060930637) (lf 68727060930637)) (node (lf 107214464598068) (lf 8707754997987748134934) (lf 107214464598068) (lf 107214464598068))) (node (node (lf 26941055082509) (lf 900815588220796974) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 91269867372582) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662547) (lf 1062926485121794060) (lf 16443662547) (lf 16443662547)) (node (lf 112163072270412) (lf 972867685371740196) (lf 112163072270412) (lf 112163072270412)))) (node (node (node (lf 4764803079) (lf 95667175931950) (lf 108858631045168) (lf 4764803079)) (node (lf 9002857885867424759956) (lf 1080976073640771660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 130852286480464) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 828752501322055700) (lf 3178765) (lf 3178765))) (node (node (lf 6420178585566483398790) (lf 105564794503214) (lf 1108015263054217324) (lf 6420178585566483398790)) (node (lf 12953559213) (lf 747682759421771784) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 7969732104954111623176) (lf 1990819) (lf 1990819)) (node (lf 3342691) (lf 1153051256911921172) (lf 3342691) (lf 3342691))) (node (node (lf 319523) (lf 1008901985585709100) (lf 1108016358136594512) (lf 319523)) (node (lf 57729259987013) (lf 140754333843470) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057627309) (lf 9076870015751124008968) (lf 132507057627309) (lf 132507057627309)) (node (lf 15033720990) (lf 1107967979624923158) (lf 15033720990) (lf 15033720990))) (node (node (lf 130303739076749) (lf 954858784286212142) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 1130537658029604902) (lf 62127843434573) (lf 62127843434573)) (node (lf 134705544077493) (lf 6124994650483552600078) (lf 134705544077493) (lf 134705544077493)) (node (lf 109964249645128) (lf 9076861023945032040484) (lf 109964249645128) (lf 109964249645128)))) (node (node (node (lf 7305658333200028598407) (lf 100065222443062) (lf 129749620686896) (lf 7305658333200028598407)) (node (lf 105015777091735) (lf 7822338331533634011208) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056403) (lf 138004682096744) (lf 2056403) (lf 2056403)) (node (lf 3457325) (lf 81370840170516) (lf 3457325) (lf 3457325))) (node (node (lf 14161191059) (lf 105565331374134) (lf 1098986069003206724) (lf 14161191059)) (node (lf 141300197728441) (lf 1071941932593037320) (lf 141300197728441) (lf 141300197728441)) (node (lf 1099008066820014244) (lf 891787497708060680) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375485) (lf 1153011674626949142) (lf 3375485) (lf 3375485))) (node (node (lf 8412526040113556504708) (lf 8855337969871575646252) (lf 1099009158747635816) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 1130534358286712852) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449731119) (lf 7969732107153134878732) (lf 7449731119) (lf 7449731119)) (node (lf 1080971124496269356) (lf 1153012775078117412) (lf 1080971124496269356) (lf 1080971124496269356))) (node (node (lf 96218744414351) (lf 1135012671294242868) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610181) (lf 138004547862576) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577773750) (lf 9076536752677232869390) (lf 16577773750) (lf 16577773750)) (node (lf 15033024579) (lf 101166210678822) (lf 15033024579) (lf 15033024579))))) (node (node (node (node (lf 1597573) (lf 138553499082876) (lf 1071947978162110502) (lf 1597573)) (node (lf 12148170899) (lf 123158188703798) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 1130512371275055172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224719085) (lf 891790796914212878) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1155085) (lf 123158993698892) (lf 1107993272821661764) (lf 1155085)) (node (lf 516147) (lf 1080987069562355788) (lf 516147) (lf 516147)) (node (lf 778327) (lf 6124985639985762959368) (lf 778327) (lf 778327)) (node (lf 3162439) (lf 9076680871163843870740) (lf 3162439) (lf 3162439))) (node (node (lf 100615985488007) (lf 109961766682696) (lf 972886378143219782) (lf 100615985488007)) (node (lf 112713432342661) (lf 85221547245580) (lf 112713432342661) (lf 112713432342661)) (node (lf 925801) (lf 7969876220142187741192) (lf 925801) (lf 925801)) (node (lf 112163273441356) (lf 1062950677196406806) (lf 112163273441356) (lf 112163273441356))) (node (node (lf 7046733833) (lf 819750794927980590) (lf 7046733833) (lf 7046733833)) (node (lf 59928820162573) (lf 90170356006948) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129454063665) (lf 1098979473544347660) (lf 62129454063665) (lf 62129454063665)) (node (lf 123157383241780) (lf 882795692287361060) (lf 123157383241780) (lf 123157383241780)))) (node (node (node (lf 9463472261) (lf 138549069480060) (lf 134152767569968) (lf 9463472261)) (node (lf 134702322573477) (lf 123157516828726) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106603593) (lf 1062958374113345606) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304157569248) (lf 1153052356020912142) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1171471) (lf 1135039057157390448) (lf 17181376592) (lf 1171471)) (node (lf 1400987) (lf 9298239993616737894484) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 675614716265152520) (lf 1925349) (lf 1925349)) (node (lf 3408215) (lf 8707836061681529323540) (lf 3408215) (lf 3408215))) (node (node (lf 1302683) (lf 1080980469405581396) (lf 1071975465952673872) (lf 1302683)) (node (lf 98531217785703672605851654) (lf 891797947900542990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016382146554406048989228) (lf 140746615816200) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 13087801502) (lf 82470352060438) (lf 13087801502) (lf 13087801502))) (node (node (lf 59926403915789) (lf 9298059828740921819182) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097415308) (lf 1130511269750145062) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224480056519836713138) (lf 1071933684510949388) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 116561118781524) (lf 1107975676206120996) (lf 116561118781524) (lf 116561118781524)))) (node (node (node (lf 4764917767) (lf 105565197041716) (lf 140750776483888) (lf 4764917767)) (node (lf 1499191) (lf 131954281152590) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 135250333057104) (lf 680011) (lf 680011)) (node (lf 3244303) (lf 9002749779680795328532) (lf 3244303) (lf 3244303))) (node (node (lf 783713206245908614) (lf 95668115521582) (lf 1108019661100728436) (lf 783713206245908614)) (node (lf 16980091053) (lf 138001058430984) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 9076536749378697986056) (lf 7852597349) (lf 7852597349)) (node (lf 3375473) (lf 9076897043945958047764) (lf 3375473) (lf 3375473))) (node (node (lf 1400995) (lf 9297969755648862617644) (lf 1062968266563846232) (lf 1400995)) (node (lf 44535120453641) (lf 1130494775867523092) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127393965) (lf 7305577262904345001996) (lf 139104127393965) (lf 139104127393965)) (node (lf 138549405139068) (lf 9076897045045469675542) (lf 138549405139068) (lf 138549405139068))) (node (node (lf 1062944631225090188) (lf 123156979957806) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513254010252525640) (lf 16845832240) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1103514964915290292) (lf 9076473702282449567758) (lf 1103514964915290292) (lf 1103514964915290292)) (node (lf 112161125417036) (lf 101166210220070) (lf 112161125417036) (lf 112161125417036)))) (node (node (node (lf 110510650499205) (lf 1080963975791640630) (lf 17180721200) (lf 110510650499205)) (node (lf 135802102669463) (lf 1008922878185996360) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956932425629850) (lf 17181925480) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375413) (lf 1107966880112836628) (lf 3375413) (lf 3375413))) (node (node (lf 7748434236364146507923) (lf 954863187164561462) (lf 8707836088069808390212) (lf 7748434236364146507923)) (node (lf 140750441922748) (lf 140747891343368) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 1062924286098276360) (lf 7047274567) (lf 7047274567)) (node (lf 3473789) (lf 9076545764274534137878) (lf 3473789) (lf 3473789))) (node (node (lf 100617059360903) (lf 8855355984270085161004) (lf 9076870070726705397868) (lf 100617059360903)) (node (lf 119310502125705) (lf 747682760361295894) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957436268774) (lf 9076545758776975998988) (lf 131957436268774) (lf 131957436268774)) (node (lf 819750800632234030) (lf 90165322580004) (lf 819750800632234030) (lf 819750800632234030))) (node (node (lf 131404458746023) (lf 8855337974269622157364) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632900) (lf 135250333057072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986815065) (lf 747675608838094862) (lf 7986815065) (lf 7986815065)) (node (lf 138546787237955) (lf 882796793409601574) (lf 138546787237955) (lf 138546787237955))))) (node (node (node (node (lf 1597575) (lf 94568604368940) (lf 9076861025044543668262) (lf 1597575)) (node (lf 16308920467) (lf 900819986267308086) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 107762542248004) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345000124) (lf 78072305549326) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 95117487743115) (lf 15033565262) (lf 108864000032838) (lf 95117487743115)) (node (lf 1564861) (lf 1080980466318344270) (lf 1564861) (lf 1564861)) (node (lf 141302345490649) (lf 666607517010395144) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457357) (lf 891794097059708948) (lf 3457357) (lf 3457357))) (node (node (lf 100065692762246) (lf 112160789872716) (lf 1071965570348154950) (lf 100065692762246)) (node (lf 125908377247941) (lf 1071941932861472780) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726091) (lf 1153029265873731592) (lf 15906726091) (lf 15906726091)) (node (lf 15033983120) (lf 7305793441184017317910) (lf 15033983120) (lf 15033983120))) (node (node (lf 11745468587) (lf 918839888777412654) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 90170356203556) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419363565) (lf 882782499758440460) (lf 141303419363565) (lf 141303419363565)) (node (lf 1135006073083625524) (lf 1153029267752779812) (lf 1135006073083625524) (lf 1135006073083625524)))) (node (node (node (lf 10000375941) (lf 918828891647868972) (lf 107757508788272) (lf 10000375941)) (node (lf 134702859493557) (lf 918844288031883336) (lf 134702859493557) (lf 134702859493557)) (node (lf 729175) (lf 1130537660177088582) (lf 729175) (lf 729175)) (node (lf 141303352131776) (lf 675621313334919188) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1216014783430647814) (lf 105564660285484) (lf 1098997068683182168) (lf 1216014783430647814)) (node (lf 1548349) (lf 698134917183275016) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 8781325793804024987656) (lf 1925351) (lf 1925351)) (node (lf 3391835) (lf 1062930883168501780) (lf 3391835) (lf 3391835))) (node (node (lf 1279072875734794252) (lf 138549069316182) (lf 134148204068944) (lf 1279072875734794252)) (node (lf 126457260597442) (lf 85221681463310) (lf 126457260597442) (lf 126457260597442)) (node (lf 139104127639757) (lf 1062924286098735112) (lf 139104127639757) (lf 139104127639757)) (node (lf 112160789856323) (lf 140747555340310) (lf 112160789856323) (lf 112160789856323))) (node (node (lf 90673421238059478307651596) (lf 1008918478394589230) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61029271347279) (lf 972868789379727398) (lf 61029271347279) (lf 61029271347279)) (node (lf 8389566549) (lf 9076861010750892507148) (lf 8389566549) (lf 8389566549)) (node (lf 15033958563) (lf 9002983975657512042532) (lf 15033958563) (lf 15033958563)))) (node (node (node (lf 11208302727) (lf 954862086713409588) (lf 130849266335792) (lf 11208302727)) (node (lf 11437512784544503578646) (lf 1080980471687282772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810635) (lf 1062968269717995608) (lf 1810635) (lf 1810635)) (node (lf 3391773) (lf 8781397857995132813332) (lf 3391773) (lf 3391773))) (node (node (lf 79724123619464) (lf 105565197156404) (lf 891820485338775620) (lf 79724123619464)) (node (lf 516143) (lf 1130512367248523272) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 7305658325498614562824) (lf 7852564549) (lf 7852564549)) (node (lf 3375481) (lf 738672805482364950) (lf 3375481) (lf 3375481))) (node (node (lf 88255274414894044026257412) (lf 8855256905078282829868) (lf 9076861052532334362712) (lf 88255274414894044026257412)) (node (lf 48933703852101) (lf 891797948303196180) (lf 48933703852101) (lf 48933703852101)) (node (lf 9298240007368015970476) (lf 7305586270103599759372) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 810742501865848876) (lf 828753601907441700) (lf 810742501865848876) (lf 810742501865848876))) (node (node (lf 1433647) (lf 1135030263077634094) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 138001997414448) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 828752500919402510) (lf 974903) (lf 974903)) (node (lf 123158993141827) (lf 972868784883105830) (lf 123158993141827) (lf 123158993141827)))) (node (node (node (lf 109960357789828) (lf 116561118625876) (lf 140753326932016) (lf 109960357789828)) (node (lf 7010591510958326464662) (lf 1135030264822464584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369933) (lf 1130537662861443182) (lf 8389369933) (lf 8389369933)) (node (lf 3359031) (lf 101165002522644) (lf 3359031) (lf 3359031))) (node (node (lf 5704687637) (lf 1135007172259708982) (lf 1107993268392362052) (lf 5704687637)) (node (lf 581699) (lf 738675560435449868) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 882806691161735176) (lf 7986798663) (lf 7986798663)) (node (lf 3408255) (lf 82468741185558) (lf 3408255) (lf 3408255))) (node (node (lf 1035927981531652258) (lf 1080958476085739564) (lf 1153055660998295662) (lf 1035927981531652258)) (node (lf 110514207752328) (lf 1062934734277804054) (lf 110514207752328) (lf 110514207752328)) (node (lf 131957436235950) (lf 972854491231944716) (lf 131957436235950) (lf 131957436235950)) (node (lf 107214061289518) (lf 1071946878650023972) (lf 107214061289518) (lf 107214061289518))) (node (node (lf 1071952929991475342) (lf 9298077846437966217268) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307530437) (lf 138001864130628) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716105818200) (lf 78072305287182) (lf 206716105818200) (lf 206716105818200)) (node (lf 1080980466318344259) (lf 8781541983078813581350) (lf 1080980466318344259) (lf 1080980466318344259)))))) (node (node (node (node (node (lf 90117) (lf 15033983062) (lf 1062940778772955174) (lf 90117)) (node (lf 62125695688749) (lf 123157382610996) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771141) (lf 12349300840) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056427) (lf 101164599869454) (lf 2056427) (lf 2056427))) (node (node (lf 9597722763) (lf 109960827093064) (lf 140753998102576) (lf 9597722763)) (node (lf 105565532897460) (lf 1080976068271784012) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980386013) (lf 6124949611188743929864) (lf 16980386013) (lf 16980386013)) (node (lf 3522875) (lf 1107986673335975956) (lf 3522875) (lf 3522875))) (node (node (lf 116558232961156) (lf 12886196310) (lf 972886377069412422) (lf 116558232961156)) (node (lf 1663171) (lf 137998104920076) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1062950676256882696) (lf 16040911015) (lf 16040911015)) (node (lf 13087522960) (lf 1107967979624464406) (lf 13087522960) (lf 13087522960))) (node (node (lf 2617548809) (lf 1135001672419557420) (lf 2617548809) (lf 2617548809)) (node (lf 15772262603) (lf 90170355744804) (lf 15772262603) (lf 15772262603)) (node (lf 62129856946225) (lf 1107962482066325516) (lf 62129856946225) (lf 62129856946225)) (node (lf 1080959579020197934) (lf 101166076264484) (lf 1080959579020197934) (lf 1080959579020197934)))) (node (node (node (lf 1597587) (lf 109961767157832) (lf 107764488110128) (lf 1597587)) (node (lf 11363464594523139899412) (lf 7822338321638029361206) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103367511432038939215151174) (lf 1130537660042870852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640521278) (lf 1071934784022577166) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 112711552868493) (lf 1080980468466057300) (lf 140750777417798) (lf 112711552868493)) (node (lf 1564851) (lf 131956428636238) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 9002677715489687502856) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211601) (lf 81370840432660) (lf 3211601) (lf 3211601))) (node (node (lf 188425) (lf 116558836432974) (lf 9076861042636729712710) (lf 188425)) (node (lf 8412634141899923931268) (lf 1130493675953225742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023324234301610) (lf 9076689871766028861448) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 95668451655726) (lf 1153029266813255702) (lf 95668451655726) (lf 95668451655726))) (node (node (lf 8633859947400709554314) (lf 1080969475363045422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 1130537657895387172) (lf 121509793800333) (lf 121509793800333)) (node (lf 17181843692) (lf 1153030365653811212) (lf 17181843692) (lf 17181843692)) (node (lf 1080963977066709046) (lf 9002902910864219226148) (lf 1080963977066709046) (lf 1080963977066709046)))) (node (node (node (lf 13221798021) (lf 1135001673762045996) (lf 140750642249776) (lf 13221798021)) (node (lf 134702322458773) (lf 1135017070146060360) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564360392) (lf 16845176912) (lf 14564360392) (lf 14564360392)) (node (lf 3514795) (lf 9076473705580984451092) (lf 3514795) (lf 3514795))) (node (node (lf 96217938927759) (lf 123156846329900) (lf 134152767570024) (lf 96217938927759)) (node (lf 8389107757) (lf 698140414741495816) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 828752500516749320) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 8781713109969049321492) (lf 3318163) (lf 3318163))) (node (node (lf 999903581552459918) (lf 7527055302971760164908) (lf 1108015258624950352) (lf 999903581552459918)) (node (lf 1646665) (lf 1098963530759962638) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 9003074032256896827400) (lf 132507057823917) (lf 132507057823917)) (node (lf 116561320067156) (lf 1153040261929697302) (lf 116561320067156) (lf 116561320067156))) (node (node (lf 130303739125901) (lf 123156979892270) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 1130533259983028262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134706483601589) (lf 828743704826249230) (lf 134706483601589) (lf 134706483601589)) (node (lf 138551351337084) (lf 1098968476817358884) (lf 138551351337084) (lf 138551351337084)))) (node (node (node (lf 11208417415) (lf 105565331259446) (lf 1062968266563715120) (lf 11208417415)) (node (lf 101717107957911) (lf 131956429291632) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056415) (lf 129752774836328) (lf 2056415) (lf 2056415)) (node (lf 3162407) (lf 891794094777827348) (lf 3162407) (lf 3162407))) (node (node (lf 1543675923) (lf 123157383200820) (lf 972885277557784644) (lf 1543675923)) (node (lf 12819292319) (lf 137997836943368) (lf 12819292319) (lf 12819292319)) (node (lf 16443547845) (lf 9002758780282980319240) (lf 16443547845) (lf 16443547845)) (node (lf 3539321) (lf 738672809240461334) (lf 3539321) (lf 3539321))) (node (node (lf 1026919682631049378) (lf 123158188621868) (lf 1099008059235991656) (lf 1026919682631049378)) (node (lf 57729259970569) (lf 1062934734143586324) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584210991) (lf 828752500785184780) (lf 7584210991) (lf 7584210991)) (node (lf 94568939372588) (lf 8781397866791225835556) (lf 94568939372588) (lf 94568939372588))) (node (node (lf 61026049777679) (lf 954868686199095348) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 10402725936) (lf 16309182611) (lf 16309182611)) (node (lf 135805928259766) (lf 738668411193950222) (lf 135805928259766) (lf 135805928259766)) (node (lf 116553870327875) (lf 1107976775717486630) (lf 116553870327875) (lf 116553870327875))))) (node (node (node (node (lf 1138821) (lf 131956429316208) (lf 972868785957175334) (lf 1138821)) (node (lf 3691421747) (lf 9298239976024551850036) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 138005085356148) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436585662906428) (lf 1098979473678565390) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 13624270987) (lf 1135017066924834888) (lf 107764488405060) (lf 13624270987)) (node (lf 516157) (lf 8855392030659290234956) (lf 516157) (lf 516157)) (node (lf 1135030266232471756) (lf 630578721601978376) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3195205) (lf 882786897804951572) (lf 3195205) (lf 3195205))) (node (node (lf 1237015) (lf 918844285750181960) (lf 1098987168514834502) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 891797947766325260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720617126) (lf 140749837500424) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 12886237328) (lf 101165136740374) (lf 12886237328) (lf 12886237328))) (node (node (lf 7046750217) (lf 810743595673223214) (lf 7046750217) (lf 7046750217)) (node (lf 44535388921925) (lf 1130511269615927332) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722695761) (lf 972878683977744396) (lf 62129722695761) (lf 62129722695761)) (node (lf 98966985883700) (lf 1098979475154960420) (lf 98966985883700) (lf 98966985883700)))) (node (node (node (lf 4630618117) (lf 10604380246) (lf 12348882992) (lf 4630618117)) (node (lf 101716973740197) (lf 1080963973643878454) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215052822) (lf 1130522267014070342) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224686273) (lf 9076861011850404134926) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 918828891648401546) (lf 138548129792086) (lf 130854232637520) (lf 918828891648401546)) (node (lf 1466539) (lf 1080980466318360660) (lf 1466539) (lf 1466539)) (node (lf 876647) (lf 675614714117668872) (lf 876647) (lf 876647)) (node (lf 3424597) (lf 1107966880113098772) (lf 3424597) (lf 3424597))) (node (node (lf 729109) (lf 138549069316174) (lf 1153056757825585222) (lf 729109)) (node (lf 47834058006599) (lf 137998239137806) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930605) (lf 1062924286098538504) (lf 68727060930605) (lf 68727060930605)) (node (lf 100066161877046) (lf 9076689879462610255894) (lf 100066161877046) (lf 100066161877046))) (node (node (lf 59926672416805) (lf 900815588757667886) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062962225558880396) (lf 137999849750566) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662515) (lf 140746884251660) (lf 16443662515) (lf 16443662515)) (node (lf 12886237262) (lf 90166933454884) (lf 12886237262) (lf 12886237262)))) (node (node (node (lf 1543626759) (lf 95667175997486) (lf 1062958370958917680) (lf 1543626759)) (node (lf 9002839869819446395028) (lf 116561118134350) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761939) (lf 138004682096720) (lf 761939) (lf 761939)) (node (lf 3195149) (lf 7305649324896429572116) (lf 3195149) (lf 3195149))) (node (node (lf 711647915559436422) (lf 900815593589506094) (lf 140753327554668) (lf 711647915559436422)) (node (lf 16980123837) (lf 1130494775062216712) (lf 16980123837) (lf 16980123837)) (node (lf 1597603) (lf 738665112659066888) (lf 1597603) (lf 1597603)) (node (lf 3195245) (lf 9003083046053221351444) (lf 3195245) (lf 3195245))) (node (node (lf 417827) (lf 7527082324569524437036) (lf 140753461166160) (lf 417827)) (node (lf 40136939708425) (lf 698140415546802196) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590605) (lf 1153056753664835592) (lf 139104127590605) (lf 139104127590605)) (node (lf 15033983134) (lf 140747555536918) (lf 15033983134) (lf 15033983134))) (node (node (lf 130304812884109) (lf 1008922876441165870) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434569) (lf 1130538757541249062) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135041812513980628) (lf 675618012652552206) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 954873085252239432) (lf 9076870031144286797860) (lf 954873085252239432) (lf 954873085252239432)))) (node (node (node (lf 1122313) (lf 954863186225037366) (lf 130849266532400) (lf 1122313)) (node (lf 135802505339063) (lf 8855355999663247949896) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728667) (lf 138005084799080) (lf 1728667) (lf 1728667)) (node (lf 3359023) (lf 1062930883168043028) (lf 3359023) (lf 3359023))) (node (node (lf 12013723795) (lf 900819991636017206) (lf 1107993268392165444) (lf 12013723795)) (node (lf 106115624304824) (lf 1130534357481406472) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 74772159791112) (lf 1892455) (lf 1892455)) (node (lf 3391869) (lf 747680004737122326) (lf 3391869) (lf 3391869))) (node (node (lf 1368103) (lf 918828887218683948) (lf 1108016358136594536) (lf 1368103)) (node (lf 57730333745161) (lf 1098963531162615828) (lf 57730333745161) (lf 57730333745161)) (node (lf 110620845065368920025317422) (lf 738667311682322444) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1135001675037114412) (lf 101166076002340) (lf 1135001675037114412) (lf 1135001675037114412))) (node (node (lf 131403384971431) (lf 7527172400960118521908) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972254741) (lf 138004682096688) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805928259766) (lf 1153011674090078222) (lf 135805928259766) (lf 135805928259766)) (node (lf 131948912164899) (lf 1062950678270148646) (lf 131948912164899) (lf 131948912164899))))) (node (node (node (node (lf 1138823) (lf 1135039058432458864) (lf 1098969576328986662) (lf 1138823)) (node (lf 16308936883) (lf 1080969475899916342) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 107762542051396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224653533) (lf 7969885230639977381902) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5167489035) (lf 1080976070419546188) (lf 140750643200068) (lf 5167489035)) (node (lf 516139) (lf 1135030265090900044) (lf 516139) (lf 516139)) (node (lf 778319) (lf 666607514862911496) (lf 778319) (lf 778319)) (node (lf 3211591) (lf 1153029266679037972) (lf 3211591) (lf 3211591))) (node (node (lf 819742003734659206) (lf 123158725378120) (lf 8781623065464292442182) (lf 819742003734659206)) (node (lf 125908377215173) (lf 137998105378828) (lf 125908377215173) (lf 125908377215173)) (node (lf 860233) (lf 882780300735184904) (lf 860233) (lf 860233)) (node (lf 13087408206) (lf 1071957876451164182) (lf 13087408206) (lf 13087408206))) (node (node (lf 7046832137) (lf 7822239238048180518958) (lf 7046832137) (lf 7046832137)) (node (lf 59928551661581) (lf 137999715794980) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488510992464) (lf 1107986672799105036) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 123157382455348) (lf 7969876235535350530084) (lf 123157382455348) (lf 123157382455348)))) (node (node (node (lf 10000343173) (lf 810742500590780460) (lf 135252279214128) (lf 10000343173)) (node (lf 134702322573461) (lf 1080963973643943990) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401685) (lf 1130533262130511942) (lf 5973401685) (lf 5973401685)) (node (lf 141304157569216) (lf 1153056754067488782) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1215997189164187654) (lf 783720903766032428) (lf 118759604682840) (lf 1215997189164187654)) (node (lf 2056363) (lf 131956428636246) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 7969669054559328321544) (lf 1990885) (lf 1990885)) (node (lf 3424599) (lf 8781623037976501747732) (lf 3424599) (lf 3424599))) (node (node (lf 1269907) (lf 1135023664934125652) (lf 1108004263508508752) (lf 1269907)) (node (lf 98531217821732469624815622) (lf 1130512367651176462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091627) (lf 972852293282758664) (lf 139104396091627) (lf 139104396091627)) (node (lf 109962102816840) (lf 1062931982679932950) (lf 109962102816840) (lf 109962102816840))) (node (node (lf 90671650296583557193433100) (lf 918829986730311726) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523139655) (lf 1130512369261789222) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 1107962482066784268) (lf 2007157) (lf 2007157)) (node (lf 116561118134339) (lf 972867686445547556) (lf 116561118134339) (lf 116561118134339)))) (node (node (node (lf 4765048839) (lf 900818891184865332) (lf 118753162035248) (lf 4765048839)) (node (lf 65424633258023) (lf 138551351017550) (lf 65424633258023) (lf 65424633258023)) (node (lf 1558297154291384394) (lf 138005219033168) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3326223) (lf 9076536755975767752724) (lf 3326223) (lf 3326223))) (node (node (lf 783713206178758790) (lf 123156980547630) (lf 140753998643318) (lf 783713206178758790)) (node (lf 1564735) (lf 882790748243132424) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 1153011673687425032) (lf 7047258181) (lf 7047258181)) (node (lf 3457393) (lf 1153055654958497812) (lf 3457393) (lf 3457393))) (node (node (lf 1466531) (lf 7379517379178834346028) (lf 1071975465952804952) (lf 1466531)) (node (lf 57730333745223) (lf 85222083657748) (lf 57730333745223) (lf 57730333745223)) (node (lf 9298240007368016167116) (lf 666609716033650700) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 138549069316163) (lf 1153055655092715542) (lf 138549069316163) (lf 138549069316163))) (node (node (lf 1062952877763674252) (lf 1080959575597432878) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396716465226540220488) (lf 107762541953072) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1135041811574325428) (lf 1153003977508569102) (lf 1135041811574325428) (lf 1135041811574325428)) (node (lf 112163272900684) (lf 882796790993518630) (lf 112163272900684) (lf 112163272900684)))) (node (node (node (lf 79174032212100) (lf 109964048859208) (lf 1071986461069115440) (lf 79174032212100)) (node (lf 100617327796375) (lf 8855392028460266979400) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820749) (lf 1071986464089030764) (lf 6241820749) (lf 6241820749)) (node (lf 3391797) (lf 140747420860436) (lf 3391797) (lf 3391797))) (node (node (lf 1220629) (lf 100066162032694) (lf 1062957271447568452) (lf 1220629)) (node (lf 140750441922744) (lf 698136016963354636) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 1071931485487235080) (lf 7047274535) (lf 7047274535)) (node (lf 3506557) (lf 1153012774138593302) (lf 3506557) (lf 3506557))) (node (node (lf 127005875364007) (lf 954857684640317484) (lf 1153052362329145452) (lf 127005875364007)) (node (lf 119310502109321) (lf 85222217875478) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080995317913796782) (lf 882782497342357516) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 105564794544174) (lf 972867685371478052) (lf 105564794544174) (lf 105564794544174))) (node (node (lf 131403384938639) (lf 7822338320538517733428) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762089264516544363790356) (lf 138005219033136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852597337) (lf 8781397854696597929998) (lf 7852597337) (lf 7852597337)) (node (lf 138551552344142) (lf 891803991053746214) (lf 138551552344142) (lf 138551552344142))))) (node (node (node (node (lf 1204363) (lf 95668115996718) (lf 9076870032243798425638) (lf 1204363)) (node (lf 8929043885775664726162) (lf 900819986804178998) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 138001863475268) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445872513899808129212) (lf 140747018469390) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 112709673787531) (lf 131951059927118) (lf 1062958376059502662) (lf 112709673787531)) (node (lf 1548467) (lf 1135023662652096590) (lf 1548467) (lf 1548467)) (node (lf 141302345474265) (lf 7969660047360073564168) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490125) (lf 8707754996888236507156) (lf 3490125) (lf 3490125))) (node (node (lf 100066162565254) (lf 112160789938252) (lf 1098987168515031110) (lf 100066162565254)) (node (lf 117111747289221) (lf 1130537656284774412) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726059) (lf 891787498379329544) (lf 15906726059) (lf 15906726059)) (node (lf 138549405024380) (lf 882787995705966614) (lf 138549405024380) (lf 138549405024380))) (node (node (lf 11611234443) (lf 105564793847854) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 137999715991588) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753663541484) (lf 8707745985290935238668) (lf 140753663541484) (lf 140753663541484)) (node (lf 100066497577014) (lf 891802891542118436) (lf 100066497577014) (lf 100066497577014)))) (node (node (node (lf 11074117765) (lf 94567664304172) (lf 107759119401008) (lf 11074117765)) (node (lf 101716973625493) (lf 954873085050912840) (lf 101716973625493) (lf 101716973625493)) (node (lf 729173) (lf 1130538759688732742) (lf 729173) (lf 729173)) (node (lf 1157563658807279808) (lf 7969669061156398088212) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 87420906365067) (lf 900814494077878316) (lf 1108004267937939544) (lf 87420906365067)) (node (lf 4094074925) (lf 1130480481410842632) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 9002686722688942260232) (lf 1990887) (lf 1990887)) (node (lf 3440987) (lf 1071938082557460500) (lf 3440987) (lf 3440987))) (node (node (lf 105014031999119) (lf 131956429013104) (lf 135247849914448) (lf 105014031999119)) (node (lf 109964519030918) (lf 137998239596558) (lf 109964519030918) (lf 109964519030918)) (node (lf 139104127639725) (lf 1071931485487693832) (lf 139104127639725) (lf 139104127639725)) (node (lf 112163273556044) (lf 972859989864153110) (lf 112163273556044) (lf 112163273556044))) (node (node (lf 90673421238057828838834188) (lf 8855355985369596788782) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028331806735) (lf 1130522264866586662) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389566517) (lf 1153051256375050252) (lf 8389566517) (lf 8389566517)) (node (lf 15033958467) (lf 9076770951952484466724) (lf 15033958467) (lf 15033958467)))) (node (node (node (lf 13355786375) (lf 98965710880820) (lf 134148203872304) (lf 13355786375)) (node (lf 11437512780695877238806) (lf 1135023667215827028) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056413) (lf 1130533263338471512) (lf 2056413) (lf 2056413)) (node (lf 3440925) (lf 9002758786880050085908) (lf 3440925) (lf 3440925))) (node (node (lf 79724123619464) (lf 900818892124389428) (lf 8707755023276515573828) (lf 79724123619464)) (node (lf 12953575607) (lf 85221278613512) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 747672310303211528) (lf 6778560549) (lf 6778560549)) (node (lf 3408249) (lf 828752501456273430) (lf 3408249) (lf 3408249))) (node (node (lf 99517413499013) (lf 900825490133680172) (lf 9076870059731589120088) (lf 99517413499013)) (node (lf 57729796874309) (lf 1130512368053829652) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298226494919463764140) (lf 675616915288408076) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 819749701120606252) (lf 7305658340891777351716) (lf 819749701120606252) (lf 819749701120606252))) (node (node (lf 26941189316623) (lf 9298239972726016966702) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 10402529328) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7231862345302922264590) (lf 7986798679) (lf 7986798679)) (node (lf 123158994116684) (lf 91266444820518) (lf 123158994116684) (lf 123158994116684)))) (node (node (node (lf 109960827576454) (lf 12886081622) (lf 1099009158747635760) (lf 109960827576454)) (node (lf 9076653869361651925158) (lf 9298239987019668127816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761933) (lf 1130538762373087342) (lf 761933) (lf 761933)) (node (lf 3408183) (lf 972878684514615316) (lf 3408183) (lf 3408183))) (node (node (lf 5704687637) (lf 109964048973896) (lf 140750642544708) (lf 5704687637)) (node (lf 614467) (lf 1130493675819008012) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 891813890416492552) (lf 7986798631) (lf 7986798631)) (node (lf 3441023) (lf 972859988790083606) (lf 3441023) (lf 3441023))) (node (node (lf 1035923583015338118) (lf 1135001672419491884) (lf 1153056760509939822) (lf 1035923583015338118)) (node (lf 118760746303624) (lf 1130537656955863062) (lf 118760746303624) (lf 118760746303624)) (node (lf 131407344877742) (lf 76972793659404) (lf 131407344877742) (lf 131407344877742)) (node (lf 954858784151855150) (lf 1098968476816900132) (lf 954858784151855150) (lf 954858784151855150))) (node (node (lf 1071961176664260750) (lf 123157382545460) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771155) (lf 138001998348358) (lf 134704738771155) (lf 134704738771155)) (node (lf 206716105719896) (lf 1062927584633159694) (lf 206716105719896) (lf 206716105719896)) (node (lf 1135023665269669972) (lf 9076689888258703278118) (lf 1135023665269669972) (lf 1135023665269669972)))))) (node (node (node (node (node (lf 90119) (lf 138546787303491) (lf 1071947978161913894) (lf 90119)) (node (lf 7583703087) (lf 1080962874132316212) (lf 7583703087) (lf 7583703087)) (node (lf 119311307415701) (lf 16845832296) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072701) (lf 972878684111962126) (lf 2072701) (lf 2072701))) (node (node (lf 11476770955) (lf 109960827158600) (lf 891820490707484740) (lf 11476770955)) (node (lf 12416630964) (lf 1135019264605536332) (lf 12416630964) (lf 12416630964)) (node (lf 14832804045) (lf 828739306377019400) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 7305793440084505690132) (lf 3350935) (lf 3350935))) (node (node (lf 116560313360530) (lf 15033958558) (lf 108858631127110) (lf 116560313360530)) (node (lf 1728707) (lf 138001058463756) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1071957875511640072) (lf 16577781959) (lf 16577781959)) (node (lf 94568939913260) (lf 140747555078166) (lf 94568939913260) (lf 94568939913260))) (node (node (lf 7046750245) (lf 1080987067414872108) (lf 7046750245) (lf 7046750245)) (node (lf 13758980235) (lf 137999715532836) (lf 13758980235) (lf 13758980235)) (node (lf 62129856913489) (lf 140746883989516) (lf 62129856913489) (lf 62129856913489)) (node (lf 1135002771931029550) (lf 972878685588357156) (lf 1135002771931029550) (lf 1135002771931029550)))) (node (node (node (lf 7158066364012550996100) (lf 112160790413388) (lf 108863999754288) (lf 7158066364012550996100)) (node (lf 11363716799950764785700) (lf 1008918478931460150) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103366625961301253300994070) (lf 1130538759554515012) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 210014103650366) (lf 1098956382189453326) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 112711552835717) (lf 1135023663994601556) (lf 118759604551760) (lf 112711552835717)) (node (lf 1564843) (lf 138553498501198) (lf 1564843) (lf 1564843)) (node (lf 140752589668568) (lf 9076464691784659927048) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244369) (lf 1062930883168305172) (lf 3244369) (lf 3244369))) (node (node (lf 729111) (lf 10603905102) (lf 1153051260267364422) (lf 729111)) (node (lf 8412670170696942895236) (lf 747682759824424974) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 1153030365385375752) (lf 1941613) (lf 1941613)) (node (lf 98966986539060) (lf 891795194960723990) (lf 98966986539060) (lf 98966986539060))) (node (node (lf 1417261) (lf 1135012670891589678) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1130538757407031332) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 972854491232206860) (lf 7986913395) (lf 7986913395)) (node (lf 109964048269379) (lf 9076689887159191650340) (lf 109964048269379) (lf 109964048269379)))) (node (node (node (lf 7231862348606289805445) (lf 105564794388526) (lf 108857020432432) (lf 7231862348606289805445)) (node (lf 6936804533563976614036) (lf 112163071574092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15034163400) (lf 129752774836304) (lf 15034163400) (lf 15034163400)) (node (lf 3547567) (lf 1153003977911222292) (lf 3547567) (lf 3547567))) (node (node (lf 96217938911371) (lf 1080958479173025836) (lf 135252279214184) (lf 96217938911371)) (node (lf 1024061) (lf 738675560167014408) (lf 1024061) (lf 1024061)) (node (lf 1925283) (lf 7305649318299359805448) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 9003074038853966594068) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140077751713934) (lf 783720898397323308) (lf 140753326932048) (lf 8191210140077751713934)) (node (lf 44535120453701) (lf 1130537656418992142) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091597) (lf 9076861008551869251592) (lf 139104396091597) (lf 139104396091597)) (node (lf 10603905091) (lf 1062931982680129558) (lf 10603905091) (lf 10603905091))) (node (node (lf 103915460010125) (lf 1080959575597367342) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 1130534359494672422) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664461493) (lf 1153002877996924942) (lf 139104664461493) (lf 139104664461493)) (node (lf 138551351017539) (lf 1107975676206317604) (lf 138551351017539) (lf 138551351017539)))) (node (node (node (lf 13355901063) (lf 900819990696493110) (lf 1071975465952673840) (lf 13355901063)) (node (lf 135802102669491) (lf 138553499058300) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826971) (lf 138004547862632) (lf 1826971) (lf 1826971)) (node (lf 3227943) (lf 81369229557780) (lf 3227943) (lf 3227943))) (node (node (lf 10134659219) (lf 1080962877219536948) (lf 107759119499332) (lf 10134659219)) (node (lf 12819226783) (lf 1062934733338279944) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 1153012773199069192) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 8781388851895389683734) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284114751620) (lf 7527172396562072010796) (lf 1108015258624950376) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 1130533258775068692) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856700463) (lf 7231862344203410636812) (lf 62129856700463) (lf 62129856700463)) (node (lf 954870334929666092) (lf 9002758795676143108132) (lf 954870334929666092) (lf 954870334929666092))) (node (node (lf 91277957943850287122169894) (lf 123158188687412) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1089987672217763986) (lf 16845176880) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 16577872054) (lf 8781388847497343172622) (lf 16577872054) (lf 16577872054)) (node (lf 116561319460942) (lf 140748628820006) (lf 116561319460942) (lf 116561319460942))))) (node (node (node (node (lf 1204357) (lf 138553498820732) (lf 8781623047872106397734) (lf 1204357)) (node (lf 92487031301390908245950482) (lf 900825490804768822) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117540287063797563540) (lf 138005219573878) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711436585126035516) (lf 140749837549582) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 13624500363) (lf 112159850348620) (lf 1062957276547874884) (lf 13624500363)) (node (lf 499763) (lf 123158993223756) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 5534689829625983565832) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 8707745989688981749780) (lf 3227973) (lf 3227973))) (node (node (lf 5838921751) (lf 109961766617160) (lf 1107994367903793222) (lf 5838921751)) (node (lf 117111747322053) (lf 85221547048972) (lf 117111747322053) (lf 117111747322053)) (node (lf 860263) (lf 7305793433487435923464) (lf 860263) (lf 860263)) (node (lf 12886081603) (lf 972878684648833046) (lf 12886081603) (lf 12886081603))) (node (node (lf 3288637449) (lf 1008905284254859310) (lf 3288637449) (lf 3288637449)) (node (lf 59928820162629) (lf 891802896575283236) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695729) (lf 101164465848332) (lf 62129722695729) (lf 62129722695729)) (node (lf 954862087988478004) (lf 140749837729828) (lf 954862087988478004) (lf 954862087988478004)))) (node (node (node (lf 4630683653) (lf 15033680016) (lf 129754720993328) (lf 4630683653)) (node (lf 101716973740181) (lf 1135007169977630774) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038389123694614) (lf 108862053875782) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224555201) (lf 1153051256509267982) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 918828891447050372) (lf 131956428898416) (lf 134152767570000) (lf 918828891447050372)) (node (lf 1466523) (lf 1080987070099226708) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 828744803935240200) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3539285) (lf 140747421122580) (lf 3539285) (lf 3539285))) (node (node (lf 729097) (lf 116558836449364) (lf 118754235842640) (lf 729097)) (node (lf 98531217821735768226848834) (lf 138001058480142) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129722466349) (lf 1071931485487497224) (lf 62129722466349) (lf 62129722466349)) (node (lf 12886237342) (lf 1153030366324899862) (lf 12886237342) (lf 12886237342))) (node (node (lf 33538393350157) (lf 1008916279371300910) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062970472097464460) (lf 138001058676774) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880275) (lf 8707836057283482812428) (lf 16577880275) (lf 16577880275)) (node (lf 12885540931) (lf 1071946878650286116) (lf 12885540931) (lf 12885540931)))) (node (node (node (lf 2617368583) (lf 123156980432942) (lf 1071965570347876400) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 12885606478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761931) (lf 134150821412944) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 738671708118220820) (lf 3162383) (lf 3162383))) (node (node (lf 783705509597364358) (lf 95668115456046) (lf 1108016362565845102) (lf 783705509597364358)) (node (lf 12685058221) (lf 85221278351368) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 8781388844198808289288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309933) (lf 9076870022348193775636) (lf 3309933) (lf 3309933))) (node (node (lf 1351843) (lf 1008905284120641580) (lf 140753863868496) (lf 1351843)) (node (lf 48933703852103) (lf 738675560972320788) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104127590573) (lf 828743704692031500) (lf 139104127590573) (lf 139104127590573)) (node (lf 131951999451203) (lf 9076861016248450646038) (lf 131951999451203) (lf 131951999451203))) (node (node (lf 846771849111306380) (lf 8855392014166615818286) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843418185) (lf 140754334040102) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135041812513980596) (lf 828744804337893390) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 1080973874818842696) (lf 1153055656032239652) (lf 1080973874818842696) (lf 1080973874818842696)))) (node (node (node (lf 598025) (lf 100065222508598) (lf 134148204068912) (lf 598025)) (node (lf 101717107859607) (lf 123158724722760) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 135250333057128) (lf 2056395) (lf 2056395)) (node (lf 3457327) (lf 1071938082557001748) (lf 3457327) (lf 3457327))) (node (node (lf 14161207443) (lf 918834390145531958) (lf 140750642348100) (lf 14161207443)) (node (lf 1153027620231151800) (lf 1130537656016338952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 972852292208689160) (lf 7449944167) (lf 7449944167)) (node (lf 3416479) (lf 747680008495218710) (lf 3416479) (lf 3416479))) (node (node (lf 3691372583) (lf 918828887755554860) (lf 140753461166184) (lf 3691372583)) (node (lf 119310502125765) (lf 1130537656821645332) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507192090799) (lf 1153011673955860492) (lf 132507192090799) (lf 132507192090799)) (node (lf 1135014320024813612) (lf 882795691481890852) (lf 1135014320024813612) (lf 1135014320024813612))) (node (node (lf 131403384971407) (lf 7822320306140008218676) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610133) (lf 134150821412912) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913385) (lf 747675606690611214) (lf 7986913385) (lf 7986913385)) (node (lf 131952334995534) (lf 1107986674543935526) (lf 131952334995534) (lf 131952334995534))))) (node (node (node (node (lf 1204359) (lf 1135039055815114819) (lf 1107976775717945382) (lf 1204359)) (node (lf 12282388627) (lf 1135012671428460598) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 138001863278660) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304224653501) (lf 891790798524825614) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5167751181) (lf 1135019265948090444) (lf 108863999836230) (lf 5167751181)) (node (lf 417835) (lf 9298239989218691383372) (lf 417835) (lf 417835)) (node (lf 15101321375) (lf 828743704423596040) (lf 15101321375) (lf 15101321375)) (node (lf 3227975) (lf 891794095449096212) (lf 3227975) (lf 3227975))) (node (node (lf 86871553228934) (lf 1080973872335814728) (lf 9076770970644182138950) (lf 86871553228934)) (node (lf 117111478853765) (lf 1062934733606715404) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449976939) (lf 8707745983091911983112) (lf 7449976939) (lf 7449976939)) (node (lf 116557896908867) (lf 1107986673470193686) (lf 116557896908867) (lf 116557896908867))) (node (node (lf 1400875) (lf 1008906383766503470) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 972867689868099620) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510992432) (lf 140749837533196) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 123158390014004) (lf 882795693897973796) (lf 123158390014004) (lf 123158390014004)))) (node (node (node (lf 11074084997) (lf 819749699845537836) (lf 17181376560) (lf 11074084997)) (node (lf 103916265447589) (lf 1080987068085960758) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401685) (lf 1071965573368102982) (lf 5973401685) (lf 5973401685)) (node (lf 141304157438144) (lf 675621311187435540) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1216014781350232070) (lf 810742501530304556) (lf 1062968271664152664) (lf 1216014781350232070)) (node (lf 2056347) (lf 138553498501206) (lf 2056347) (lf 2056347)) (node (lf 1876163) (lf 675614717875765256) (lf 1876163) (lf 1876163)) (node (lf 3490135) (lf 9002983966861419020308) (lf 3490135) (lf 3490135))) (node (node (lf 1269899) (lf 15033679958) (lf 129749620686928) (lf 1269899)) (node (lf 98531217821735768159698950) (lf 85221681266702) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057873101) (lf 8707836055084459556872) (lf 132507057873101) (lf 132507057873101)) (node (lf 109961766568003) (lf 1098960780235767830) (lf 109961766568003) (lf 109961766568003))) (node (node (lf 90673421238059478307651620) (lf 7822338317239982850094) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 61028331806791) (lf 91269867634726) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389566579) (lf 140746884448268) (lf 8389566579) (lf 8389566579)) (node (lf 116561320345684) (lf 8707836070477622345764) (lf 116561320345684) (lf 116561320345684)))) (node (node (node (lf 9597689991) (lf 918833289694380084) (lf 6979977264) (lf 9597689991)) (node (lf 65424633159703) (lf 116561118150740) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 118757658525784) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 747678907372978196) (lf 3424537) (lf 3424537))) (node (node (lf 79724190736521) (lf 1080959578684653614) (lf 891820483728162884) (lf 79724190736521)) (node (lf 4228309039) (lf 1130511267736879112) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 747672308155727880) (lf 7852630117) (lf 7852630117)) (node (lf 3482023) (lf 1153056754470141972) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 819749695953223724) (lf 1108004263508639832) (lf 1351717)) (node (lf 48933166964745) (lf 137998641790996) (lf 48933166964745) (lf 48933166964745)) (node (lf 9298240007368016167084) (lf 1153002877862707212) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 783720904101576748) (lf 1153056754604359702) (lf 783720904101576748) (lf 783720904101576748))) (node (node (lf 8707709974640019669132) (lf 1135002771931185198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271052884099144) (lf 138001863180336) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2023543) (lf 6125057700878335901710) (lf 2023543) (lf 2023543)) (node (lf 954875276826345539) (lf 891803990382477350) (lf 954875276826345539) (lf 954875276826345539)))) (node (node (node (lf 900799099506311300) (lf 112163072114764) (lf 1099008059235991600) (lf 900799099506311300)) (node (lf 105015642742935) (lf 123158724788296) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369941) (lf 1130534364192292972) (lf 8389369941) (lf 8389369941)) (node (lf 3424565) (lf 882806691967041556) (lf 3424565) (lf 3424565))) (node (node (lf 434197) (lf 123157517418550) (lf 1071964470836527172) (lf 434197)) (node (lf 140750441906360) (lf 1130481581190922252) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927751) (lf 1098953083654111240) (lf 7449927751) (lf 7449927751)) (node (lf 3359103) (lf 101165136478230) (lf 3359103) (lf 3359103))) (node (node (lf 127005338427527) (lf 94563771990060) (lf 9076897092324469669996) (lf 127005338427527)) (node (lf 118760746303684) (lf 1130512368188047382) (lf 118760746303684) (lf 118760746303684)) (node (lf 1080995317913796782) (lf 891789696731316236) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 105564793757742) (lf 90166933192740) (lf 105564793757742) (lf 105564793757742))) (node (node (lf 855780147877691534) (lf 1008918478797242420) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 17181925424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693418338862825560) (lf 1153012773601722382) (lf 1693418338862825560) (lf 1693418338862825560)) (node (lf 116554004594755) (lf 7969885243834116915238) (lf 116554004594755) (lf 116554004594755))))) (node (node (node (node (lf 1335435) (lf 98966650880052) (lf 1153052357631524902) (lf 1335435)) (node (lf 1482805) (lf 1008916279908171830) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 1062957274601717828) (lf 65426781003847) (lf 65426781003847)) (node (lf 9335178535360133824700) (lf 972855591817641998) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 112711552835723) (lf 138548129792078) (lf 1071965575314260038) (lf 112711552835723)) (node (lf 1548459) (lf 15033090126) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 666607518621007880) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359055) (lf 9076689878363098628116) (lf 3359055) (lf 3359055))) (node (node (lf 188437) (lf 123158993813580) (lf 1107994367903989830) (lf 188437)) (node (lf 125908377182341) (lf 1130538755796418572) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943819) (lf 7969885227341442498568) (lf 16040943819) (lf 16040943819)) (node (lf 138548129792067) (lf 882787997316579350) (lf 138548129792067) (lf 138548129792067))) (node (node (lf 15772000427) (lf 954868685796442158) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 1062939682415673380) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175186156) (lf 9076680866765797359628) (lf 16175186156) (lf 16175186156)) (node (lf 107214598225974) (lf 7969885242734605287460) (lf 107214598225974) (lf 107214598225974)))) (node (node (node (lf 13221601413) (lf 94567664369708) (lf 1062957271447273520) (lf 13221601413)) (node (lf 134702591025317) (lf 109964048384072) (lf 134702591025317) (lf 134702591025317)) (node (lf 729161) (lf 140750777180230) (lf 729161) (lf 729161)) (node (lf 3162371) (lf 8707538824106122330132) (lf 3162371) (lf 3162371))) (node (node (lf 96216999387275) (lf 918828892587393068) (lf 140751985377368) (lf 96216999387275)) (node (lf 499765) (lf 698136016694919176) (lf 499765) (lf 499765)) (node (lf 1892547) (lf 9076473698983914684424) (lf 1892547) (lf 1892547)) (node (lf 3473755) (lf 1098959680724336660) (lf 3473755) (lf 3473755))) (node (node (lf 855771350710796430) (lf 138553498779772) (lf 17180721232) (lf 855771350710796430)) (node (lf 1035937878814244998) (lf 1062934733740933134) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307900154029) (lf 1098953083654569992) (lf 130307900154029) (lf 130307900154029)) (node (lf 10603839555) (lf 8707836062781040951318) (lf 10603839555) (lf 10603839555))) (node (node (lf 90673421238059478307602444) (lf 9298077843139431333934) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028197523471) (lf 91269867831334) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852433461) (lf 1153052355886694412) (lf 7852433461) (lf 7852433461)) (node (lf 15033983168) (lf 1153040262869221412) (lf 15033983168) (lf 15033983168)))) (node (node (node (lf 10134610055) (lf 123157383086132) (lf 135247849717808) (lf 10134610055)) (node (lf 11437512784544503480342) (lf 15033958486) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810587) (lf 1130534362850115672) (lf 1810587) (lf 1810587)) (node (lf 3490077) (lf 9076545763175022510100) (lf 3490077) (lf 3490077))) (node (node (lf 9731948684) (lf 98966650339380) (lf 9002902928456405270596) (lf 9731948684)) (node (lf 12953575599) (lf 137997836746760) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 7969741112153366380552) (lf 16443613413) (lf 16443613413)) (node (lf 3424633) (lf 7305649325995941199894) (lf 3424633) (lf 3424633))) (node (node (lf 125906229502117) (lf 918839888643194924) (lf 1153052360986968152) (lf 125906229502117)) (node (lf 44535120437257) (lf 85222083919892) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007367613317292) (lf 9076473701182937939980) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 105564660326444) (lf 747687703466000420) (lf 105564660326444) (lf 105564660326444))) (node (node (lf 61026184060967) (lf 1008906384169156660) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839151123) (lf 16844980272) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 7305649321597894688782) (lf 7986667575) (lf 7986667575)) (node (lf 1080976073842098252) (lf 1062940778772693030) (lf 1080976073842098252) (lf 1080976073842098252)))) (node (node (node (lf 109960827576452) (lf 15033958544) (lf 1108016358136594480) (lf 109960827576452)) (node (lf 9076653869361651925142) (lf 954875276826361932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1024093) (lf 1130538762775740532) (lf 1024093) (lf 1024093)) (node (lf 3424567) (lf 101165002719252) (lf 3424567) (lf 3424567))) (node (node (lf 117110136283283) (lf 112163072229452) (lf 9003074065242245660740) (lf 117110136283283)) (node (lf 680003) (lf 747682759690207244) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 101164197216264) (lf 6912794663) (lf 6912794663)) (node (lf 3473791) (lf 82470351798294) (lf 3473791) (lf 3473791))) (node (node (lf 1035927981061849222) (lf 8855392013067104190508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118760746287240) (lf 1130538756467507222) (lf 118760746287240) (lf 118760746287240)) (node (lf 1974385) (lf 1062926485121531916) (lf 1974385) (lf 1974385)) (node (lf 95663283527726) (lf 1107975676205858852) (lf 95663283527726) (lf 95663283527726))) (node (node (lf 1071961176664227982) (lf 1080962874132250676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 12349300816) (lf 119311307530389) (lf 119311307530389)) (node (lf 206715971502168) (lf 1071934784022118414) (lf 206715971502168) (lf 206715971502168)) (node (lf 1135023662652096579) (lf 1153030367398641702) (lf 1135023662652096579) (lf 1135023662652096579)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131956429054064) (lf 1107976775717748774) (lf 77978150488493595035746308)) (node (lf 7583703085) (lf 1080987067951743028) (lf 7583703085) (lf 7583703085)) (node (lf 134704738771093) (lf 138004548485228) (lf 134704738771093) (lf 134704738771093)) (node (lf 1711436585663037532) (lf 1062950676659535886) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 13624254603) (lf 123158725263432) (lf 107764488208452) (lf 13624254603)) (node (lf 12886417590) (lf 954875276960628812) (lf 12886417590) (lf 12886417590)) (node (lf 16980353237) (lf 7305541231908302716936) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 882786896194338836) (lf 3547567) (lf 3547567))) (node (node (lf 954862087049461892) (lf 131954281529456) (lf 1062958370958999622) (lf 954862087049461892)) (node (lf 1613893) (lf 882790748511567884) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1098979473275912200) (lf 16577781927) (lf 16577781927)) (node (lf 95668451541038) (lf 882806692101259286) (lf 95668451541038) (lf 95668451541038))) (node (node (lf 3288653833) (lf 1135030262943416364) (lf 3288653833) (lf 3288653833)) (node (lf 1053954476615417994) (lf 101166076878884) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856913457) (lf 882806691430170636) (lf 62129856913457) (lf 62129856913457)) (node (lf 1135014320159031342) (lf 101166076461092) (lf 1135014320159031342) (lf 1135014320159031342)))) (node (node (node (lf 872488965) (lf 10604380238) (lf 12348686384) (lf 872488965)) (node (lf 11363716799950764785684) (lf 100061330128950) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 103367511432038939215151126) (lf 108862053679174) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720439936224313406) (lf 140747018665998) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 774698310208405636) (lf 15033565270) (lf 12348883024) (lf 774698310208405636)) (node (lf 1564827) (lf 1135039055815114830) (lf 1564827) (lf 1564827)) (node (lf 140752589652184) (lf 1153002877594271752) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375445) (lf 1071938082557263892) (lf 3375445) (lf 3375445))) (node (node (lf 5972877321) (lf 15033679950) (lf 1153052359779008582) (lf 5972877321)) (node (lf 8412670172895966150788) (lf 1130494775464869902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792478797) (lf 972852292208951304) (lf 68726792478797) (lf 68726792478797)) (node (lf 98966650249268) (lf 891795196571336726) (lf 98966650249268) (lf 98966650249268))) (node (node (lf 26941055131685) (lf 7527172397661583638574) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 140754334023716) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577896691) (lf 76972793921548) (lf 16577896691) (lf 16577896691)) (node (lf 109964250579016) (lf 1153030367264423972) (lf 109964250579016) (lf 109964250579016)))) (node (node (node (lf 1105927) (lf 900815592649981998) (lf 972886377069330480) (lf 1105927)) (node (lf 9002857885867424759972) (lf 123158994092108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866671304) (lf 138004547862608) (lf 123159866671304) (lf 123159866671304)) (node (lf 3383707) (lf 738671705970737172) (lf 3383707) (lf 3383707))) (node (node (lf 96217938911367) (lf 1135001674701570092) (lf 17181376616) (lf 96217938911367)) (node (lf 12953559221) (lf 1130493675550572552) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 738665111048454152) (lf 1990851) (lf 1990851)) (node (lf 3195235) (lf 9076861015148939018260) (lf 3195235) (lf 3195235))) (node (node (lf 303139) (lf 7822203208151649861676) (lf 1099009158747635792) (lf 303139)) (node (lf 48933166964805) (lf 1130538755930636302) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104396091565) (lf 1153051256106614792) (lf 139104396091565) (lf 139104396091565)) (node (lf 13087522902) (lf 1071939182069088278) (lf 13087522902) (lf 13087522902))) (node (node (lf 130304812884133) (lf 1135002771931119662) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523156041) (lf 1098969578946330662) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664330421) (lf 6051207674188580175886) (lf 139104664330421) (lf 139104664330421)) (node (lf 918844288233209928) (lf 140748495061028) (lf 918844288233209928) (lf 918844288233209928)))) (node (node (node (lf 13356032135) (lf 918834389206007862) (lf 1108004263508508720) (lf 13356032135)) (node (lf 105015777091751) (lf 918844280381472840) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 130852286480488) (lf 1728715) (lf 1728715)) (node (lf 3391789) (lf 972858889278455828) (lf 3391789) (lf 3391789))) (node (node (lf 12013707411) (lf 1135006072748081204) (lf 1062957271447371844) (lf 12013707411)) (node (lf 141300197744825) (lf 1130533257969762312) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 101164196954120) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 9076536757075279380502) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682161262724) (lf 1008916279237083180) (lf 140753326932072) (lf 1026919682161262724)) (node (lf 48933703852041) (lf 1071941933398343700) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927759) (lf 7305649320498383061004) (lf 7449927759) (lf 7449927759)) (node (lf 123158389948460) (lf 9076545771971115532324) (lf 123158389948460) (lf 123158389948460))) (node (node (lf 91277957943850287122169870) (lf 1080969475765698612) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 129752774836272) (lf 1744981) (lf 1744981)) (node (lf 135805928259766) (lf 9002749776382260445198) (lf 135805928259766) (lf 135805928259766)) (node (lf 5772001347) (lf 101166210482214) (lf 5772001347) (lf 5772001347))))) (node (node (node (node (lf 1335429) (lf 138553498501187) (lf 1062940778773151782) (lf 1335429)) (node (lf 12282405043) (lf 105565330784310) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 891820488761327684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14020088509751603462204) (lf 1153029266276384782) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 7453250302387237781643) (lf 954875280852942924) (lf 1098986073566904388) (lf 7453250302387237781643)) (node (lf 499755) (lf 1080976068271849548) (lf 499755) (lf 499755)) (node (lf 6376054863) (lf 6051198663690790535176) (lf 6376054863) (lf 6376054863)) (node (lf 3293509) (lf 9002893894868871446548) (lf 3293509) (lf 3293509))) (node (node (lf 100615985488019) (lf 954873082769211464) (lf 140750776565830) (lf 100615985488019)) (node (lf 125907840344261) (lf 1130522263121756172) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584161865) (lf 882780299124572168) (lf 7584161865) (lf 7584161865)) (node (lf 13087801488) (lf 101165136936982) (lf 13087801488) (lf 13087801488))) (node (node (lf 7046832165) (lf 864791195690647598) (lf 7046832165) (lf 7046832165)) (node (lf 44535388872717) (lf 1130512369127571492) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722499121) (lf 1062950676525318156) (lf 62129722499121) (lf 62129722499121)) (node (lf 123157382332451) (lf 7305793448880598712356) (lf 123157382332451) (lf 123157382332451)))) (node (node (node (lf 4630814725) (lf 131951999713392) (lf 130854232637488) (lf 4630814725)) (node (lf 134702591025331) (lf 8855392018564662329398) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 138001997692998) (lf 1777753) (lf 1777753)) (node (lf 141303419248833) (lf 9076870019049658892302) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 918828891648401540) (lf 138553498665084) (lf 135252279214160) (lf 918828891648401540)) (node (lf 2056371) (lf 1135030265627770964) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 7231799291609604079624) (lf 1892581) (lf 1892581)) (node (lf 3359063) (lf 972858890352525332) (lf 3359063) (lf 3359063))) (node (node (lf 1261056275651919880) (lf 123159530684500) (lf 1062968266563715152) (lf 1261056275651919880)) (node (lf 98530627489893313900199942) (lf 882790748645785614) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68726792233005) (lf 1107960283043332104) (lf 68726792233005) (lf 68726792233005)) (node (lf 12886196291) (lf 972859988790345750) (lf 12886196291) (lf 12886196291))) (node (node (lf 59926672416781) (lf 8855337970971087274030) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854107422429315212) (lf 882796796832153638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 1062926485121990668) (lf 16577880243) (lf 16577880243)) (node (lf 13087801422) (lf 1098968476817162276) (lf 13087801422) (lf 13087801422)))) (node (node (node (lf 4764852231) (lf 1080959577745129518) (lf 1107994367903711280) (lf 4764852231)) (node (lf 9002857885867424645268) (lf 15033958478) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778323) (lf 138005084799056) (lf 778323) (lf 778323)) (node (lf 3211535) (lf 738671709728833556) (lf 3211535) (lf 3211535))) (node (node (lf 783713206245908618) (lf 954858789118050350) (lf 140753461772398) (lf 783713206245908618)) (node (lf 16980091061) (lf 137997836484616) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 9002749773083725561864) (lf 7315726437) (lf 7315726437)) (node (lf 3342703) (lf 1153052356423565332) (lf 3342703) (lf 3342703))) (node (node (lf 1368227) (lf 8855247897879028072492) (lf 140753998102608) (lf 1368227)) (node (lf 57729796874311) (lf 747682760227078164) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307497500845) (lf 7231790286609372577804) (lf 130307497500845) (lf 130307497500845)) (node (lf 131954482856048) (lf 9076870023447705403414) (lf 131954482856048) (lf 131954482856048))) (node (node (lf 1062952877763674276) (lf 9298113871936450363438) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396716465226540220488) (lf 12349300784) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1135041812513849524) (lf 8781325797102559870990) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 1135017070347386952) (lf 1153056755543883812) (lf 1135017070347386952) (lf 1135017070347386952)))) (node (node (node (lf 110510650499207) (lf 123157517303862) (lf 135247849914416) (lf 110510650499207)) (node (lf 135802102669479) (lf 1080973869248528456) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663131) (lf 138005219033192) (lf 1663131) (lf 1663131)) (node (lf 3326259) (lf 1098959680723877908) (lf 3326259) (lf 3326259))) (node (node (lf 14161436819) (lf 100066161967158) (lf 972885278631592004) (lf 14161436819)) (node (lf 1153027620231151800) (lf 1130538755527983112) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 74773770403848) (lf 7986815079) (lf 7986815079)) (node (lf 3441021) (lf 8781397859094644441110) (lf 3441021) (lf 3441021))) (node (node (lf 88859811120685952352403462) (lf 1008918478260371500) (lf 140753998102632) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 738675561106538518) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192058031) (lf 747674510937079820) (lf 132507192058031) (lf 132507192058031)) (node (lf 810743601377476654) (lf 891802890870849572) (lf 810743601377476654) (lf 810743601377476654))) (node (node (lf 105015105872015) (lf 1008916279773954100) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 138005084799024) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913369) (lf 7305658328797149446158) (lf 7986913369) (lf 7986913369)) (node (lf 131954482479182) (lf 140749837746214) (lf 131954482479182) (lf 131954482479182))))) (node (node (node (node (lf 1335431) (lf 1135039060579942512) (lf 140748629278758) (lf 1335431)) (node (lf 16308953267) (lf 7527172402059630149686) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 1130522266879852612) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513900345131196) (lf 972855590743834638) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9887797121270128132100) (lf 9664381006) (lf 972886383511928902) (lf 9887797121270128132100)) (node (lf 1414164371881738282) (lf 116554004594766) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15034212510) (lf 7305577260705321746440) (lf 15034212510) (lf 15034212510)) (node (lf 3391821) (lf 7969885233938512265236) (lf 3391821) (lf 3391821))) (node (node (lf 100066162565266) (lf 1135017067864358984) (lf 1062958370959196230) (lf 100066162565266)) (node (lf 125907571875973) (lf 1130533258238197772) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040960235) (lf 9076680864566774104072) (lf 16040960235) (lf 16040960235)) (node (lf 9664380995) (lf 140749837615126) (lf 9664380995) (lf 9664380995))) (node (node (lf 3154485291) (lf 900825490267897902) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 1130522264732368932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488242360368) (lf 7969876222341210996748) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 1080962877555081268) (lf 9076680879959936892964) (lf 1080962877555081268) (lf 1080962877555081268)))) (node (node (node (lf 13221568645) (lf 105564660170796) (lf 891820483057057840) (lf 13221568645)) (node (lf 103916265447573) (lf 1135030263614505014) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401673) (lf 1130534361642156102) (lf 5973401673) (lf 5973401673)) (node (lf 1157563658807279808) (lf 828744804740546580) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 9961593105863866925062) (lf 819749700785061932) (lf 1071975470918910040) (lf 9961593105863866925062)) (node (lf 9224227824150015983770) (lf 1135039062526099568) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876131) (lf 8707538817509052563464) (lf 1876131) (lf 1876131)) (node (lf 3359067) (lf 1153040261795479572) (lf 3359067) (lf 3359067))) (node (node (lf 172045) (lf 131951999451222) (lf 130849266532432) (lf 172045)) (node (lf 127007083520135) (lf 137998239399950) (lf 127007083520135) (lf 127007083520135)) (node (lf 132507057873069) (lf 8781623031379431981064) (lf 132507057873069) (lf 132507057873069)) (node (lf 109964250300488) (lf 1107967979624726550) (lf 109964250300488) (lf 109964250300488))) (node (node (lf 90673421184014633310388236) (lf 918829987267182638) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 137999850012710) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566565) (lf 9003074034455920082956) (lf 8389566565) (lf 8389566565)) (node (lf 12885606467) (lf 8781623046772594769956) (lf 12885606467) (lf 12885606467)))) (node (node (node (lf 10134560903) (lf 98965710815284) (lf 129749620490288) (lf 10134560903)) (node (lf 11437512784544503578662) (lf 123159530963028) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810643) (lf 138003205652568) (lf 1810643) (lf 1810643)) (node (lf 3375389) (lf 747678908983590932) (lf 3375389) (lf 3375389))) (node (node (lf 79724123619464) (lf 819754098831573044) (lf 7969885260326791331908) (lf 79724123619464)) (node (lf 516151) (lf 891797947497889800) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 828753600028393480) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 6125057705276382412822) (lf 3252619) (lf 3252619))) (node (node (lf 3557138469) (lf 1008906383632285740) (lf 8781713147352444665944) (lf 3557138469)) (node (lf 57729259986953) (lf 882790749048438804) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855504637150434525356) (lf 7231799293808627335180) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 878297596391964716) (lf 747687701318516772) (lf 878297596391964716) (lf 878297596391964716))) (node (node (lf 1062952877763625100) (lf 1080987067549089838) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513271052884082760) (lf 108862053597232) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 974935) (lf 738668407435853838) (lf 974935) (lf 974935)) (node (lf 954875284275494988) (lf 91264834207782) (lf 954875284275494988) (lf 954875284275494988)))) (node (node (node (lf 900799099506311300) (lf 12886081614) (lf 1108015258624950320) (lf 900799099506311300)) (node (lf 135801968320663) (lf 1080973869248593992) (lf 135801968320663) (lf 135801968320663)) (node (lf 761941) (lf 1130537662727225452) (lf 761941) (lf 761941)) (node (lf 3522869) (lf 891813891221798932) (lf 3522869) (lf 3522869))) (node (node (lf 696341) (lf 1080963976731164726) (lf 1098986069003403332) (lf 696341)) (node (lf 565315) (lf 1130484879725854732) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 140746615554056) (lf 7449927719) (lf 7449927719)) (node (lf 3383707) (lf 891795194289455126) (lf 3383707) (lf 3383707))) (node (node (lf 819750800901554310) (lf 123156845674540) (lf 1153055660864077932) (lf 819750800901554310)) (node (lf 972888033719779464) (lf 85222218334230) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131957436268718) (lf 76971183046668) (lf 131957436268718) (lf 131957436268718)) (node (lf 918841538044854318) (lf 1062939679261065252) (lf 918841538044854318) (lf 918841538044854318))) (node (node (lf 1071961176664260774) (lf 8855355988668131672116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400518164) (lf 107764488822852) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 206716105818216) (lf 101164599607310) (lf 206716105818216) (lf 206716105818216)) (node (lf 123159530987604) (lf 891803992664358950) (lf 123159530987604) (lf 123159530987604))))) (node (node (node (node (lf 1597579) (lf 100066162507830) (lf 1153055656166457382) (lf 1597579)) (node (lf 29140480991253) (lf 8855337975369133785142) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 1071964473856475204) (lf 47834326425623) (lf 47834326425623)) (node (lf 210014640652382) (lf 8781623034677966864398) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 95117487743109) (lf 116557896925268) (lf 1098987173078532166) (lf 95117487743109)) (node (lf 1548443) (lf 131948912230478) (lf 1548443) (lf 1548443)) (node (lf 123709958095064) (lf 8707529810309797806088) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457359) (lf 1153030366190682132) (lf 3457359) (lf 3457359))) (node (node (lf 1543675913) (lf 1080976071359070284) (lf 140750776762438) (lf 1543675913)) (node (lf 8412670172896167502018) (lf 140754333827084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943787) (lf 891787499989942280) (lf 16040943787) (lf 16040943787)) (node (lf 94568940027948) (lf 8707745990788493377558) (lf 94568940027948) (lf 94568940027948))) (node (node (lf 11745452171) (lf 105564793913390) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 1130533259848810532) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753663541484) (lf 1153029266142167052) (lf 140753663541484) (lf 140753663541484)) (node (lf 123157516673078) (lf 891802893152731172) (lf 123157516673078) (lf 123157516673078)))) (node (node (node (lf 11074183301) (lf 123156846215212) (lf 1071964470836232240) (lf 11074183301)) (node (lf 134702591025301) (lf 123158725656648) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622493385) (lf 140754334302278) (lf 123709622493385) (lf 123709622493385)) (node (lf 3449251) (lf 8781325800401094754324) (lf 3449251) (lf 3449251))) (node (node (lf 87420906365063) (lf 94568603828268) (lf 129754720993384) (lf 87420906365063)) (node (lf 8389107765) (lf 1130481580922486792) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 1153003977105915912) (lf 1892515) (lf 1892515)) (node (lf 3490139) (lf 1107966880113295380) (lf 3490139) (lf 3490139))) (node (node (lf 999886538786652302) (lf 1135039058096914544) (lf 1071986461069115472) (lf 999886538786652302)) (node (lf 1035937878814244998) (lf 1071941932995690510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104396091621) (lf 1107960283043528712) (lf 139104396091621) (lf 139104396091621)) (node (lf 13087522894) (lf 8781623039076013375510) (lf 13087522894) (lf 13087522894))) (node (node (lf 95119232770189) (lf 954858784151945262) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 137999850209318) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329169461) (lf 1153056753933271052) (lf 68727329169461) (lf 68727329169461)) (node (lf 131954281570416) (lf 1062939679261524004) (lf 131954281570416) (lf 131954281570416)))) (node (node (node (lf 11208351879) (lf 1080962876280012852) (lf 17180524592) (lf 11208351879)) (node (lf 93696104730988573316399126) (lf 131954281152598) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827027) (lf 1130537661385048152) (lf 1827027) (lf 1827027)) (node (lf 3522845) (lf 101165002260500) (lf 3522845) (lf 3522845))) (node (node (lf 9731948680) (lf 954862087652933684) (lf 9076689904751377694788) (lf 9731948680)) (node (lf 12953575583) (lf 1130522262853320712) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 747672311913824264) (lf 15906676933) (lf 15906676933)) (node (lf 3449251) (lf 738672807629848598) (lf 3449251) (lf 3449251))) (node (node (lf 125906229436549) (lf 105564659630124) (lf 1153056759033544792) (lf 125906229436549)) (node (lf 57730333745221) (lf 85222084116500) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 1153003977374351372) (lf 1957999) (lf 1957999)) (node (lf 918828892922937388) (lf 7969741127546529169444) (lf 918828892922937388) (lf 918828892922937388))) (node (node (lf 61026184060943) (lf 8855256909476329340980) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309199059) (lf 118757658394672) (lf 16309199059) (lf 16309199059)) (node (lf 7986667575) (lf 738668409583337486) (lf 7986667575) (lf 7986667575)) (node (lf 1135019264605519939) (lf 1071947978161651750) (lf 1135019264605519939) (lf 1135019264605519939)))) (node (node (node (lf 1138699) (lf 131954281414768) (lf 140753461166128) (lf 1138699)) (node (lf 9076653868811560468630) (lf 112155958034508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 140754334679156) (lf 15101305045) (lf 15101305045)) (node (lf 3359035) (lf 1062950677062189076) (lf 3359035) (lf 3359035))) (node (node (lf 117110136283269) (lf 12886196302) (lf 9076861041537218084932) (lf 117110136283269)) (node (lf 1614019) (lf 1130494775330652172) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 972878683709308936) (lf 16577847527) (lf 16577847527)) (node (lf 3506559) (lf 1062931982679670806) (lf 3506559) (lf 3506559))) (node (node (lf 8486322024707295297670) (lf 123156845740076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 747687708499165220) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 1071933684510490636) (lf 62129856946281) (lf 62129856946281)) (node (lf 123156980588590) (lf 140748494602276) (lf 123156980588590) (lf 123156980588590))) (node (node (lf 8781505959233624260750) (lf 1008922876843819060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007239381) (lf 16845832272) (lf 134705007239381) (lf 134705007239381)) (node (lf 2072827) (lf 140747018207246) (lf 2072827) (lf 2072827)) (node (lf 1135023667417153620) (lf 972868784883367974) (lf 1135023667417153620) (lf 1135023667417153620)))))))
set_option maxRecDepth 524288 in
private def p31983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xada1d1c3a506450e761d1839d08e14ae62d582b6a56f184431946c78dce1b1c256463b8c2218ec2e552b5829e05f2959c409047e1742958c26f02f94a7694e8552a55f068415b52ad8b4e1782955c2770bc94a061719280a553002400c84e308060c92953c68b0d25041e0048015080e08fc08352a588c20e9a951c4c10ae54a86260857aa53f155494ec4c10b95488e180836f24454a6e03391f487d70fac185529989c6100c913529789f21084199529580ae01e2949c505067f016c19f46518dae19428edc00d0012044a19ec00902290ce61808338849f018419e424b849e0a6c125411b80ce476a08bc11b002a045a948c14d007605826bfc0e50201174e6bd8d770b0a35fa2e7c47f087e127a2aec5d30966173a2acc55d09621562947c4830c52128a946c6f10cd31b54334528b8b7616f452d52898c661292943c5170ae54a162bd859c82870a7c14c849502854a0e2418632a5030934141417f85c60b940bf527f81ca045293ec4af096215ca93dc4df074a157293cc12b1cf149de26f91c68bd317fc31a45e58bca12ec2f45275a0ae41642bf9054a34304c48d08470894f0b748f644a5894e115425252738e021a0e14b86870d0549c612c926f8df619f636f867ca4db12bc2b9526b892a127a934c0830151499e09a80a8a4cb0f7c2d852638106032a930c22d0201485e90b902aa4bf05440cd8024989b17b4626525d85ba0baa92dc4fd06614966281857486630be419850d1a1a217cc85d525785f2014c1995255841e0ada929c5ef216549460208102a49f053c28184cca49b03b41f2524b81ba01ea924c50300b205ea923c07900f6015406e524583b62122452c8a510c216e442c48a58b7616f4452524387f2489a920c6910d411bd637a86f70d4d48fe00a801b019548f65f785ed17e548ee62792398bda314a91bc369069e2b6291ac19903e948c61649202a45b0fc4914c6ef0d571b7c355522785fe0dcc911c037064916b626686010b5a11c28c4c4dd0b3218442a99189074a488c2aa463b887e18ea36ec6ef0bf218fe31f86dc86130bdc184432d85f20cb2348c6e50d212d2e09481231c6d2b0e5af8129023a2b8402b8b7695832d2c561811d15812d2e094812316954626914859909ba18442aa85530c62126c8c4846f0752028c0e491bf0b96101c2e5843f00f6489c5af812915c1489e913923117060644566522797b6063c5c851898c221664318849b093218cc16484dd245a0ea423680d1237e46248d88199244d48b616484dd014607241cf81c30b52172c2e683fb08e20aa491682ea8b5318042d4522d845e08fc15b86010b9610fc03d922d246a2e4c0c78bdca46b48c45c2923383222b3a918c591245f144c444522d95c648ae0948b60a453166426e86110aaa154c319863105921204911849f0386118c23280d1237e46248d892278b9a08bc15b522585ee134c1ad8308a44718cc16480d1237e46248d881990b9a08f40e645a98b5211c2910c5c70c3102be0728102815702ac00580aea43f121418683a88c37175c30f42f5858614bc306414182620502084c4890c350416082800d02110bce0a6803509ca08f40b3407d85ea0a64179407b80fa002403d521d80ae01ea90dc0410641486603291e88cab1b7c32a5217a05217c48195215829e09b40be52138a0a169c13885e6a423085c15b520f890a0eb2906c01b0229482e0728118a4130bfc0a680430049481e0768118a40b137c1d08326a40706640e64b3f96822cfc23846c389ce010c191468f8d861a3a900c5a70bcd13be07382b6811f04d404744ed89da13bc83e51ff86020cea8fec301067947ee280850903ed47d618091f4a31f07a415b469fa31e1a7a8fcc5170ae147de34e86e8a3eb142419e51f3829e05fa8f8c0eb022547be26085cca3db06640fd51eb890a10328f4c50506830c041a051e7860214241a051e58a4a06d28f1c2cb05e11a7637b869ca3c3169c2e5467789020ea2322c6450ced477e24182cf23bb17fc30d468b8dce1a2a8edc50902f91abe37b86ae8c83190434f46678dda199a8ecc6af0dee1ba235ac6c50d69475e31f86b28cc31a3c3618660a3ab0b248d651d3826204d406551d18a2241aa8e7c2d9132d47362dd82bf0c15472e28881571ee947268de91c78a2e15528e2c6750dbe1bba8e1c4ff0ae147060cc81f6a37f12ec2608570a37b12bc2588570a317124c8c551bb8c861bca8dcc4ff0bc5165e2b091b30b2e1bd437b86d08da7190436951978582465a8dbd1810dd146d637c86eb234946ce24985610c3d46c616482eaa34b0af48d251af82a2054c15b51ad8332074a8d5c38508e146a62ff82d10aa218728d3c5110b2d191e323867904b1469623e85bb0c1519663768658a347031c0a151a181da0502339c6ed0ce5467e181830508e1467621983db07e9466e1158662a333019419e519788fa14ac3065195841e198e0cc82cd056d15e623e860a8aef1b9433140d18aee12e42bc40cf819e004c06851938ac6176431051918ac2124c2ec861ea31f1b5437e518d8c4a079e0f386fd0cdb1b54336518b8ac218928c4c2dd0c6519ae37b866aa30f039401251858262050a375c6ed0dd5460e02a80caa3031bdc37a444d8dea1bf432386410dd21a7c306844d078545fe16382ea8cbb0b340e746438c8619728bec383074d) (ReplayFast.packedGroup 6 0x2d61db804b24361a4c34a868b0ca202d405c800303b63dd47238f73020e3dec268844325e20f9c1858f6c89e713cc372817d2616378c97b8f71253237a42f68de689e713cc373c059249601e22d7c29904fd0cd605c86510d2a199419a810d029113ce966817d262e1b94988931909e60edc2898f9e8ad7118425144f3a68e13cc02592a325321b9c6b383a325f64c540ed818901723efc328856b0d2a19947e083350292108412885af1f891b9e95192f1026e1b9a2d7c4ff1f620a1497885e70b5e0932279c4f309fa3e7a9a3cf5b069e3d826b3cd6b069e359a9a2c0372687016403c46e582fa4b343725341824a3e7299fc13d05c60b940bb533d85be04f299dc4211f754ce677084171dcd4cde76b8ee303123b6299ac08701514cce02c8076a6630854078532f9f0e3d640c48f6a94d30fbc534532d805613c496192a706654cae242840d2653119c1d4532789020ea4992c461093d4c8e20c841b1f494c86352868ca63f125409f4fa187760edc7d0531d870a023a98dcb8d171e11c298ccee3069e3b7298bd295249700c492544a9861212a419853159f3e3d6c0c48f6ea5474a8c7cf835b1f1d4c4e2788330a6233e1c1a78f80a617378c1a78ddca5f73dbc1a78f74a5ef378c1ad8ddaa5bf16442c48fc0a5870e3c91252a3869e0d147ca529f89be0c8a37bc4f10b221bda94bc5910b1e3efa932d1891bba0eec7d05261a37e4c1a92dc62f00f9494e37c86eb232d488617191a3892a46128c4c3b7076a3792372c6e51f3a0d3c7d94fab8a0605ea37bc3310ddb1a5435283d48dcf393c1a78e4a8dcb0d941a68f9e8dbf467c97b463b89ba18ea36bc0631f551b5602a91fc8ad701342b546c982624bea362c4ff25451b0628b91888d7f160c96146bd85f24a5a35dc0e724c11a6e2f692528c3717fc910416f8922186a0acc14702b105260a4816e86670be4199468785ca468a197c2f9065d0cd617c833487d70d7c1f5465f8d0e197a337c6c50cdd1a16362869a841b1a1410646998daa1a6233ac6df0ce918f6376863c852f1bb414b46978dda1a5a340c6f70d0119e637b86788d4b1b5c352464b8dce192a003c6e5000d12b636484ac88a71b0422946b98d76114a35bc6bd08a51a0635b84528cdf1afc229463d8d72114a14bc681052d0836337820c800f18f4003524d8c22137494f52498982155290dc4fd00a60edc19852058a020ce28d4c04f25bd093e180824e82ff053c0bf4fa9829e49227cdc60124c93e0e182924c9ebb014c92d41098bfe0422726c2ff2435377e16e91b0998f0bfc90240f1826603c22d8c6010b61068e0a881a282f7053c0bd4179829e05e21c3c303070d05a60a6816882cf05340b34163829a058a0b2c14d02c905de0a7817686430bfc190432785fe0c9a291c6030a4518662ff86188c2f17fc30b421b82a6086a1f2c30507c905860a68160827f04c409f41458262051209ec131027918762ff861c8af30b142bc432385fe0c8a18fc2ff063d2e4e28286ce8d870bfc3614b91891246a219dc2ab054a09ea0bec33b1f3605f40298f5d029e013c6ef8cc71c9a015c5c88b931f523e0c1368177018607bc0f491f1056e3ec614282c7050d3ebe01284bd02f53eae0a78117018605da7d4c33b1f3605f40298f5d198e393402b8073001a04641368f828677331c726805706023eac7d4837106753eae7268fab0be217cc7c18fb124263eba0ebc233056d07460e8829d03ad4c1602d8340a5ff0dc4966c05b23fd4b060e582b687d700b41f552938a0247f27c8c3711ee30c04949417d998e3eac7cd8e4d02fa0d4c1a48fa91f224a647d785ed260a3e0a0becf711f5605f49664edf8a2e154a0bece4d1f06331c02b8f9b029e05f2726cedf25823932940c2a305324a02960cf711f564b04966c1891eb94b066638fab1f064c3c7d885ed0be23ebc7d4840725810e8e26f83a2a32b0b848ca41f180b2053c924850303d607c49854fad85d24b320bec26d02fa05dc28192ff1f594c3e02c92b0a61b0e141d6530b82fa4c2613082b6a60f13fc2f05305a5d23ec2981c03706e64a52980c1190036033297fc1d9198e045c08c800d00e6030c6ef92df077a1a5432880b8a5fb01cc00580cca5f7053c0bf813ca5f3053c137850702f14ac60a792b08d531bb435443eb85ee134c1f552f385f24bca900c50704de480297bc5a9249a11c297ac06723cd4a8e95185e086170bdc1854cc7998e3dc208dc14f02354bce20c8332a5e3101422146b388a61acc36f86ba823709b408d52ef80c20d02974c2710bc94ace2d384e325654ac628392b0998f4ba466352ed8a0e1782975c041015d4ba60c98faaa3330ff423846cf86024662329c485081d0cfe180833e8ad7076c27e83bd0ad61b3c3428653017115ae1de85150b0615aa365c6e70d954b9e01b80788c9b1b9432652c3835e135c1c992c2a5cb00cc03c52e3804a02ec93f467f8dee19fc14b52e1859a093296fc4f5077a0cc296ec03300e94b6e0a7811a882b00cc03944118822115c20a4e4d823a3932192c2ff06494b6619892d7816e4b563288694a5a70aac0fa52d1806201e2967c29d03e90e8e17f803d07454b3611b8288a59709c408b52c9847e101c2e852c7847e0a22962c237045a0ada961c5150a614b0611f8104a57f0f8423852bd897a12fc01252bb84c6)) (q (ReplayFast.packedGroup 6 0x45fa8b8c52f1b75459603291fea28700d40b2512380ba461a373c05f0dcd43fe0309292a19308ec08244f387de13ca196c05f065941de03281189b73139c6dc50198b56086a7e4c4e7008637927dec06324293d3601f84e50486059a763c6b1084539362738043064d38ae0d182b68a3f147c0d14de7898212c42e84db980860c926a2c36d23f91ade2028e4c87630e5c34c86b6866b08ec0b341c589b60c220a3c3830a45038e107827c809b14240bd4007a0ee001c6a2819322c9011e11a81c4800f0ec4023837122460d0c003803120ee45940c4901900b201cc06a8e2b009e1bdc8a14047800e00c483b8079252a011c02d805900aa3d3489190191c56450c27e81db076e0cd2025c37100f1001e8a183b1000e00dc1b99246800f41dc6dc8de71e9a43fc17b802b071e3ef48648e2b0102012c003805b00b2448c80c8345076e0132003cde71e9a36e483b92e500f23b1c01a80e31f92051c0d480070c92025a864cde71e9a0154972811d1d8d3ef61d8907706860dc4891916500a216440c484a91f7a40626f3cdb921920ec483b8057260643fc6f3834306e2448c8a19165071e359c2c8868d0d4a06241e99019076a0edc13691710dce38aa6f3cdb900ae4b946f35175806a01da8acc0551f97035403a4fbd80b20ed41db9171065a38aa35cc6ab0d713ede27281669f4f14042ce4fa3859a46b2773c0a307550ec68b28ee71f920ec48ac46f7876e1bda7c9c45f093d3b9e83b818f22c907160e281609bd701540394de9806a07426f3c1371d8d379695a817b02ce46540b24de389ce059a6f0c2c905d6377615281d29bb7139c0b24dd980ae01ca6e3c03502c10ec686482f30be645d21d5c3ab08b20ec26e0c5490b392c8e771811d1c9d1b9e0f9850323e5100607292e2865b07cc7d5430ba672106499d41078802466205cc05125e502d60be80b5020e02e43738ddd0616371c5918b210686378c2788dd9261e37a421085ed1bce37ac76e81f106590c2e05c810700b23b9c05c80b502fa041c3738ddd1f2637846f183731bb6134c02c83431bca46242c28dd904da482c6e0802d06153e4e1a18de3255637a420b84f900b20cb4773c503256a09b46ec432d9bca46242c286ed06593b6e20c8eda9dcb070c28d8fb89db30b6c1764ed780560e3c254c3d30d461a8434586910951392e02791a903be4b5a328c5910b0a3de22edc20f04890f9e283817a865f068426640b982fa041c76b930f07ce013c1db8059016a0d0c05c85031f524ad40ec826d1c961944198832f09e2176c7e24651809e0edc34a865124361bdc77140b982fa013c1db80b91efa3f2c8d481df0d2a19447c9921b1dcd02e602783b709f20cc434a86511f264cfc7d08ed91dca077c05c4f9384da3e4c0bb4fa18842249276bcf87016a0f9c0be83431dad3e4e0ec80b89daf0edc02786f71ed5392e0278f7d1db2486c96a86bc971f18542ac46c988120c9a327c4b90aa50f9e0838059016a193c97b8f931dae3edc5c68b8f1f024c3c7d285ed1f463e9c1f392b504da1b2472581f11dbb08e417482889c9705f47d085d712490f9e32792f7016a3e4c76b8fb7020e05f41a184d31f024c3c7d285ed1f460c1c1ba8591097612bc28192c91f42392c016830b023a3b72185c05904da05dc08c8117050e0b7400d800d230a129c039849501ba110405683e707124d341854fbb8a3e3ee604281a29f6f05f42c8810700b202d41a183710a123edc7c2811b261e3b8496d817b1f76099c0ec85ed24363ee47de864d0d420f4c1c4838d1f6a1b0426e861103f606840cc855aa5ef4bdc3738f9ea5ef041c3738f810be24c3c7d2524ba6463b7290dc04b01713b5e7cf83711f65193e08380590c9d1b9e08386e580b2479a327d1e71edd13ee16f82f0820f041c27d817d016a193c7ab8f61009e0edc1a186f68ccb049476c464f816a0d0c27d817d24361a54328804f076e193c0ed80b88c9f02d41a184fb02fa3dd490d86950d4a0edc28883d48bdf4c846b3404d83b60134040802b071e02dc327864d0c961a8404b820707a513ee05a834302fa13ec7ab8f5b25ee0dc402d924b1ec216441ea86a10c9a3d642f885f31dae3d9c7b2804b0dca02e40ef8f6289f702d427d931506e24d5227dc0b5085e13ec9a0837500b617bc0928ee28bdf06242f891e91ef913ee9979315009a05f405a83430dce4d5c7ba81db09f6045c14382df230a125421c8a9c89f705f412882711f8a13ec2f781491f863f1c33286a507aa4a5c36092dea6af06242f885f31efa484c7bd53559ee64d4e0c48fb2a6a3193405946e780b61b9a9a7c38d24494d3699083d2a5ef3d6c1b88f5e9f273e4c1b892f69f273e741b78f928dcf0eec37383410be214142808fcaa68310bc05a836f26814d2e20c88968bd746fc2f553498d4a0f5a9a0d3411db94d1e26f8326a633015c93f531784c604627dbc3bb068214047db5311847e102a985c2dd05dd4bee2808340a5ef0dcc7c74ed79dae3d7c2f885f31ece484c7b252c389020e9a925c3bb068214047b146e787760d042808fc0816b1b9c05a4f71a4820f4a6eac0fd01e1359e01592c28dcb169c98344f389b20c2a268c911021a23aa05ac0b5020f37546f181891bad02d60be931709e64b3499b804b00f603740189315265e01e41db811d024a02d47b086f71ead) (ReplayFast.packedGroup 6 0xbfc1d7875708ba11bc17f83af03561d849f98b07071a2c329f9c2ff27e51d5e25a82ff0eae06bc3b093f387260e44609475782ca2be23aac133026a1d5c3aa8024a7e306ac57c42538c4e094c0f2461b890e0b3c30d53ef8a12019c7e453ed847a058a9f5c56f23f914d629a854109994fa626f84dd08154f9e0cf81faa7cb0bfc18183a68a7f14fc29984cc8b8b17042e284cc851f12ec25785d0837b0b8c088813c836f06f414781b6a7c74394694834b22094f861ae835b1a814f7e8768d1906d243ea9eec4af0972156c2ce51c58a320e1a0fed1c5045107e60fe82a503f106e6100819703714eb62a283a6a7530f6c34053918bae208a9bfc6b10dd64d9a0d9c137036523ee24188fa83cf15a40f38626a6fb157c0b582dd03ed05e62838178a6f70b2c8ee5273859618b417851cb80be05da48bc203032e14b404a81b8922b14448b647378e6e1bba489d02d0c2240c2488c2bb02ae08a2487c4e102c9243623e852b121a183247dc62d23b923ae23c860c91b7081c8e548cb8bb2082c9398622844705c414241a7834e088a45dc5d70c8b1b742bc460f8bf24d7c311422d89c2058a10fc21f027105d6116891511f605d492d891289a3183c8dd813882eb05d445d84d1122e23ec32288eb0502243c46d86750b761bbc2bc464591f608b448a891102ea22ec26889170586176432288db058e232c317891291974d5c465816d04024f72322c0f50b76082c322490f85860a0448788db01ea16ec114422d82ea22ec2688917058623ec295822d24a6236c14088eb0bb214449bd863f0bf6244621c8910a6f71bec377933908921832929c52b058616ec30486ef0de219d4334820702ae06d414a8224921f0a040ab88da845b134448b8175117623ec11682eb05ba0b6c47592530bb2243a116c8fb09a2245c0ba88bb05860b1c46d91970dd246041038157045a4df2487c8cb26f6158c310490d832e1ba4378866b0cd21b4c0f281b5030a1652116c293045913460ba88bb058223ec268862d1225242e0b184e509c21872268c4d111f60b2c084854512162454465890d0a2203448b6490ba6f223ea268c90b121e1be448988fb0c5a0b2c26888eb05ae176417882dd11961884486c5691219243e48784831225243e0ba88bb11f6244c32c82cb0c5a025423d813901ea03dc46d861b121d183e29784790c1d4dce8c0918a85eb11e417a51f1852a069c1124b238522089a1cbc381072d208e1ed8433084d1b8e2af86248c8b089c2fc86450dc51cde35583f48a6f150c29b84cc8e6712449d445f78b6615e22cdc4dd0aa508b68c5890c82eb244c47d82c902ea245c31693ad0906245430c85b3045a23ac268c2db05e108b69ce88cb0ac64dec2ec86210df618fc9c8417591f6208c23e82c5059205d46ef82eb24b6232c9bd82db122a158c47585d90c421be4375860d0a4a4dfc0518de082eb23ec23e84d1122a05d4475828111b616ec8e685110dde18fc2fb85d7122105d6268891511f6208c16487370e66094416b85d926e6236c288859b05ce4f7c0ba8b2302d608b4958850700be178c8df84a6845b31bc6368663041208b412b8ebf0cf204ac36c85fa964706640fa81f7018246fc8dc8c6f18da40543318181045a08ac8f88b2282eb06645f28be320de198c108822b042607342f191b927a205d40fb53df919608140b6906f25f23f6a2cdd39d20e2081446544d191f611f416282c90c5e4e7417888cb26f60b6c47585d902da166c268825c8b3719ec33e86eb0df6183431085250abe166a9b9c47d26e54f7684192f91fc94f6e96b8426a7b317642fc46f587b610cc2eb83f50dea188a9ebc2d127594f56240849ea7a3027c9e853d38ac618929e8c09900494f3e0518551272d4f3623083aca797191435653c988ea17e4971860aa78f119c1d653c5a4de188a9e1c0a301c10e561c08394a78314442fd53bf82d6095a9d1c2bf27454eb624193aca77b140c0bc53bb8dd21a741e153b980be07ea9dbc6c70d254ed61f080f0a767060c7ed53b182e203040fa53af8d5a191411453ad8c524e229d5c62909494ea62eb8622a74f07349d2c4e102cd4e8e113867527431bbc305539f858a11f4292860ca73b0b249ab539b82da095a50dc5d70bb2286a9ccc38107854e5e99283aca72b11e42949393858a18329c8c5110bed4e3e02f8024a31312cc8c4538d8b7216ec4f6538b80aa034a9c4c54723b94e1e2ec93390b7210ec9b053858a924e0e05181d2a70311d48e64b7b95da048c5bd45eb89fe17aa9bfc9150a52242a9bec52b232e4a340da53598bbe082c9ac537b85b2232a9bcc2cb26ad4c561729314a6ef141419c53758ad218929b9c20b057e16ec8e680f5238a089a9b8c6250d3e0f0a9b7c24d26db0aac0e7536b812204e29b4c4750b72182a9b3c5b90af14d9618380f308194d8e96b8626a6c317e49afc63f0df51a1634286fea6bb0f6c313935b8cde1bfa9acd2730c4d4d5e16e82f0a6ab0b740fd43fb87f611c29a6c32b08554d062ef8622a67f17640868258a677124c99cc2d70bb2188a991c45f08154c5606191a2a5ef11fc25052f3818607ea971c63f0ddd4b6e01a8078a5af1ad437f52c989ca058a949c6ef0c7e17f2923c38708e1486e3788699072d48560e6819d0aa546a6020929ea33313742e691898982154a8c3c2db0502))) (q (q (ReplayFast.packedGroup 6 0x461c95e45ef8c962bf40a78bf7026604d409885ef006a0094180873b12d60e3c4f5873e92d70c040988b870e7d1cee237845d075204c439d45ef8172192c57e85ef08de11740a78bf707521d5c158829f039a2d5c4b5850927f22e245b3807123f925ae237845d07522e844b58b89071e4fe25c4cc19031e2e225d0c9eb170e0e3c5b3807112ca0d141ad8c2c970f303c1da8c1e96af04cc09a8025096a130c2ad85570b4218a43b345ef834a2c1c2f78b56960f00d49f945ef829e2fdc58385ef06b62c440d48b988bdf053c2f791e723dd17be5fb8b0727f206a41c78b99174217bc5c34b57961a06a40be4b0796ae2c1a002c38f00094af60988730a3df11bc232845d08d62c2c0d4931a97ef04cc09a82ff006e00925d7c34518312d5e0d48b8895fb2bf49fa80b88ef30edc0ed877895fb2ebc09a8133241211bc22e83a90c9602e43ab8b5715fa06245884b57826a04cc0a68035004a482427091ef006a2fdc0b3823b16ad47be09892bc975f2ed405c8b198312310255cc1310e3d27ae58c8b0a8c9702e455c91ef13d500161a2802b07a63b5c35180050c96025a58cc3b516312cbe60f8b2f065a2eba5c3c589076a0f4a4f5c46f0266117409a813116222b846208c2d06a250144f581a91732053490483a906f21f1c012803f16be061c08f8bbd170e300a4f5cb1115c23104616940506a211bc099845d026a06345cc814d24120ea41bc89650f8e009401f815b16be03d44f55405826604d41c78c1924124fde0c68b98a3df479c8f753f1839a15628f7cab901722b840c38bbc970f2e1c5bb4bdfa3de155255ccab9026604d45ef920927ee0d8c9f853f795b60d6c5694bdf8172064c5e94ab98172064c55c4af186f205d2574c4c10ab52ae65788ae90172161c5ef8ad315722b6c6b3838f0d1a1a941e983bb157a03848e94e4b81020ef47254af181721d5c28b8af10b32062456493118a0615c28fac04f25b12f7e05c8133026a48245e9c18f15892c060208d7e87d7145c92740b9979e2c045f18133026202e4089827107d502e65808133026a2dcc05c8bdf05fe2f4c012814f17512f7e2178bdf02422d4a5efc13308ba11ac081931102012f4e5f18133026a48240c28b8281732c045f180b9175206140c58b83006a2b321f5c5f117e102e605c91e717ad02e65b98be309e20d4c05c86930d160fac0938acc87d700dc0198bd307d62d4a580cbe3160204c49fb8bdf17ae13c48fa8acd006e00d45e98b83069206145e78ba917b64c3c6b38b8717e21a245b9869100a2108419951f58322062c5c18bcf175200fc5a98131170e50125efd3f717c62f7c5668191280e2e0c01f8b5297bf4fdc5ef8be3006a0dc45c1818523ea2ea2a03c18b179e2ea408d9405823e2dcaa01c15b039950060c88bcf066a2e0a9fbcbe3026604d49fb8025029a053c9fecb83030a2ea29fbcbdb160211bc22e813105fe2f4c1d492bd871e1cea5acc133026a4af23afc4b90ab51d5e3ab875f16b22f4c021803717062b340c88be296b31d7c5808be70eae4fdc0d88b83007e2d629f6c4e527d94fde22e846f060e0ebc3af8b0117ce0a7c15881d3072650025acc13716a51d7e3ab875f162a2d645b18ae496cf0e3c41c4b63806604dc5b14b598ebe250e0c98c628ebf0a7c15881d30eae1d7c5b393f7035e11bc22e8b59075a2b6c1c88942a7d70d1456b4b59a7ee00dc0198b5916af04dc5ab4b5988ba11bc01b83af006600d40d78393026e2d345ae858f12e220e4038896503020d145a78b590a064fac0bd53f7957200d49fc4b67a7fa2d9c1c8819318812d9e237845d075a06bc035829f0562074c4a1c0e110711d7e3af819316221174237875705620a9c4a181f70ebe06345b383af053e074c9fb81af280304c445e53ff826e2d7a9fdc6cd0d1e0c225b3c04300822d9c5a6475f8eae1d7ca00830727f64ffaa00c75f157206bc14f82b103a611bc22e8131075e2b4c1c988bc8ebf0a7c15881d30eae11bc22e8131006e00d41d7875f27ee22f29ffd3ff008600dc56253ff95a600d45c44b8784da476a5b3c1330262047c5c38b6f04da044a4a1cb6712864ffc562819317314ffe4a1818d27f7063c570494396ce250c9fccaf9031e2c424a1c45d08de1d5c01b83af053e0ac40e98b6727f21d7c01b894327f62e224a1c037031e250c1c98c18a7f32e840c78c6696cf1d5c01f93f9163204dc5b353f988ba11bc09a813324120ebc3ab8035053e0ac40e993f915724ff60c98b10a7f306bc9fc93fb8726250e4a1856912d54fe6569819318314fc61b48c129f5f053c7d7475f8ebe4fc458a475f835206bc5ce4757853e0ac40e9846f08ba1d5c5f38b0127f20eb45c181b10ebe0e445ed53f9853e0ac40e993f3826604d49fc4757a7e60a7c15881d3026604d43ab81ab035e4fe457c4757a7e60a7c15881d308de11743ab83af27ee1d7a9fcc165029a12d4012475f826604d43af876100494fde9fb8391071a2c1a9fbcb0d0726304a3abc29f0562074c3ab8133026a48249fad3f5031e06245bf53f5973206045de53f3853e0ac40e98757026604d45e093f3004a05349fa53f3853e0ac40e9875717824fcc9fac18117394fce25a81648eaf11bc099845d026a053c01282ff096a0ebc3ab8b1527e605945ce53f385fe30740d48761071e31123abc45d08de) (ReplayFast.packedGroup 6 0xe861cd83a108e1097626e83ea84b70974148825a82ff05fc0a046c981ce4062020c0410d912cfe02b920a967b10f421c8a74959304cc09a8ac89673137494e49438d16250a59ac00923f92cc602e80d2965301545944b158146154a389c713184e0d246094af98a9202a2579c3bd184d2b36566834b06ba309a566cc0f06a2304a564c14d0076009255ec1c90159250e26983088c9701a408fc64b13d62b3436080b900ce192c56686c101722b244f5805f00c60ac41538af3032630b45bb8b3915f2047c4a181fb18ce31b40ef8abc95f330b41db8c4095e7192c4f58acd0d8202e40318af2959b2b345f1819117052b360c993f68c970ab43258acd15c21b045e9411f93d6140c5648fbd15e6064c0c68b771732138436080b90012059c11d811f16bd2bce5b98be303222e0c27086c101720024a00811f16a52b266018193179d1b0601d86c092870ac415392f927724ac2446c943111a2b82562c03901b1299e28981749287250c5de81831731250e0c5819116fd22365648185158920ee58a8c40855b2bcc02a805900120ab403d80dd14ce1b0627081c902c90ab6153883b053e0bac2328af300b6015459a8059001204cc22e82ad00de21f4251849f087e040c533888d128613840b38af90d820922579c2a710760a7c17580b9006201e40398343257a2bca572cae517292cbe8e98b2981aa02e2592c3bd1f412c660f18b07877a233241dc83b160e016402b8b7116e606245bb4b07907602e40188b59160e299c7de8b6f16e6063c5bb4b0783922c1a58acbaf185920ee41d8009006202e22f7c133026a17ba572cc55030a2ee241dc83b15ca20ec03980b901aa299c0998135029e4ac40128301016a2c540c78b18962b04c45ed8b2917ae2c545f84b19826231046168b3918da2c561db8fa095cb01645334abd88422702533d3f527fa2f8a41dc4e102ce059411d81c90172016441d811d16a5250e55e8b28911b2f6c58c8bb490772b0c08e8189169d01a60348c448fa320cc04a88548ef30ac414f8135015202ac01d81ce80d301a45ce8be7031e318a3b1c133026a053c03380248eaf11bc22e81350156029c01e83a680d31d5c58a846f0266117409a803b0ec62f040349209074e499c5f3877901aa22323bcc757162a04d401d813300d22f9c0a68025060230c43b18bc105620a9c59e81f50ef101a60348b7912862f9a034c83b18621f443b18bc105620a9c0858a67167a0edc5f381f500d24912533cbe700aa2b943b181871781250e3b18bc100ae22360c38ae480d30ac415380b1076e076c03481f500de26a241dc05b15ca1d8c5a647d18fa22b941b48c628fa31f4402d888d18611f463ab8b15007605340998135241200941808c1d068a30c23b1c76300b22f9c4a18ae48ec71d8c09a8133029a1d5c58a803b004a0c040988c31167a0edc39f47638eae2c5409a803b026605340128301186204c41968c73076a1cfa3abc0910eae2cf43e88763167e2b923e8cbc100be02e23b1c757167a02445924757826604d45988ae50eae2f043b183b718620c0402d8c630fa200940a68b2e8fa300d4597476396622b94237845d01220eb4158829f0ec6016c02b8c3116f21f4460e8a6710760754361837326963162533c05b186204c40378175111b0d3c63147d1871e0d14446806f14cd1d8e5988ae508de117404883ad026604d43b18c1d071e1f445ae476381220ac4099829f026a2fdc90487d103aa02543b1475796622b9404880590ead2d763e98b6300492cc6058846f08ba02441d682b1053e01ac5a680b903a6036c0338b3118612d5e031826d02ed2d365e08b3f830e2f9a59ac13111fd2cc61db883a965f06145ce4b2580aa1d5a590c00901a52c469908308961b017c0694b0b88fa4e4a57ec46b15f30eec1db8c3495e704cc09a813102ea01c401281310e590136033804c907720ec04a888c88d711bc232845d08d62cd459f83b516612b5e0988820957b2ce40c48b248def0d3c37b49eb93d62ea40c98bbc93d7061c0c58be28c9702e43258abd00be1cee5648acd03122b82325c0b90e762b5c56680671592076c15380b1056207d4325473b816204c456d80db076e209a325c0b10262035c40d45ef896a12dc01240b98bde31043258afd0bde02e45fe92b105e6313462840b98bde25ac05c45ef8c962bf40a78bf70e762bcc2f78713869e0d6c60745ef95e61cec57e85ef0a0605ec0ec87130abe192c0a78bf702d627ac6078b2f09e2013c04083b725b127ae09a813315fa053c4f580250bde0cb4389846f08ba192c5fb83a9071e037438849eb95e602e439d859115fa192c0a78bf70bde0cb4389803513d60e3c6b3868d0d4a0f4c0c78b21076e2e32579c0b90e762bf4325814f0e2604cc09a8301004a00d4019818f026e2d324f5c03517111cee57e846f08ba192c0a78bf7075217bc1968713026604d460c838f0e760c04012803327fd1cee59c8bf7183204cc09a8c2d068a0edc3e98a67111a01c40124713962202e457e85ef065a2bcc325814f026604d439d8035004a0c0458583b701ba1c4a39dc18f15f117be3258afd029e02e409981350bde310439d8301004a00d44b5c18f02f91cee2f78c411892192c57e814f17ee304c58680b9026604d40988c270692392c59a80cb02ea01c45ac8025256a04cc09b8b5d0202)) (q (ReplayFast.packedGroup 6 0x529e10594a6a9570adc13081f4a8a3514447a549d89ca17329f9d3f3293a28229f9c5bb295501d602a93f300e9044e27081688193032408954bf8b16417aa19c00b286552f60058009019552eea3893b8a88300d403940c980360054064526f85ae177ca20926f27352f8e0b68be3273552e68c0816ea96f10e498b85d7296b14449afd35f0bf552cea0091968b2f175c2cb54b183163f92229c49107b6114c52754af85ae5102a56c157130952ae2dc89fe8b5b14142d654a981f24672a53c19705760a5aa29c47923994a8625d92a0a4db471c28b926c98b3316454989870a5a2ada62cd4530a523162a29d45313092d361688b4ca94b0b4415b54a389c61742a50c4e10aa5527e00d8015019952762de8aae8b5716ac2e6549b85c247022d8c3e30b61526617284bf098a15c4a245497897e13142b854958922124c54e54938c624e72a20c4912881078610581e0a7934f244eb94918ac2270a9e4c5632791523e01880a8a91b0434938548b85be522616482f083c317640f054878076029a114c5b30451169e07d85bd044d0a3e2d3828f0bc5521616f8b66a90700e46bf451f83da147aa40c29d05d549c616b85df24e22dca5efc4dd17bd51ee270947aa8ff085415b547d832240aaa3dc03502cd51e68d291b70e6551de0198100a8eb12bc2e6421b81d6086aa39c191218d378e0218de2a8e3003400a8072a74711f49d1546f83a6073ca36c03b1f6d502e2ec940aa8d70b745b353118a2e4c42a34d26300c201541bc54678012040a405c2cf10161872a32c1fb03ee017c93154638bca434aa30c01f0022029aa2fc2cf0b8e121c30e545d8bb2165aa2dc485075e119c2095459a88a00d4122545786860712538c43d087629c2a2ac2c724b9514e2978a90884f112c2135451821a24d2a27c4c10972179a8f5c30d23d5513626e8554a897018c0fc544982a2053c0fb54478da61652a22c245285a0592946d28d0375510e2708554a883177c31352af8c064abaa1fc4b90aa950f6088810f004950eea1b806303e930763008c1ca87300e401d824aa86f07ec0fa94358a064ad2a19c0090199147e044851e955310ec55454318922177c5b9843507b604349ed542f8dd24da2a16c24509ca09225dac20f1769202e12384e11015079e24981e6a857068c15b54298066040aa13c4890a8a1872a0ad415048d505e31594168227017408941e185aa460433c81e10cfd0fde23b80f708760fdaa12c485074d45fe16f917ea76711a422d840c99ab33547ba93b319dd335666a818b03223d5a9b8c49326e1508e02a805903e908c61558231039d50862ff82cd179e073c22e823d0c39464e16a9192a83f33dc7f281831efd501e166822b280d3356660818519a9507607b919ca8370c9c726803d0399506625e84c30ae14e3e166815b271d505e16f82eea82b0a8c17754138326061c7f454118bbe043465e540f8ac2293aa06cd41031e334a60fcfbd183e04f2a05c5d714614dce16b9372a8130d2468d4ce599ca33dc0c48d40a80f070415b4af995f20732a02c14100ba4612a00c6e923022dca9ffc03100e54ff602b8112a7f30aac0e653f78b960932982d30519c94fce00580c8a7a70f9423853cf85b21cca9e4c56915454bf602a92fca773015c08c53938cfa096a9c7c03103994dd602c83e6a69707ec0fa85032683016495a532da0ca41842bf9062a62f124441d466385ca198a5ccc54317314c1666981851a814be608685df04b54b6610880e5048948269048a36a53b17644ab41e183c218820eac2cd03aa0912933c54903a104262a28108a48b15240e7520982da27628f8c49326e947be0a98c54a3cf0e4c84351e388aa4f328e9c603033a0ada03bc05500ed078614a81e104ad31ce09982110cc5031e0638c72a37716e421d93c8a33715045d050d180c605ea245c48b08e140662e5824897b712145ed4ed7861a0eaa725c30f17ed376e155829d05620cba639c0c5004931b60d08c3498c7084c2d8480b848e092401f8164900f201c40584cc98b314ac4b74c5584220092628c2cd0cc646bc10984cc989b12141868baf08152dbe02c8b6e988b46ec3064c418b66093261ac1f7183e07ea0d1c383070a068a618c45d08de1d5c1d64c2d807a0df2197d1af065e0ada613c05f2561307e02f92b4983b084c15b4c1985fe0c041ba4c13862617242744bcf859a2f3a607c141230a01740664c03807a0c9a5fec01b02312fde1be930506e92fc602c817697cf0664166864b233607325f1c29503c92f6e18683a697af02240d14bd382b607425e7c1cf178308ac15b4bbd847607425dcc19d028d2ed617182b6975f119c1d348eb8a5223aa5d4cb7902ca00d41be4ba1861e13a25cec30d0821075615581d497330b340ae8b958332073a2b6c56d0ade13325c6c3451dad2e2615d91f0970f120c9e74b83869e4cb241dc2d927a51c4e389883a965f017c597420d81d64c5a0a5c14b04192dce16b8b72838b00bc0e244f3805a13ca023c03b008d1af602886bc96ff0b7c8d146c9a1a217b42f890b88d0f04c4343423384661b22020c4e300811d8e180876296f3010c6ed48fb859623ea5bbc6c3074607325b9c49126812dc6240849c96df01540fc4b678c56478a5b1c4950c5e128a229c38108e6114a5aed18502e92d3e0fb81fb01064e3a5a6c5510211) (q (ReplayFast.packedGroup 6 0x5282002cb0717f20ca41da8adf0c06180422d85ff08d205342be859d0d8213842ad80050a6e1f243e98379071e2c1419a82f308262d9458d83ef0fc900165fc83b50d822c1c30185ff09c2156c0d280052ad20e3c581819303122c1455d8aff05e6141c58d85ed163955a65fc83b50d822c1c30185ff09c2156c0d2800509a62b7cab583090d1655a2002c005162555ae27086c1005a00ac57b8335160955a61da8adf0d460f4a3f7c7ef0b122fa24e2c2b3055207dc4e25557871a160454149c597862fa42c481dd13892fe65fc8c1a984b0354a204bf997aa064c0c48bf915aa2ec402c92b11849551602783b726253096ab18c24aa7700aca9d46b987b61ae48ce4b65871a0e3c5b286c115ed302e2f98c0aaa872b9c0c98be89ebb105c5e544f3983613cc34485770d22550c275850709fe2efc63480531eba1794128856902914e162729384866b00fc19a55418bda4e1462f4c7f98e217b463f53858c0217fc7a69384a76715a42b18a6ea70b4ecc2e54c15a70a0d441a58c14a70b2b741a28ad498232b64aa08c10960f11b422d83a90d820e9a56fd385160e2b7caa28ae2aa5f04dc5b0538595be2c1c91bd23715ba0d5c6144b0795be2c1ca988c2f15be2c1ca98952e960f555c56f834316f21b0c03d82a90566015402c81f500ae0a849c280d1160e30a45998bb317b230dc1dd858903b62712583c46305520acc0fa80d1028a2c1c5958bab16322faa583c0d1160e2edc5938bc5076e16240ef89c4960f118c06882a9028a2c1c59b8b410b1207741da89c4960f03440ed8b0718960edc4664b0783b62c1aaabc035068601e2aa3cc2f2a5f306c1a28c4295bf0d0ca97955715bd54beaa3952f1836559e0a684e7278a55965df954f830e2f92a97d54706d2553ca9595650bda54bca4e8c4eaacb118c180814d08b6180c23682b509ce16b4629554f8c02558caa78c24aac717b45fc949d1845558663d85ed18f115fe28a857f0a612b7e0a6954715aa139c231830108b6180c23682b50b5a2bbc5718add068636e41b28adf2abf100caaec5ed15d9551eaa3836306860d6c9668adcaab72b2c0c48aceaab3554c5775547aa8e2b8c1a1955780b64b6a9e2c6030c020c049e255558b2216145f555538c02553aaa8c34909e5553e28285e0982f308c2f98c16aa9b17b4003554b987217b461d549d8c0217fca4e554997e616945f7549d847a5272aa3c35d1885551661783511885550e30085e0aa830d74614553f8c0611b415a846308b6309460883010b5954be2ff85ed2a5e302c20194c4aa7b15844d7553b87260c22a9cc4030b951e762eb879caa6f0a8415485ff05d618caa9ac4070b9554ce6068c00aa6354c41a7835b182154c66148349182954be2f88c00aa5b12bc2f0552b8c0618040a682ff09ce1332606c5f118192c461c684d716220f5aa8dc2cb2a3535a60d58d68a2eb01648ba417f84da05fa449d52b116214bc449552b8a5a14ac44a5529868a0e3426b833100020c22994c4852652104a562c0331589549e0a08174aa4b125416f8140a8db08f4a3653fb87060eb292bc4fd24ad1afe1c9802b27f61afaa91ccff02b30494656402f805e0562a56d4ad140d5486242840aaa3f01640bd5467802a519aa8ec0a303a150561639414aa3718b430c551984165232370c2cb0c56042235ac6b50dc1051e29c81468e6f4e042df8736a3e3175c21546f7809e1bda2d8c2d923e1086610c85b0aa2f019497d55158562192c292829f03a52d3ea248b4e8deb124437a535985ae4d62465c2d7119512a61a284a8880301742005513862a37540125511831e543e0c09000aa17542c05654e38602053ca714d119a220d6c699550d8586182aa85c01b0205542614c827caa0f004c00480acaa0b33ac0c18fd6aa0705b47f15425880a5092a80c4e3064d53fe0098009014d4f1628484cc98070e946014cdda78a34cc0c48cdca9fb0b3c30e54fb81d2040aa7cc181031a336aa73c14d29cd53de1bc82ff061e1332a7accd5178253ce5f28acf29e3062c5d54ad195a22f42a77d43924d153b604482b6a9d73a8c09b8da69bab0f846ea45c38426170aa74c36321c52ed60988bb4a993151ca2f4ad195a2064c6024cd799ae5322a73c151039d5396270855aa9c7142429a4da9835606a46d453c5830e064c805425f85ae4f1412f42479c9a091a118c2cd0461538616291baa9bf0b3c2e2861c99af504ca6f818919ad537ea098d0095d312cc57454dd814200926eac2111ba9536e27091428ebf12bc3af45c38b863e6a1ffcb79081a090c20543fb87fe0feaa6cc24b04920b340b251e7a3ce42a2a6bd103225a0d5c693536f859a4dbaa6ac4df063d300e26f8c02a9a70a8c14c824ca9a3084412654cf80660932a66c29904893ece02d9174978308d45e04f599f663d640c2819119ad3d66661818b1eb13ece7c38fe903063402664cfb3199206140c88cdc999333240c58f5e9f673ecc69981832015532e155829d049953267e88ce7031640aa62ad1af18aa0adaa63c05b01bd531625d84af0b9550b628985fc9af335e40d88f72a7370b549cd5019a85a40625fec01317f9530e26384b50ba136366c681371cf9079610081e4884f109c8e65447a88e1bf20f2c19703c953060ab82071c8d24362b182c1121908b65bc822d25220eaa9d1c5bb2745) (ReplayFast.packedGroup 6 0x35403941ff80062de436180a31f6607fa28ac3b7076a2d02002c00500d6149400185152ace0dec2af4515800a01ac29285150abf000c273846d08b611a43618db9075a2b44a3683350ca51456002806b0006378c273814d06f613ce9e282b489ab0cd420742b580d60acc15a82a915a2064ca7a4005800654ac002850309e5133e2c5858118d10016001800506da01ac292952b09d62de456f82b30542074c2ce84cf0b1e064c0c38bbf0a0e2b44a368c2f18d631a463782f9009213541da85150b4a0cc43f593b6899f000c00285250b3a2de415982a103a60db4035952b09d6378c56f82b505522f645f58be505f201241da85150b02133c19887eb15a253d4349946d0a0e5524363400580d61494001952b1bc6139c5bc8adf056611b415a82a10552116c157814d0d8636e41d694250806028c1248005278a14042ce855f29e90016001846d0a4a1b0c5bc845b075a028c56f80050b3a157c5ec8beb076a1604537455f8b1e2222002c2a1000636e42018de3055e11b429286c3284a09245bc845b075a028c035952b15be0acc15a82a90a0613fc44294f50bae064c637400380064bd400284f389e65592298c187177d000e0018c2f000a0fa60c98bd8800b000c0028ad9000630bc5ec83e907a512ae1dd8b3287d3000c6178bfb000612aa1e9c189176500160a683e9000a0f4c57384e1278a556a254c18915950f4e2548301160e18040a693850a6217cc2f88c7718fa1f241e985050a6d14c6180860308da0ad4231845b029a316c62f84e10bda16b463044a9806a2b7c23182a906e24a54a93400587d20c040028b0715be180c15986010552116c234814d18ca306c57186c109c22c4c9e284cd17ca0e3c5df850118d207dc0ee89a706e2315c4db8c05086a527420589b487d30c040028b0715be180c300845b08d2053425485310abe306c634838d0a0213342728c6b0afe315c20583e908c6116c24f8a888aff118c154864c8abf2b7c23182a90abe30842bf864d86e243fc5ae457f829a180430183010a0213342728c168097016c025455f8dca00141c6803506022c1c56f86030c0205342af8501099a13942bf8bc90c9a17cc5dd464d9792016c22d846906e24b945a8841314d115fe02d818917de17cc0258be08abf2f140c48bea8a6312a418086030c0205345718aeb0a0213342728aed09af17b4aac44a989522b3c00284a915aa0e3457185810abe149458382b30552135c2ce89bb0d1e07dc568806125625274aae8aee895300142c0855f0a4a2c1c56f80350a62133c2bf859d0c9a0e3435f8a6b06e21a3c3f284a9161e13942f98b1a8d1f157c15982a903f601344dd81df138919362c0855f05660aa432687e503f601340c48bb08c9b149415982a103a62c241c881af12e115fe56f8005160e15fc27285810abe149422d846917aa16745f7838d14d60dc43268be08aff00d400285810abe149458382a9029a4f140b28bd50b3a47041c689bb0ad22a0a254c003029a12a401a8165034a118c180814d08b6180c23682b50b5a133c02d8005071a15fc366868f1ace4d3c58e802d0be2550457b837125c914c600285810a4a306c1c68be51836157c5838adf08b611a42ce8a6b06e2315c29884e518d6193620583e9151514c656f8b0714d6157c154814d278a2ea45df91c103ba26ea279c19329e107fe01a855f15be0acc154917500ee2ecc59981ff03c6211a26bc1d903ba013456544aba61e0bccaa544a9aac654fa002c0031852310c002949d17fd0f4e30185ff29c9001662785ed2aa6314a001c003188600146278bdd0326062456e8bff176e4c3c91c400597ba064c56e82f317fd000e5fc8003071a0e3c0028c650d822c4a002c00517f2000c1c6838f07a612a43608599163d12a65fc8003071a2fa4aa18189180e2f0c98782f3000e17b463b43d3960e1f246328aff016d000e0028bf9160e0ca456f80030f920f4c63280b717ca02c42c78a6b06f20154a2080d50fa62c4a1e9cb0700061f24002832915be0acc15080b715fe02440e983d3006a46f40b243d3aa860de42c58a6a816f180c15982a90ae2034428181f48007001456f857d09e6000c3608b1316922bfc57a400389e615f40028bf915be2afc6328be51626000c59d832d177e061c5b08ae28007135c02783b707a612a435186a100061b2c34586910c9a54a405b84ab040214c255fc00509e615f456f8aff169227145958193157e2cb498782f3168e17b45a24aff865a2bfc5b28bab03262d845654b65831606245678b6180aa309257fcb0303122bfa5a4c3b71ee25512582c5030af513ce2798bf90afa2c140028adf0fa62c9e6b393490d191f4e3008c651676135ca9d832d0d122efc34892570bae4c1c63744f3800a166458384e1000a1f4c5e684f30316553a279cbcd17ea06245718adf03123014179833518d631fc5b084f318dd2c1602783b71719271659d8b2b03122c9a3e9c601065a0fac3e983b7169100160028beb138a2bac634818918122f14179930f2ac127160c98c688fcb0354934400597f22c1c1da80052aae1f24632858515062c1c5fc8329076a001456f95570f9231942c28a6f06f20e3c58b87e5095e0acc15489c500b205ec0fd8abb81aa4ffa3f2cbf9071e2c1c3e48b1708b611a4603833528da104c5b28c7707de2a623e4c6030bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x200c8c387a10232179c08687e48e97461c40184bd0046006426387a10232179c95a810d0bba3bc40c48f028e3312f40118019098e03d43ca87bd0e32200c8c385e10232047409b85d71ab91c6638c87d701aa03d43ca802300321ef48c38119267a1d2a3f2c5dd1e911f5e3eb8129097a008c00c84c710061ef48c387a10232179ca0847db85023b623ebc0f50f291d1e16387468f6b0c0417f83788ecb121c20947119ef63d940c38cce87df1f7438883ee8e8f083c14082488e2311fc243848508b6117418181070e211d0e107828105b609e2388c4c3096a004400f87db0e2204dc3b280ad0ab636ec408852f0ecd1c463b287b487df1f7425e83010046006400884c702060fbc74f87430eca120438881151c8a178476a84210e8d1c4675687110eca0c0474f84c3097a522c98a87af076a15ec767471185fe3a4c008801f015235541c787108ecb1d2ca4587bc8e870fbc011801102061d0c3b287b5091216e440847b58ece004400f87db015a02546aa476585fe3a4c26184b509061204756855b1d920e342dc87e08e870bfc74984c3096a1fdc24184811d5a156c3eb838d1d910fbe26184b50022007c3a181370f6a0fbc3b287f7090612042ad87ff0fae02b48b847b5826e004417f801f1b3e02b424087e48e8703dc3da948b0e851f9607b87f68fbb1f748cf813109461d2a3eec4bd098e178463f8c808f9f0c0c17f93ac8f9b175ca7047c7890617fc18183050f8d1f2e3e583bd076a37c23e5d005076e37ca3e4c003173e31940c78be88f8f04c43f247698f8e1f2460c87a68ec31d843ee852f0ed11d86294852b0ec11f1e3e484c3096a0c0426382ff06ea1294316862f0f9e1f340ba926b08fe12043e585cb0f8e154c2dc8529228241d42c89162910b063c0c0900a8c9b193482348478bfe18ca3f5c2dd24691f2642387eb0f91211e3e4835906be0d1c18091048fd70c0417f87eb21b20d9486a47eb86a60d3487247e5892a11c23e4c3010f92444418087c905fe435c1ad91028f930bfc3e447d3835236b23e4c7c921c60d2489647c9869e0d14877476385ca4612372c48127c91b361b194088d9746042d846c785ca050235fc205234d1a8624d8499233d1a4e16382f08d1f16e43eb4653806230b2326d06708423bea2d6c2672611169628b851b03f515fe25784b90aad157e02c92e48a63461c48244f38b3a07444b444d7831e409a26ac6c301462de2267c47f093d0fa603e82eb059618c20ffc4832a35001602180030ec64fba001c003000a2ffa001c005000654ac6f1823d03fe141c91d8005188507fe0028bdd176e0624621400580062de402181ff000a0dcc361807900f6015415ac0a301b9001615a80032a5600141f4850707db135c5e843e9856a00146068c01000b00140ff800309ce116c23482f309a90f4e1b792cc800b000c27381ff2446489ca9580050a0e2de415a8e4d0c060bfc300924f1b82555402183d307d22aac2678c5d18120bcc19a8c7907da2da2267c00309ce07fc91192272a56001428382b507a60ed461585f118750fa61f483b507762fec6158c3b1666106c5ba826d0dae37621f4cc3718f6105c62e43d3856a000c27381ff244e3934a9580050a0e180c17f8601249e55545bc8dc1153e2a646f183d302e628ac2ef843318c10f4e5f8918714a100160018e4d09ce07fc9139223056a2de400295551b820f4c5ec8beb17c20ed45e88a9905e60cd45f783ed16a90f4e0018b79056a39340028dc12aaa139c0ff9223244e062426b8bb317762f141798335076a2f242d28b50800b000c27381ff244e0ad40028be103122eea002c00309ce0ad400283e9099e3d3419a8c0a800b000c27381ff244654ac27f8e4d056a00145bc86010bfe172c1e943e98006139c15a86010bfe0fb42e583e889af06245d644cf96aa06245a843e997de06245e443d38be631dc5f785490b222aac0c48f5d17650ad6002800309ce31943608b13180a0cd4a9741ff800607fc15a83d32ace30ba1e9c2b503fe0f4c1f444a984da472a1e9c0031bc60ad40a684e709e50ad60018de315a208f40ff8ad915da135c57141ff95a2000c27383351bc608f415a81ff2a56141c915923d03260ad6194860300060bfc30084e703fe493ca958507000a2de45738ae315d62bbc3609555076a0ad42a486c31c9a557c1bd42b581c2226a0ffc1ff17ca07fc2988ae283ff556c00182b51bc5001600281ff15c62b3c254800503fe2b8c0018b790a4a0acc15081d32a56141c5778ad128da55720ffc00316f2149415982a103a654ac2bf81ff0a06133c61783d317b1133e0ff800316f2149415982a103a6157ca958503099e0edc4e244cf800654ac0ff84ff0a062de429282b30542074c6f1804305fe118c15485ff055e05342af80b70b46133c05180990d8639348c2806f2a26173c08b8635050209ea267c2a9056607d41578dd904fe21a4424889702da177c5e541ff80062de429282b30542074c267859d03fe157c28a889b00062b7c5378b7908c6028c72685cf1545157e00180430abd07fe0018b790a4a0acc15081d30afe07fc61b457f80062de41b78fb301461b0a0ffc5250b3a133c0018b7905660a840e984e708b611a40ff836f06e630ac2bf8bfb05e60cd461c8b5b081e16961f68a988aff000c0ff836f00860eec599855f80aa) (ReplayFast.packedGroup 6 0x6bc57d819303122b1c5c0874b80b24b4239fc003173e063c6324737835e2bea398c00329e61cc45c08187158d1cc60c0818d15951c8639085690ac2274a390c9c10ac62a7a389d3b32a7a26a2387cc7100062e9c0c78bf489a30b1404a84d08e070aac14e82448dcb4a8c0be41b782ae06da350c011013653722f3cb4b192a047465644c7802213841f544c380222b2405c433d801a0cf225ac4b5098636941c68d9689870e441c990e2896b44bc6d6838f21e112ae52b843514b90fbe195910c82d316e423a86f4802305a4008870e8603030c17291ec85ff0b9497941698bce05a43b483ef0602205c17f8acd0d410c0600887a685ff0c0417f8a6e87df1da40b480110e621254251830388fe110a0b4c3ef0f6a179c0b485a102d21da426386a105520c0c8d184ab0e7d0c0e31487690932126c0b484c3096a0c0c17f80d50b3a2b6433b855a87df179c1f780110c6600443e3873087df1da400883ef0e61131e00892bc87df05a400884b50602131c21f84950f8e172c3d783ef22f244a41da914c8d1f0b1409c459f85ba470228ac56102dd135e16f83e8897b4c140c18191202d11ae9978abf031e06047f440118022179a177c4d702f90a9e2c69274804706c40d49056803f07a42d6401182d2130c25a83010ed20bbc317862d0936126400885550dca1d84034919f186631d462383b50fdd004600882c902d21da41778499093618bc25e801f00461494325919f055254dc3819525181e3ef48e0402395b21b943bc8019233d0046164876905de126424d862d0c5e130c25a8ad90146154c00c86a102620a9c00882ea80330acc4e2401185de0b9c317862d098612d43b4849b09322b64051855302d20c0417f80110f0e470425386a1165e1c4c57840118ed20bbc00c801f09320b9c317862d098612d424d8ad90146154c16484bd0046004426385e1022a1d3c235879d05023ebc0b3936d04fd11ae25e84c70bc2006400f816901a6130c25a8553000e1ddc39f846b0aca31ec8cf42ef85de522c3a542ef85de120c23f84b5098e172c0b483010902130c00882ff003e156c056859f0ec21db48928dbb22e644048bb83b5071e1a3c3f942ef85de1e7428a87c7097a131c2f093790e6d0bbe3b4851503fe0b2c3e3801900220b6c1778281298610fc0ba80790e411f761a783691a1914563ee81690b4112ae255851518960ef459b44ab82d20c0461b84ab185111ae0b4830115fa11ac5798c48959b0c0417f8acd15b64fac5694a6f982a30423eec7dd098612d4008801f0946125453785530e9602b43b08dbb026e3b223a5c4bd098e1784164939d05e20b6c3a54a6f898612d418182ff0dca0ea42aa80a30e05204605183a88fbb130c25a87dd0aaa204425e80230022131c08085e102ca5054140879d000e1b943b047dd8ed2008c00c8011003e4e743ee948b01a6040c21f807901bd1f764088769004600640088103087e4b743ee84950e4205d2408c769096a131ca9a474b8f3a1cde00c84bd23e6007c0698169060245ec8958e3316324082394c17d29f25412390c2ff1021132e8db82f481f311d41ed80f90e6d0c16171814082d32b7c2f38a6f28321d2c37285990a920bfc18184810752518425e84c30af64d5c16380230022040418284b502d22b743b484cb0602131c22194f701aa02d439481570e410c1625a84c70b9a0c12573c18d0302063c66f4a6f94de50642f38adf0c5e130c25e84b50af64e742ad85a294df50642f38adf0c5e130c25e82cb14dd2b7e387873115bb179c26184bd262a15ea56cc0190172467c15082b315ab000c0e64abf9fa206148154aab871e36ba0f8c2c903e12a2616384fa8fb70b1c3ed4a6fa6ae15ea534cf7f14573f1c0c48f68902f006400880788ec7030c3b147e1853a09b40fa476d898612d42aa8481228a1d863b088170eda14b43f0479d8bb21e724e2c003039d25a6876910f069244f2408c81127c24f7a0f8c7eb03e2377a3c3c00305660a840e747778eee14a43c3481186020bfc40893e3069222261ab8d0e90230c0417f90d50d9a4412403c32b077d135e26b90a690073f348408181203d0c1617f83050fff121420947bd84e201f22f3c5e70f791f3e1e4838124351e860018de48f2b11dc2de919c8ecf0b442a386168ecb0b449c4474b89121f3a38ccbbd1bc10e5e1e483968bcf1e842f38023002204043b3874b0bce1e5438c84bd096a0064008816702f61d943ff8e6f1cb6060472847ff896a131c2e685d10fef121c3c0c62b0a8e4dea3b3c74b0bce1d9a3b2c2ff060a16cc2dd85bd10221d943fb4767896a00440b487670f021e5438c802302ae08040808e468fcb144486047a1898e12d425e84c3100e1d2c3c085e70ae608142b18719004600440808e6c8e971d2c2f387950e321e8440885bb234a1bbc33a939d12221d9a3d0d3790e971d2c25a80110bce059c3ca82bd0e321e84408847d0b76469437786f30cea190c48881390ece024491847a18f2a12d40088167098612f426385ff059618ac40385110f42377c7c381570ecd1e8628887950e32008c00888db02021d9c7278b5f1cd206640c085ad1cad1d2e25a80110bce059c3ca8719098612f400c84c70f424ad410585e30bb24e8c408862b100e144480a8fc5030241ba2f3c74b0bcd1f5e315861a8bcf12f40118019098e)) (q (ReplayFast.packedGroup 6 0x128a1d3c78b0e0a14940078151002e054c00e82b708ba11bc05c80ad074e1d64292846f002e02e422e800f003a02b41d38101029e003c00b814d00f20dcc9fa8ae502562d4a3acc4b7001e005c01084c902a6053403c830d02064fda3aac15102a61d541638ab9056d1d5657d878b096e053c0078151002e13240a987fb056e02e457b85cd01aa07d43aa875917da2f1c0ed8b429007360409b8e6e8203003c01081008ff70ba425b814f099205342e6875910051e2e38287fb14d20b1c3c5814f029a1d64a0f81ab19a6061c7b44a6985e21fee0a8815314d20adc0a6814f11191e363fd85bb0f1929a61748afa8f1712dc26485cd029e0534388c71115ea3f840c18cf48ed7030c0fa470981ea5302382c64b235e0b1c57d82e90e0a1c243c5876b096e053c0078021099217342dd810115ba396c73781891d791e469a98f5e8f17055c3b7c14f029a29a2392c14f029a3efc807818120d11c2616382e9098a12fc25b87250f224c54563878b0ede15ec2ad856922e51c1638487048e373f0c0c48f648e131c2425b84c9029a17340ab871b1f992bee0a7814d08d52be67eb818520a92bde0078017003a029c05c481382a2054c16494e7023e0ada3cbc7970b76204a38dc71b0b761c2257ac18d0302338a579caf3025604b464a4af399fe04a473d4af195e22bcc09181291c752bce5788c9b023a32ca578c12b025a04946464aef82463c32576c2c9001e05440a6801d15f2539a575c481272d2b662ef8ad895bf120c5b8854527990c2e185924b1f391e663cc852b0f2d1d663ac85bb0ed52b7607a87588ff71e642de87fa8f1b16e43c64ad984160962449c3c9273121062ec886e9073224c41c88410a52210a569c1fb07d607d2568c1fb2892031a00cc003056600640e685990da92b36009800901512b2e16f9272959311fc1868677087e119c2064ac7892a1fca55fc2e52345051e0d08146953f0b94061813c938b0b944e246f58b7a1bd21d9c3b3076a18f437c861e94df54944a78b7e898f06642634a19833247b4263c1f5235a131c0e649f9881e2c042054687892a1a1a4e2c495234600440a04971859e18624b2c26d17e1071e0e081c7056d25461a783cf24824c4a4a7c083007200424a5cb7929b60eaa40bc06123fd1fce24084a28fdf00f4601832709c618723e4c5190f8f021c1c340118022448a3dac01129bd1ebe00891ee8f4f004462a479d802250f2063c011018d1cfe0088c50865f004419746ed8022376a36ac011169d17a60088ac887d700441f5425d8022097229bc0110a6d15b6008856c8a7f004429f4535802214d22e2c0110b8913ce00893d08803004420044cd8022497a234c01109990096008802487db0d3c3769544854f0a9c70f83b722250a9e1da83bb1c25019e033846907da1e7436a85e908d21cfc23182a92a4e1ebc02c817b252a4c0c01882b30542000c0e6846d08b617fc1d4875f0f920abc2799555054d1b5636a87a68f5f180c58247a788d24a6c91b45e98bd21e760338ad08bd31c3c03382a105521b5417585e900f64c540ba46d5a5364d1436a4777876e47d23b6c03706411d3e1f3827d02ed1b2e36586e88e7f1cfc23480670c024bb4a99473f80ce0fb423447378e6e1cfc4a58529129d1cfe297852b13ed1cde4fc89510a5a282a157c003055e2e1458181b117d111a60338c0480eb23dc29588f880cf1cdc03a806708d11cde03a8be4895318042ff84e32a7111a6001811b970a06145d5406780ea046c23182a917ca2f742548b5d08d20d6c1b4806717aa4b9c56744a988c60aa487f86e708d209b4a93411b80ea12a4001846305522f945ee8b8517d6046c5ec83b503222b3c9878bf32a4e17641368a18823712a423182a90236549a36ad5312a8d12a694d846997ca2f741a78bd880eb01d425480370e6e4d0c001846d08c6116c23480b702fa2e6c1b2834f172e1b5498d47378952118c154873700ae549a05bc18f016d1cde03a92e709511c7e39182010e3d1b56aa99299174a17b45d144a98daa1d8425446d580062e6c0c98ac6855f000c1578737173d0abe0d581a9162d01d6001874f173601d415784a9831a2b8a157c2b30542000c0e68b9b055e02de0c08bbe80eb1d3c60d8c4300062e6c39f870f08da118c154845b0bfe12a41a2835d185e2b8c02d80b70daa1db43bb86cf028201d406a8b13075206a41c788bc8eef11b422d85ff0ebe1ddc1d4476d98d2310c23182a9167646141dd81df11991b562cc926c816f0acc15486d503f6166405b87688dab0acc15490ff03ee142436a44a980061d3c5cd8463055206040c68bbf15c601ec0ba8b5d2a4e1d8c254474f80061d3c4b5476980060acc23682a108b617fc3b6474f8e7e1d3c3b487608edb0ea49f840b78eda02dc3bbc0311f951db602a80b68ed30d6c00182b308da0a8423182a908b617fc0c7818917021da41d481cd02ea549c3af826d183d1da60188463055245645ae47618326000c0c78ac68abf000c0c4818f17010abe0088031055e11a40a7855f00b24ccc94a80f127a11d3e001818f17151cfe001873f1716063c60d473f8e7e116c23683a70e9e000c15982a1039e118c1548b9b188606ac1c6858f12ca25c41a2859d185e43fc8c288bc8e9f116c23683a700060acc15081cf0e9e0d6c4b5474f8006063c0be838d12ca) (ReplayFast.packedGroup 6 0x19bc24a870d0b9e1d8ca92810b15961dea3e1c7850fe21f7c40a856905b21ece1e493708eeb173c3ba82fd05f61a043ea86e90f851dee3ba82fd05f61ecc37f877b0fc61ff62d8849326b51ece17e82f905f6253a3bac47d08ee1ff23a0c44b0d621092337c7410ea611f4337870c8e831c3417b82fd05f2120c31681ff094612942d98745091a175c217843f08461d0435886a907ed1c36386872f092a173c3d993150eea0bf417d847713da1f1458487c10f6e12449ad931693db1cbc24a85cf0f6611dc17b82fd0b724d9c37786ab07e210cc3db49c58b6618342928c4c929f201424886b30f111bfe23e82f705fa4d9c2dc922c8cdf0bf417d866f0e824d9c374868109261cf2337c2fd05f610fc2e784a5091a1d14317873d0cde175c3a686ff2365221631794888ff30bf417c85d708591f0e3e188eb0ff11f563ea82c50f870bf417d84750d0250ba3d8c63d0d621ec23c8c8850f211efe0df81528f73031c0a247b583320a6c10a81cf235a00ec012444b85f60bf431e4449889611243d8c5d7084514e629c811a8f47120c30e40239b52008a3cec4950f1b13240a0478b830e06347b3476f90264a523aec41b082e3c22396c0c303f11c967848f15082e3c32350c0f501ee27b22e2c4dd0a32046a007c00f0f1515b600787a28ab7003c4a7453f801e271229bc00f14dd14d600786a08023003c00844f3801e1ed2264c00f0f39031e00780c6898b003c29b44b7801e15b2234c00f0a7d1006007853482a3003c2e2414f801e13ca0a6c00f0801046e0078468804b003c012401d838e059200cd2b90c31005e021890c801f006457d84c90ede053c0078017029a335403c87b9051212dc314811b1dba3eb4166855b003a1e343d8411b95f61324144811b162e054426244b782362bec2648289162e054425b84c5976a1cb225bcafb09920a2400c84c5096e0b3416785550eba1efc3e1852b0e491ee657d84c90f71006657d84c900312c5e57d84c9050d1c960a7814d0e4a3ddc0c28fdc8f631f0c2dc87b0960b06040c790148f533df47e281891ecd132608d84c88ab7053c0a68f7b1fc2061483644c98ede0b9c2644021831e395a00cc0190402008200ec4c5096e003c00e855b015a2c143ae87a91af92c4e16c918c961f041c2214b09892a4a3a3d4c7c30a5e1ea2583d14b076e38c2582c75d012a1ea225ec4bd260a3da40c58fc6893b11fc21f849c96073e0c2384b0185ca1fb257fcb79007e104257ec5a10a2e168a57bc5d70e6610e49af4af582b61eba576c059006a13943d046bd84ea09cc15b41c5871e0d140e292a70d7916ae01d9268845f08bc2d54abd80762af2572c6111671286626085568193017450c80c895bf08fc1424add89ce0cd255cc03706e64d0a534c4af06452866066813b29d9243611e8fb69027003400481188f9300d49a147ab84da098407847a3826613cca8a47959bc60eaa3c5c2e1033207d40b885ff05a21e2c279813328fd1e2e16885ff05c20664a8a92111431008e0118d768f1312448f8470785b21c1a0e3c003038d1e0e3148ade89a311ec268477f81f61e52331c1310cc51b361ad86cc89b70b24985402f89b600ba08fc2a5023d1dce1cf87c88ee314f45dc472380062e6a38fc2e129551c2e16a8be28e0f080c48646ed89224d62365c003280d079e16c81e6874f54ac7e4415380062f0208fc2b30dd9040616d8b6681530b442a893828033040400c86cb023d00661d3810102a6006416480218ee61cb438f870a8033539c2a48151029a0734007801d015200643b887728033003c010870726ae0b7400c8a688e0f1dfc39187058c5e522a0a9c3a702021c143c181530f461c1a0a9c1530ee51c160a7815105320b243c5877282a75264396411f85a2047c0a946cb85a22ae225fc0a324cd0e9e080876f074e1cb41d381310d9618cc0a9c15102a612fc3f646cb874e1c1416882cd0f121f0c3d586cb23491c161d394e7157214943e18b0b0dd2460456e43a78592539c292864b0ede053c0a88153029a0e9c38282b68fdb17fca5247a3829e167c5769496820304043ae4783898a12dc0a8814d039a2c54a7347718e3e1cb23b7c14f0ede15cc7f2818520e115ce0c0818f202d12fe57d84bf050e0b8c39644bf829e053425f87050bfe13264098100897f0b2c178878326f20b6c26284bf0ae6053c264814d0bc61dc42ec8fcf204206148b747718ee2158c48a4783a6f2131425f857305b61e0c3d1816d029e40742b487ec95bb16c43d54ab98a8e539a534c2dd102520362eb8dbe8ff70b3c5da479b85c209fa37ac0fb0de91e666de81371d9d1e5e5f782b687db0edc1f6478d887e2e7208fc11f29cd1e2ea4b81f68eb712540a04759890249aa3aac181031e404a3a8c4cf08fe4c8a3a4c4390bba17e238fc14f02a20b943b541018992040416d84bf0bc61d2416e82df0e3e17640a78fe302da1c8a3a4c10105b61d6c16d84c9097e178c16e877104021d2484185d70f351d260a7814d0e0b0b9c23542278cfe19c407a822688bb0fe41ce41018202046e0a7814d074e046c5f243a7829e05342af80b7173504060a8815302020b2c15b864b0a4a23ec0988748820312dc264870515f61d541d382c705d21734080845d0a4a168c76980f50f311176292878d08ba14ac2d1879688bb203423f8751092a))) (q (q (ReplayFast.packedGroup 6 0x2e3654f876308c6030c17281310fd647b43a280630ade4ad25c5c15703692e16462852f127d2e06170925496ef025440c4b758ade16825b8c0bd0182009210bc003042d2da634e889296cb31cca1085250a9a192c5f38c1d029e03045694b6181ba037c01880ac914f06649019515114e000c3e241e585aa05b40f24b5f80da33025aec63129152d6e31582cb0ece151c0e9946d039d2d5617482b696a7066c0694b5185b2529a5a7c2a516cd2d368c3898a968f2d1c1c34b4b8a5214b44634b4982a2318a5a3c521056d2d162b088cc803b138400e49558b1e255243dc54310f51e76171879c81f310d407c4ad985ae2b6255dc055157529be6ef819905ba54541648a6e8767124c1d94b438f0e2f3a56cc10d15b12d0616885470c392cee04f80e09673066c0ce8386966f025441b49e381ee278a599c14f01b92cbe475889ba3ee224a424c89b0ac62122596c56314a10c5e18b84e8842f066410b4b2b82a6515237fc64b0dfe545258fc1911efd2c7657c817c963700dc1934b198d862ddc0e74b178326061c80b4acf832606347e347618ec22b3a580c58d22892bfe1888378899b13340e64af9aa222be257dcdd71bf206146f6477985b612b210bc171042e130c15b4613894e1fac13087788b57066416485aa8a77184c29d92468ef30b740cc87ed0ef215bc318477985ba066416492af056e15c42cc87868dff14943bc4217842e05cc37f4ad182e21faa566c5bd126529be0a981cc946711549524a27855603c42664a19850a0baa507c037006610322d5d1d50b56073a3c8c7911ee63f640c2906093db3f9483881851efd27a68638d0b03163fba4e2c19905924e9c8ea464f895e193a4b6d27512aa44d42c3913e92ab160c2c6913689df04cc277494fa42a07423b0c76115c522ae6458189190522a66758cdb031234a2453c1d309c2073244fc36b06be343a44bc375006e0dea444c457175d21ee0ae8c128ffb17243fe486d891213ca42dc1991601216601b929e8ff31fe404e8024909703dc07a8858807f074c0e8803f099920f628e882b81160e1a40ad28b13d216e44f1480f841e09fa29ec54f0a7a046a3fcc7f9004920262dc83f4900b4f8c366888921a91ee617287b89003378c7db840a8ffb0c64a9047f9899a4c723fac54d0ba11fc610a87ec8fd30a94a0284cc8e17176438547e7898a1e1a3f1c5d923261bec37e867d0cda1c2a3ecc4b314311f162d684ad096e07da3e0c01b01ce38aa3cdc1730f350dde186843f06ed1eee2a6853b02351ede2ec8a0e8f63176451947ada7261bea3d2c4b3249110460cc82c923aa073427083351bc610423cfcacd24c51e4e8cc946e8f0b0c441d5477d8bb225523bac5110bf91d4e294852b12d912b6300921085ef0bdc256474d8bb2289a3a2c2dd0592066495d8dde8e830b940988549059a06645cc8fa3183a1e1c05284b718e62b422b3c5670c3e13e41df473d8dd64e7a39cc9c50c151cd62ec88f28e5f10ec2dc929326cd1cae8e5817700c64cf238bc71710f51c9e171879d0106468a38bc8a70e2e2b2c415471791561c5c41e872710b603d48d285bb0dde19d44884727907a20ac16f88a7092a5014a9282c7230e0bc4436881317fa482c31780a71152179410385d90e3b39c409b8d828e2f229c41582df110a22a438b885b01ea46949d186e9052246048c588968e2f229c41582df05921254a02952505d6083444288a9058a461c43685e50bb246ec44f87170cc6173c033471790da212c0bb82052a051bfe26287b48d6703d448842fb89022d8a139c27301d6018c08c42f982c24b2457f42f785ee1eec17b880105ee0be43ec847b08721df217cc2f70fd20be440082fb101e1b8440485d7087246cc3be92d708910bee23e82fb0dd20bdc35991a50f251ace17b91870dfe1e7a17dc2f705f62002337c3f32309112e05883c48863065c58943f3817e02ec01241bd817e06f21f8c5d70bf10bf60b6825a85ef1c7435982f705fa1c5c248847705f61a9c33784310e82112c1f983f10216177c07980fb0b66549439587470e4d19be38e86b30cde1cd4a92810b086a1d0238ec7b70d6611dc07b82f70cde1e9421882fd07e61a9c17dc2fd05f61244340444b85fa0be422546b38cde0bf417c87170922175c35987a50fc610dc23e84230f8a475c37d872f16121f048d987ac8d671acc3ba87390cde1c5c359873d0e3a1d4a39ec47d0f611c7635987170dc210e42eb849105fa0be421191d70df61d348d9873c8d671c5c248952502161acc3fc847d23ae1bec565871d262a4f3c3c247178f6e1d14565880508fa1c5a3bac47b0fce1d1423d87e30fce1fd423f877524d51f9e3f1866f0efa1acc21b810b2a4a1cd23f1c66f0f4a1edc21b877c8d670bf417d84910d661fe23d8c77d086e05d23bec2fd05f20bec24887b08eeb10bc23d952502161d0438bc7750e2d1d0624887408eeb4c543be87750fcd1f7e3168b4c8fab0e0c08d44a1890618b4250474185fa0be43a047c38b8e2e423bdc33923fe12bc00483228eeb0bf417d87fc8e2b120c31484a08897112c763470d87920efa37fc2fd05f612449ad8b728cdf1c343378acb0eea1c7424a85cf0e2a1bfc21987168eeb1dd424984910fcd1dd6386866f15962dfc05884950ec61dec21793d5094a18bc3e182c50ee91f0e17d87c28ef7) (ReplayFast.packedGroup 6 0x1e7c2d842298452279432f86719422546452e465f8202003c0618904852f2ce423842298202197c2a389a113ca291c52782bd01ea11ec16c84930ad20a5c09c809103a229740aa85d717b2189c52b86f9090e19cc1148b40852f15a424982d90cae460414b86268cbf18e453189a10ac6034414490ce8b4f154405181d11722378417980e08b2f12bc8de8c348a67464c102870a8957121c5de437f8c5601f4129cb4f16b504062cb82530dc2258c2cb8101059e094ca1385b30a8a517c24486e114ae297416080f708ee12448ce86b90d5a0dfc32f936b075911a605080e084a7165c1298469290a230a234c25312c5114e2488bb284a7165c0808453290a1f5c49782c10b2e114ca4281010c561f6c23b80f711ea24749bc82d7012a234c09c8201032e195c129892688a7291c23481010c36295c16080f70f52197c2298a5c88d3165c0808533142217642f28a5d092210e4a46810d16e612ac10486fb0b8e517c7cd867d23ae166423492f9085605ac194850a8a67241408085ff059e2ed45238a5d149e14cc4d080c3176114ce24881010b2e076416c8bd914ae517c2998ee517ae0372224d4510bca502c78a42978bae2972113c0bd27cd069e2f68f7c82f33f940bc90828203165c0d39485118604042cb81a7059618aca428297090e18642d988e30576082c16b935711a6065c1134297859618aca4288e305ae0aec105935711a6065c33f86710b4e24ba080c597034e521408088f4834f258c4f280f502020a0c50885d905ae082c2f28a5d20662b6433d82bb0ce6069c14b41018b2e0404224896313ca055c48280f501862a7c48b8ba7148e2fa41448e492906358a224c597120a06f4171949512c627944d08a4f14ba0aec16c80f50ad2175c21c86270df21bec32c86a923ae1dfc52b84870f52291c2a28985021e050423091e317b6024451f8139065611224c2c53517f1245e17181bd122e04f23d4cbe908f604e22cbc7a90b2e26145318b13146a0b5c2ec8b5113ae0b7449d8b9d0ec62a7c0ca848d1566042c311927108722bdc37c86fb051a2e94333867d07b6096c5568189030a4794a2f4b51840228d416b85d91546124c2b48bcc9627165c53191870f53165c4c28a0714c60b2c3d48a35050a1764105925d13ae4e6c5a8867a8f53165ca568a6305962c4c92e893b01862a7c5598ba704da09c42eb87a89627165ca56898513ae08040cb8aa301a2124c2b48b131ef202c45d34c09aa322aca5d3d2911b8e035a5b4c5112055165e6078597230e1794a05851120de081c4ab897f05ae2bda485c3c928b91f8e47a87e311a51b4668281231e25165e2cb890b1185165e60786d10596497414286d1153e030c2cb81bd122f043c29a80dc9217303c2cb88e309120b2c48588da8da31b4448b48cb832e232a368cc0f0b2e1224165890b01a21b444c694b714051b465548bec8b2f165c288897f12ee10e42eb8685a6be46ca2cbc5970d0a030c54f86d117fa2d82368c5970d0a030c0988c0f059617fc5d346858da22474296892711ea464423d80950d091b466078597059617fc103891d0a5a144460480b10da2158449346d18b2a249c368849316d130263258ba797622e9a2cbc597122f252416c8c088b2f245c4e189b913a214441e482070b2d245ea4a82d910761be43338917151b301454646858d0a0e5a607d40f14ba258c2eb82070c7241fc9309082981b10dc9a64c0b81f616f49d7877e922f0b0448b44ab94ae297425583db17492fb61038bec981330144bf4c0782da270a465c493119530162888af6980310e45fa4aa98ac65242323c28d0c8d19ae21c8aa884a7124c2b491810cd6094c33f4bff8342470a5fdc77f2796169a5fcc3ab075a0c6c1c2802490db152c43647e7a5a609fa34fc69f0fcd2fd62eb9361279d084e15182ab04262b4a5f9c0c301bd2fbe2d88a2897db055c7bc47e38ac61f8a2d3c2bd0b4d2fae1048c40977f14445df41d5849618440ea4be9812a258a39ec73d0df12f9e24885d7104647649b44bd9870215a45ec4be3a3661a7c4494be18922175c9bf88228e17158c3854bdda73e168a1f7c5d707dd2f6623985d726b92f56241862d094520261ed880897a3132c3994bcf8ef21ba23c4c32b0ad21e24211810b08a2112c98f4ba3829e37a407047b3870215843d946bf8da60f2435f4779891e4ea22d5c199059204c430987790b5616645d184c4979b1c2c313480781e64daa3f3c48f07020f1c403479f8dfa1b4c35f470b8dfa19b437d867d0e151bfe37f819905ba0b2445387790f3e519438f856f0fcd2f2e23f840e97934ef42d04bc78b8211a25ddcbbb06712f162eb8491279e4b5c41148cb857a232a5e1c20f04992f063169378977f16541c886be977b0b4430e945f28dd08c6118946e86c3439489683611a51093e8fe824f298d2e061448b81050d2eee40b8bba8fe3066417087f09777140494d81f883e307c425348ed821a23b24f9c0f501ee27ca405c4870b8e202a5d2cb73021a2e925dcc0392a152ede08688e8976704342ef88229763067c5b042ed853a0bb25d7c2cd17692eae5d58a588bb70a042ed4bad821a207a5d5c5bd29512b56166819915aa198a5d4c14105c6218a5d3c2db0e3e0fa25d2c5df27b52e8e0b9859e973f0b7c0cc8b9d818650ec54f4b9b80de036a5cbcc1d096d)) (q (ReplayFast.packedGroup 6 0xbe61ff82f8969f11dca0e4b498a82168a5a2c4912721112e217844a9683169c11645c989762d2207fc5c901fd1e3604f878c8fe304cc3f8419b813a066a29dc5ff0a751f1617087c48f8304cc3e045678926159a00cc60100312cb628992929643055c1038f6a963f0a749aa4b178f0a2d123e9c7d31af206bc6b447d39f6a1f4c83141798bb205b410081789627063c0c68d2895b3055c4734acfa26a43941c98da6958b025441a4aad8bae4d7a427c50525dd14b679b91330832443210fc197043d0e5e2968396909321242b48561109d2a8e9b986e8951b15848cb94b90dd10366050807101b1289e09b8db489170e1c24547ad8f5a2dca4c1c08f144d1b7636e950c8997132c99c461788de185a3a9c9810ea6260a518cd0b28e63e32120c05d2895075e12081d694570b840b8880e811f067c05e83850136023a513c10113db037c07080c10a69272ea11807890db4d2c06f4573895e12c44364571a2fa15c20afc9ed0ae628aa07fc0ff02be532a2b9c57313d9242e1868374915747ec977489f874a037242dc351222120ee22b93c6900f45bc88f84211e951fde3fb8acf28191fde8388b1f19ed1f8e01a94ce8faf339458b94b120e11f56172813103322e641668b9706011eee5ba87b98802168a3dbcf2f0842440a3d8c05900e51ea6222932a8f2b4bd43ca81f88f3f4cb43cf85830b0e45423cfd1570b1a454a3cac1f5237e46f4280811e8f1b066416694028f0b15a42b189288eff03843b3c0dd00aa01e23b2c0dd271603823a7c74f0e851c2e0e081bf07551afe25d947480ef50cc03b46ad88d6371c66b46858ad22cb2339c5d70f6d197e29a80e08c4b12145ed830d1dae119c40384128c2f11b4a1545bf8bae1ec22d7c0bf07e614d43c2419b83364c722d3c0a30a921e5425f4547958a35fa10fc47d0576025426b82f50dd21bcc33f8643043d109e2dd85f90db21b6c35786eb084d14c64558187032635ba26bc52f012a4a3417a41fda70216fc07d81fc89130b8c3c643198756483c18c87d4851f112c1474487853616ba229cd03025239fa225c44b113e0d82225c35906ca0d9c689444980ba4834598437f9a52535c1a98d1a851f3444693425380ca0452118c8c302ae238a0a8c00b16410406038806f004902a6889906522a6387c37b9130801f040400785a7001e12240808b910aa2028c48280a903a20aac152819b0462517c1f3823d0486478c1d6846706fe13240a842318202003c051855103a2378c77340e3a3962fc406c400f82020b442ff800f04a604c4071819905fe030c172885b183a131c0fa8c73013e053c28180630f761ee4118845529f9038e1298131001e040416880e305be521417580d1230e0a3c9e484490e56112c2e3945f0d9609341558211039a027c1f985e50bb2121c83e901b03b638ba225c72b279203442258e5902561104806444982020b44071825305be0bac0079187290a04c42ff92c504761124a2f80fd01fe070c1f980d7167e4cf2224d3c901a2519c0bb844908963d8c0c7901088974f241478c0705ae124c31286fb0c7e05b44eb89cb0a22176421d85fa88934f240688fdf051e301c0b689b913ae1444485428f932a289451a8bef1452158c35f86fc84f3114c114d2d7295d038e0808253001e0b442ff80e30c360a3c2a387670eca08a413c41518bca110433581511462175c85d437f81e20fcc0a2422987ce2ed40cd822906fd0f9e04f8bd286ff066c171845508ae132451380bf028908a61718f4d03a2027c2648228851f003c071861b04f2003c071861b051e11043358a57217a03dc11f8eb6851f094c0718101001e083c09882d105c6474c2ff8bb50436185c0e0903513da09b4137804d24b23c14841905120fe2aa42108ab281c7040400786392992038c13cc287142205462f285d9088219ac85d40e384a604c4007810105a217fc10782e3176a474c0cd828f02a20dfc0ad890d0992038c283827886ff003c12982e3020204c4168820f23a60a3c0a885c10bfe2ed40cd854703a2027c264837f101e4c1c2ce437f8a061672114c20f047e040c071822904f10a3e2ff82d1176a066c171820f2992151c5a0845708aa0a3c0ad84c9028a02fc513823b0e9e09e2147c1d126de027c057814084a7003c08082d10bfe2414129819928aa0b745b2425384a62414080837f1276234c10287e284a714c40074229802a0f9a10dc9a1040a298a007c1010452094ca35828f033204c417f80c310b62a7c8df800f04350a3e471828f0452094c080946b11ea247410582d70bb23024493918b0f661bec058867d277e1faa147c10104a6066400780c10ada0b443f8814f039a46b4a3d80e084a708a42258449290a238c31581010ece1fdc14781050202521407a88f50bb2094c7414449889608a414284d7022e1122225c10104520b6c225862b2911112e24382d90896281c6028a02890f27444eb89c30bae10e4288868488970404114865f05a20b6c17580f5292a06f406882d90ce62a445598aa308f6175c9e7843917b22bdc1c085690df21bec37e8bf5155a18f432a86410b66121c30e854d0d5a064c097810b083e112c09e46ad9cda41f419a92b11ef219ee0c28fde8ce70b64546949510760af437c865901ea11ec09c949510761bf43698563040a2efa32fc8d3123a24ec2b189270792) (q (ReplayFast.packedGroup 6 0x1be4375919716ba259a389c5ed0d3f451c2c8907a8beb41f42c791488b5f14442eb916a87ef15f498a80d102de158c1fb44518bae1d32226c69318110fde288820520d50fd61be83c3807a03820b7c42307862c4498a857d01a22b2ca92816f0eb210bc1fa83f713561c841e5850f226d0fde2eb8b45236626c437c86eb232e46944a083f713110fd64e389c11352143c1fa9197234a25144c583f78146461c3b780e087eb175c1fb416f88460f0c5888acb16fe02c4a92931507ea05bc4d989c11352175c9ca84390a1e0fde37486ef230218fc5b985f5132216ec5a6416f8afa05bc4db8721272a0f241c08493277505be2be848f168a269c389852907920b14226816e87eb271c4d889d50bae1a7c4de43c387ee4c542118b7f01621cf41e183f50b5e158424989b711364d9a1fad31507e90f0e1fb80f707850fde98a85af13910f0e98a83c307eb16bc4e043c38ac21cf416284750eb210bc2118b7f0162549408593670b721ba437786f30d3a19543558643169e0fd41fb813908a2113c1e183c50e5e04bc0248b828e7b108c565931513aa16be2d78423159654940859315140e16bc2118af52a4916be2118acb09222dfc0589525262a26fc4e782c50ac21e2416b8993021e16bc59789b48b5f4c5456589cf16fe1d6422185af0e7a05ba3c4d31508462b2c4e789bf16fe02c48c587b30df226d43758759232e2c2c22189470a4a028c1d5837301c1108e98a898f0846267234fc5610d3e46ca211d3151622265c4cf857d01a21a144cd878908460b4c09e4b458afa158406891650f112c4624a85ce931f263c24a82e302824c544cf899b15eb042c505c5d7168a4b5c8d9498fa62a263c21d899f07ff0f6c1ff4a0797c2271a502c987001e20fa213c4910bae10e421346478bb20b5c2dc93d92376191c36c44238bae108a500d44702dd27f64fb8bf693f32f6c23085ce87e310e41f849f7895e50fa2b8d1f90ae122f65a588bd0a56248241ccb85123d1cee08688f6898704cc09884c316e2030459480b90072045456044c38c961494158829f107254540e78abb0986017c39d48398c96149414f89f711f627ac3258525186220e24fbc131105927ae31793568eaf02e426182b1053e192c29281cf0ead1cee4f5873a93e339ac0948cf093cf179468449df85924912488c5bb12211b7e16682b70f4e2bd404f86de92ab26840b68a1091cb44ec6d9838f21f1217e4aa896d0b1216448b047799ec2061c66546df85364fe235cc0a30a920eaa353c35d162114862ff82cf176a0b8c24a81310906130425c851b0a421784a7e945f08e21b7c1f2880f002a05ea239c2cf0c3216cc35c8a5114b2292452f847307021de43538b4e8d732b2c42f8929159611dc07b8937123e123c1c086b890bf2b2c49846af940e23943578a0b1596279a357c2c5140a239450389e72a4a042c2ee8be71401177650285d711ca30cc2ee89f7140e11fc50285d711ca549423e84390d621abc37586d90af216cc2fd851313e210fc4fc89fd07b2123c5e945dd91ca28142eb85dd23ae30ca2eeca0711ca54942ee810f16fe01743778b0b0a4a261442f45dd940e239424a85cf13e254940858a0513be17744fe8b5123ae1bec5b94c33940e281424a95250b9e042c4fe8b5113e1108e2b0832b086e0f2c2114c2f80ca015c1bc4be59f0a3b6c7c04ae395c6063c9194ae395c606345f24c2d86f6296c1bc4c2b9d0e3a8c1a48e9494c323fc47e83c9120d296e21f8e4c942b020c06a948e934b14942a1864b18191b7636e8a609213002c004878d01a51e2619583cb22111b765328909262a269436e842f142a290c24885d7279e1bec37e8a5323ae19043c44423891e189c37d86fd23ae19045d9842290474574930915e8dbb24245298a6110461b745324a1594a6299448484950b9e296c50a8a60985312dc08f81fa9047285452d46b58bba10cc41186b5278128562488a651212125498a89a505b215a413c8a1505c6050408585d726c6208a612c6010c06046a610c2991bb9307e11881fc936726cc98a8918873311f404a82f50a5e0e0437886f30d32190c1cc936502712b3603092fa9023120440848b7829e038236ec495099d1b261868bdb0c22102a34dc69b11be16e4473469b8b762b3203ac075116d112e22586c92185112e2d9869b0d9243121b0c4750db90a3e147844b183e0d841ae90ee983f0da4a744c1b92c6055c4f24c198ac22fb260bc4332452202260ad4010c151f663ec83e4982710cc4044c1182ae255a607c5630ad22a9a605c19703cd2d962b48b648d0b1a146054b239646188a56ac199059a2b5457a81cc973f2a7c3b1846302621d145cf4ad1a5f60dd2063c13105c2066416491d5056e029404e8215018e2b440124c0d83320b8425684b7042f066417084ad238205cc10b84c5039d302e4d1856113353026142807c980f10041d64bf980ae04525f7c15710312f4e1c0863c979b0a6ca844bbf840205b47ab49e381ea278a5dec1871eb504f68ff916500c204f25d9c451077d15462a88ee6974b030c48b4b9788c62ec438f4b41817e4cf458bc05701bd1e163c28b1711a912fe2a484bf1682028c7d14b65841649ba3d6c5df0f5912162428bf8930b12144c241fd857a07f25adc2bd1815135e16184d696a3123c606480988ea20221ffc4911749) (ReplayFast.packedGroup 6 0x63c845404b867626cc170918724ba0a6c16582c904f605cc0f9804b0e6e2e9c48b875381be08c405a47378c5e120406f80dd006201e48df91bd0ae217341b9844a8097461c170925d053609ec0f982c9174e0b2c4d889b524ba0a6c16582c905c209ec0f9804b0c5e4c548c38ba70e6e20e459085110ea6175c862404ba30e0b8492e829b04f607cc16482cb009626c45d38c591369012e92e82cb059226c48c382e1053609ec0f98ba70afa012c4dad02d217e063c7c4404b81be461c5d380b5230e0b8413e8ba701be0bbc06e80310a8e26d48158df7242e0fb40259024936b06ac0c7894d01ea39f24d9c2e127610cee0f5833a936316642ac47e785c21f9a4d0c0271279252604a8890928f0e3c59345178a2e1d7c2bd47f58252048c7224709994e047465f463781ea1aba29cc539025642248598349212d14e629c8e971d5e0d2474445399cee0d4c73e4431886214e489d834521f114e61a7834921d510c688690df06b644721d7c8a51da50c662ae81051096229474040198c32477400c87f484370b644d041d193de16ec53c40f981ee27fa06cc54b0a71009e0d2800f0afa009c9e480d10435009e06c81a505ca030c1d78963033203e45088027149e464437c86eb272a291c0518b9b286d03e60d280d912c6297418082e503321dac28183af08fa003c2be86370262293c8de91bf23f230948ca89e501f203d452b8319148e14a43e790cb1d92024419a81d08633028c18c40d9834a030c1d78a9f004e293c2188a111292291c04780d9099110c63a683af834a003c532425faa322ad20d2c00f034a15f416f83af141226dc4c38aa50926158412f89d901862a7c5d385470e11097e103857d03b210c406880b1174e2fb20d2c57d034a03449e4825f001e18c4103907e834b069416f800f0afa025a0d2c9b50afa251c12f81a51362465c4d986e926e627724d9c52b0586465c37486f1230219a48c582931365252623e80950f9d097e16f800f0afa26ec1d78949136a2e7c3b18a9f12ae25dc4bf894d091a042c2b0929d04160b14376825f032a05ac3b549498afa003c16f89b71292025e0618097153d26ee007857d03b226d44db897f05b218c43ed9479129926de0078b5c936326c44bb49b58afa1814318948b0afa03449e489b512ee25242d886f90dd62c2c8a5858f20fd26d64d891970dd246042d89191132926ce1038b8a936326cc4d88a28936752cc54e49b1a32e1bcc321847d058a26c44e19187153e27ec013810f01ea260c09c8095150126c654e91970dd2460498b49ad820a0a2473e41d58c36171c0ea89ab93160a1a093cf0b19fa049c85249a98a3a0eb24d3c85b069e34ca42dc3550aca0d941a68d1e8acb0da41b3885a86ff249c469856512750d561bf94d706d60d54882499d823a3d1a4c9c785132632e40928d369327048c0968ee103223cea123c78501cf42dc0928f12808301040738dd5048d264620793470f45115e22b8f92931f0a244c5c2cd17852626126820f050d22b64568cc890ff1014975475d8eba4282402d29917211f7620b84191e911b3643f88050d9a1f724b8c4032a0125a6288890692cf3cc479383451e3925060ba83cd120d247e84690a9071e363a48dca5b0d8523b6476891a844308843574245850e091248cd0af1b260e3c8484915950e177c51148b1941e01e2456c12b025a324464e8185191d1f3e29487cf2729228e026837a91370f2c1e6891890ff201443f835d068a347a43fcd1306a243622b5c3f3263d0a5e158829688b311642b5487188b24c92417c391071a3662323c43b0c8d04f648f8a8f14922a44a9282df1596042c54a82c517ce2a2c22a931516222a0c09e80d1137629ac2b4832b0a2644623f0c00f156d128624a84a088ab22b4417845511622b2c43f445590fe115435785bb0e2e192621c88ba88ab1154451882f115a549408591870876191c4384455a30e21c438b88ad105e0b5c128847f058a11f4a928b7f00ba305457b81190b660394076840f087e48ba120c62d0fb502062418970804f009c2be8081153e0904409929517e60202120ca9f01860b7c00780978c620fa43f082f0810315f400786310afa03445548914804f003c39e857d0c6e009c55480d1149e0f2c8a540278afa003c31b873d03b20b940618967237a46fc120819903ea2b4c94d8455004e15f431b8a65113645142948a46804f069439e8389014654743e489411c4e447c6da8d41009e02040138649012d115694d873d08aa547444d905e88ab1f2422a42418482259c0078a650afa46f48e380c30c6e2a7c2a389630a563b2407a89e492cf1cf4396929b0afa003c31b940f224e293c1958a5c848315f41208aa9281e251e172800f075d0906007857d04821e6616f83af8c621a4a120c2410afa0344007821a848315f40078637075e030c54f824101be01e497280310f31251683c94bf20e119269a8864892831634892858d06ae351a22accf720a20d5c83843af85ca019c09883af033246545ce43af953e1d8ca8b846108aa15f48de800f0c6e1cf48e38bf300ae01e401b8031075e226c4b4421b8c6e086c83f489b87960f3454047b387960f34522473d87ee1cf23c4c4a52506127a39ec73d135a1e244b38b9f147d1e260078a7914ea2a34536474d9546465a39ec00f14f215f451f8a6d0b62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba407d88b523821fac8de91bf09fe130c131cc25065d08c68c382dd273a0bc414e871f03ed088e025826f012e461c16e88850c5e05840af4209a30e025c92d86af05ba377c93993150096175447388b501f7465c37491812366237204bc1fd230e238c0fe80fb012e461c15f82090b4e08c2104c1fd123a025ca298097057e07f402585d50dd21bbc8c08675124e16ec07a8493164507f607d804b05ba0c5ca4081f3953e4aac3b541a5929a0bd44fa40fb81f616b404b40fb812e003c02591870c6207f403e8271153d025e007804b01f609dc04b40fb81f60a7400782dd0ed624f207dc00f00960b741758271012f2a7c49e404b81f6003c04b804b156e069449e404b81f6012c0078097062e24f207dc1f301f60b749399315230e239c49f80f5110a18bc0b088c7094a2b640be89390bae2d6c7298933080a10fc7cb8bbb02ea0d147d241f3a62a0b7493980fb230e07cc0b0893911ce231c2eb8157040e3df20f9c04b262a0b7493980fb03e614442be918705920664104879311ce248449c80f5057a11ec21c85d715ee17ec14886db17f619644998139087e024420842099306028c00689c483e70b7493980fb0a224c548c3817511ce03d403680fb262a0b7493989390bae34fc75f822325c903ee8c380fb262a07cc104822301ba037c30680310c5e01e421f84a4841307cc07d847f05ba49cc025857d0446037406f803100f2173c21f844708be118c23285a527d207c42aa41f3a30e0b7493993150182098c0f9831d0afa125c8df91bd0b9a082447085150a2210e4556420988fa0b1407a85bb239a4e8c37982090c8609fc09c927f01223aa4401858f1d890c7613181f3230e03ec060931505ba183444289eb0c5e058424384a5067a10fc03c84bc84c7461c98a831d04c6183635789370bef16ec324426381f611fc8c3804b063a125c98a8263093e118c25282e9017a130c23e82c505ba49cc2fb89f9088e03848ea8101117a085430682b70dd207a48c0827f0a2a039407a88bf0ac23b0a2fbc175087a1e7a131c47d058a10bc21f81750a26098c42f896d095b41a42c0906a84c7098c3574497858a461c23e85250c1a1ba48c09315092e14543574497858a11f4292860d0de6190c377863f230e03ec98a80f50b7604e40488497095a05d4217942c8a2b238428a88dc89d31abc0ab88c4895b11fc11184571162038224bc43f094a18bc2e7846108be11fc16e927301c2487c50789c50ab1111e21f84a505d2173c232846308be27e423f9187088e0df406f8de3007a020c5ca80ac888f283c06a81f1088e02b2111c0c1162e088a18ec62f0b41098e2dd8b2d0c15085e241800e812f0c7410b939d0096025c18b918704c50c760258097062e461c0cc8263892e4694471421780960ba430984c301f6025c18b918705c212b410b826d04c607dc15b8599096e000c0338787062613a210bc04b05d2184c26182e1095a02f40608097062e11f41629187042e0c742ce8525092e183218ec04b01f6025c30984c3018202f41748217062e461c17081f30b3212dc13f8161042a2dc418e84e9892e17dc274421785c2085c4d281f30f6a09fa309c04b012e0b843b182230ea6184ca444753a30e012c04b83170ea5125e162847d0de6190c24b86ef0cea238c46181371221125e24b81388ec70c5c8c3826d0fd61d4e5d38752862f030c18b8b8d122e2ec204bc60505c2025c8c385ad03f91c7e8de816302bd07f647181fd127516b6302949283fb494c46140fb8c0a461c082855d01f607f49f9871f0b5a27fa38fd1870c0a4fcc2ae810501ee3b4a18bc2e101864cf4136876a83fb03ec8c386050aba041498a81fd062e16b607a8ed2862f18142ae8ed301ee237a0fed315230e181434d40fb809603ec8c3860527e615e4377863f05d2157408282e103fa0c5c4c18ba5026608542d682b711c6066460f892e862f0c5c09982b10986122c4d98b32862f012c30280fb0c62461c082855d27e61d8c2d682e905c20c5c0cc88a713660adc388c215029d16b65b6849781ea238a245c13509862d8218bd187009603ec0b086050c6215749f985790dde18fc17481fd05c2122c38f85ad056e1f140fb82150b320c5c5b8448ba30e012c07d81610ec618142ae93f30af21bbc31f81fd05c20aac0cf81a116c207a413f8497091603b408087108ec70ba409880c30ec606f43098b96888f067c38f41fd820a111c53885fd1d6a144c35040fb8c5e4c548c386050aba04143ba86af0b7624c40fe80fb1cde063c3974775a62a461c302855d020a25ec8c386050aba04144d886ef0c7e237c34d80f524a61dd45b68b6b118204943a28e409363469446f497b8b721cbc07b8ea90b2239ba0b0c161252200d407047e5867a01e2309c56d0c25088e0259187044603043f3404b8096497414e82ff059601f43f2897b127a18bc49f497b8fca26c4025925d053a0bfc03e8ddf12f618bc2dd91a50dde19d435988c492f7012c92e829d05fe26c415c8ddf230e08c62dd91a50dde19d41188225052251e449a47e59362012c92e829d05fe0b2c6ef897b0fca22fe92988be8fcb15843f2497b92f615844638207205d25ee4bd89b7840e2da24d8d18700fa26c431786af0096497414e82ff1bbe22d446e82070ac247424d8c04b24ba0a7417f918711c5012e025807c8e6f) (ReplayFast.packedGroup 6 0x2e7213bcbe9148d097e1618962846730444ee41b3836608cc007887c84ab124c44c408d811a0ada119ca65036708bc119862b146e24f445781b304be28220d9ca3705ae176455284930c461bec33e86550df2199c55a810d08724be4a468af724120a541468189030a062c3ea812f0366261a119c233127a28dc5448a0905be522c457898709f62a9414e88cb173a2762119c2cb001e13ec416422f88aa08bc51a823304161f8407a93a28467298c3578455001e1e6449d422f845e298c16d83e8845f298c14086af08aa012c3f089d70b76300455941ed85c62ed40a0810f0fd106862dc84330c89008e0d08075088601d401181050342038498a804b177605d40f681a101c2008c03c804b05ba508c14e8a1883db00dc1428538834301d416e927309d2008c0b1862f01c24c54025807101ba122c0b08285020a2dc4175829b0342115c08b80f083430414142855d0932126c08b80f108ce068434d8276834315640f686e708d5008e070816300ea13a431782dd24e64c5402582c70046126424d848b022e068422180dd017a10bc2ac931502020844957838703da24c449b83ff11ed07b62f2885f0bea174c2ea82af012a11c448a88ed01d203dc71a41a181ba030405e842f0ab24c5437381ed237e46e40d080710f4e0abc11785d5082108be4be895907fe26020d0d1bd228606840ba89310a261cbc49f41a1963a226c0ba4023858e51540b182dd24e613a4317855901c201d498a804b01ba122c22b80bd0182008c0808071042208bc23181a0845f084422b8559093e116c0d0c7a703d207b40d0811701e208ec119822f0f2108ce2f285f50baa1f4c09288bd0e6a105c79441a186de045c108855901e208ec2f2823310be17d44b6879f0ba617540d08096846704f425a822f926210d449b41a18362049477f4023a5b601e497291db006e17945dd802282c7377c0cc84e90c5e0b74939804b0b2e0a140b18a6f0c062c543c3416385ba012c0cc84e90c5e165c6ef807524e60a14639878d14de040c5b880a30daa4d2ca1d8edf15822d0a03ac04b05ba01d40cc8ddf02c60d0c033828518e61e345b8886c82c701d46ef819905920b749399315009605d423f843f0b9e115c2318465056e058c20682330ea1058e18983150d7608bc20740ff861a204203ad31500ea10fc0ba8075087e095496684e90c5e0b740b1829d05d601d421f82550932012c98a819f05660ac407f80dd16c200c49a181f9237a06842f282f88343490c1ce40ff83da07a42f281a105564c54285835516e20a142e180ff02350d5608b85e5276a101417cc60d0861095603a843f00964c5408b81630556037c0708bbb0d9a101401e93b516e101d60b1819f262a01d4070835506fa0c5418680ac80eb115c23f804b262a13a416e8163053a0bac0cf81a10c5e49cc5078117050a0be46ea8b71004a04045b0879500b21ff42aa81750bca144c3c883a91fee447488b8f2704aa01d21d4c34d16390d565dd8175065f0d5442d8565134e34720b1c32f05ba4c54025811702c637541f741638752122c274862f00960b742cb84091656058a204c04b262a045c1d482dd24e613a431785e5065e102407080dd017a22ac5b88101006e008e0ba84310baa1b942ac80230b5a144c44d811d10723ae2204c04b262a045c1d482dd065e541ca1b88ab01aa2dc4578803d087e111a1d4c04b09d21794197862f05ba49cc98a84090b86045c6ea83a9014214d45b8942301bd0ea64c1847f01c2508c2de898507524ca44fb85c488130cbc274862f05ba49cc204898313da508c2de8535130a2f7c994440980964c5408b832f05ba0fbe9da829b14310cbe23f84e90c5e0b749399315009603cc2e6808f081200cca11802501fa03a430989f717be190c205843f23fa05d424b83ef065d190e4fb92771869184e16e9423006627e403c44098812037c21f82dd080a22ac98a84468c1b175c39a45f5800e13be2fa85830b024172204c5cd01be0304070853501d203f416e847f09d218bc939804b27aa118c27782e9081249ec5ef840a881317942048a328b9b0b742e6860d0182508c06b460d8b9a0b7402580dd01c222ac2f2803316e201e407e843f050a0dd4204c409089517562eb877c865f0cbc47b45cd85ba012c01c9507015a02f4a1b45bd806e272a2d6c96706b60d3c78c4515821a23ba274c2dd0096113224bc5e502ea10c42ec88d6888f1b340ba4411917a001a1f7c5e5065e23bc47983cb07dd0cbe1059519274624e218ece410246328a118c123193d088e082810725ed03ee259952c812f19447ba404b85ba025c111925b1bbe08c407d9273262a012c8c38161062e09dc2dd893e862f1afc956427789d23e2a132c5bb0b7a2ac2111c09701f6012c2ea82230b76099404b8231262a461c30642658c5e129421786448447025c11882dd24e64c54111893e846303ec04b82dd24e64c5402591870afa08c4132826f24c2167c0b088c7183224aa132c09704620b7493993151bbe26dc463423181f616ec2be809705ba49cc025918704ee09bc930859f04ca1afc4fb823084cb15f413242bf83ea2ffc0fc427785ba025c175829d1bbe15f4939804b24c207dc0b98265a55a17843d2823190be25b4104d06d0b0a41ea07dd187012e4c5410482dd24e6239c02585d504ca09bc11186af0462)) (q (ReplayFast.packedGroup 6 0x85c93581271212049c00784d70f86085c93593d705a20384579855b00822dc40688246824f003c26b821724d64f5c1688de30a8e03840518af3029a29840934547813e151a26bc4d701c1151e90181508a73006c29d44d7842e135c5c882d10fde027c27d800f03fe037c22b89910a722dc43f880fd050514e606f84d705a213ec5c8809f042e003c22b89910ab618740e4926b001e4f5c068899289f7085c168861d0a4a192c30c8b91001e126407080990fde0fe429d44d7842e0b4426b840327861fbc07044d7842e0b4407080a30fde171c14484a1801e18b4252428f851e0df40ba40218302008224bcefb1e5e162479f43cd879a05d21bdc49706f6409a24bc5910b0e42aa146c28d1cf1120e28890c688c712f448689e8889f0e448f3443d9a5a04a4753443193e210ac2c08ceb02523992215ccf3025239b2214ce7906b639d2208c13d0d5e18dc23d82bd0272196c3558bab14bd0fa61f0841286f71614817432f801e031a195c2170906031a17fc4df244d07d697a92ef03e90a4e195817480030f3c4a886a30002250a12bc25713b10a3673b8dc307da39f213bce810252341a12fc62f09d107f697d80c283e74bec2ce41118c0a06ca084c2cf0c520422036c06d02e9030e1bd832f02e901fe98a8027045e030c54f807f171a07f408881f317e611045fe88130ede2d840d0872d0ade392c0b2866b0f2107ce06180df262a009c03f81fd0366030c117940b171a0b948c2845f153e2cfc5fe876f16c247ac186842f07d21ffa088d31500fe07f417282eb053a0a3203fc0c3153e0444409807e82234c54013822f02221f5400780c305ca4614246891703e6055436e8a4712c60bd426b86e9032a0a4c8c086e305fd07ce98a8027045e030c48b81110faa07cc00786dd14ba291c4b18411262a003c36e8027045e030c48b8a4702221f544b1852f04be11f413b80f3188a04e2208c24b0b66134409588ba822307cc54f931501861044088810f0a8e279407a8b33174e306c7244411a62a19c44f2407f80fe037a0f9c28701862a7c98a8027045e0b9448b826d05121dac3ea8bb080ff2a7c02b9315004e08bc0078079068618d45ba834100fe1324143940b28c501fe54f80c305ca076403f8bfd033e07d40f9826d2162434c70690a309f21dda1bcc91f1b0e0e346c4435586f21b340ba43038856113c21441d1887a05d60e8817510e50c06a5a8b7282eb05d40e88a3d06060c0451f9315132e04340b687ac860705d40e88a3f092a4c5420882e3037a46140a091cf251e28f405d810b021e1e740e88a430e662f84a3c86f9147627843758b0b0a4a0f9c4c2895b17a228e20e8c303110e003c53c8a75167a0d540e888ba86ab0c0c53a85d7088a2cf48c383010bca0b5c08687ad20ce062457b430382ea5494565810b06aa1cf498a83030c5e118c53d89af17c2175c21393cf14e6177437d867d05fa10c2181c175092a128c18184a48863461c180435582ea2b2c445952502161c5c218848b08aa175c1aa86d9230246cc441448b858e0b7c24a940516fe549431789eb0fb64c021aac7170bae0d52231c7170e7a29da223c5490b4510c621388528823290439e887288172ddc41243ff87fe30aa07cc0f501f10ffe1ff8e99068a3a2a1ffc34f07fd10262d68f311e360d2479243ff86b63a121d4cdcd1e123c3c37b8f0a8603283450e830114422b2c0ba430182ea28741d4862f0602285c16f8b6329161a4c23f8953271a1a8426843a990ca287c39e8174860305d44328a1d07ee0bec50f42cb8b22459a161c87d004e24120d0d2f504da05ac08582c305960dec18081a105960dec161826d00c60ea4098873d094a49ac22d83ff16fe0b7c1748119041a463ca4f43ff892a15f43c443a985960dec161817483430b2c1bd82c304da05ac0858a1b03420c0653a87ad143906861368117092a129426782cb06f60b0c13681170602128431781a0860309b414341a194ee29cc0d08a7a859709b403193b92682259408b9471286a1dbc36b8301262a0dd4013800f045e167444f875e858709b41a1876f065d0a46039807b00b60dd212bc5bb234a1bbc31f83f113a1095610782db0e9d089649385b111a5078607080df01322c320abc5d905ae082c8c0867903c219fc310825711a606549be40c7905a21f416f80c702ae46c441f415787fe217415e825508fa47342dd86ef0cea055c112829128f21c5a12ac0c7075222bc1659416818f0ffc42e83a905be2d9c457847d239a16ec37486ef230219d4359883f0592522412a82c3267221344378199114e16ac4ef81c90006031a1ffd18708220b1c92e83a90afa06cc12a886f26721be437586fb0c7e19f416b841108160b1c20483ff0e2d10265858525058a11f430585b326ce228420582df0262000c0a98409033e20fc5bc82f51122521ca2d4411909a0b0c37d867d22fe0a04437816d25f21c5a205d17f04aa03cc1d4857d050208ec11f886f108206cc16b862308fa0b149c386f9114219643758139161602442928719107e25240d881af0c4a221c03d8b5e8813198c115945487ff1d245f5933e87df0b1c2ed43e98b6619121d4c22f062a22648d986fb0c7e1c5c1aac43927810c562eb871685f30b5c60242c38b622262157c9fb02ae25da132c2650d5d0a6e23e87ce852b15b436f428d85ba) (ReplayFast.packedGroup 6 0x24ba15dc92f0576173631789008577240449784e9119e065c252842f11be0aec2e6893316ce248c16d892d0ad21bb447845cd8b762fd449645c9885217ea2e3c3cb05260a3488245bd801e26840d945ad982e4da2026c04d17e20d522d5c28d08a916a61a7834921d1144e8248ff703023e7a287c7550e3510de3c88b1d06ca0d641ebcff1207606047ca43d1944e3b021a1c34307a10f561a183d6879f0d0c1ea430986860c22199c34306650cc61a1833086c70d0c1e7417586c605d21afc35f02e90f2e1e58174878f0f1c0ba435d86ba05d21adc35b02e90d9e1b38174886710dc0ba435786ae05d21a9c35302e90d461a88174869f0d3c0ba434d869a05d21a5c34b02e90d261a48174868f0d1c0ba4345868a05d21b5c36b02e90da61b4817486cb0d940ba44298a2605d2206c2d90a1d0dee214840c82d310cc0b4423d86f608f22a3c547297907d68fd81f480030d3c0004097a5be025a12ac28104a90ace3fa8708852f0acc14b45218a420cba2cbc35b128d00a601486a68847108c0134587898217222c0d28f001d13ce19584f28adf4eac00745658dba2202084c109065d0fde1fb802681030204197416f82de009a2a8cbc1001d1536584800e8a770caca7e453980961bfa287c48f17b113ee612873e89cb4b3414744cd887e115c8f544ad87fe51da1acc35902e912ae0a884d7020511ce813902d0b1640aa088c6390c6a15f40884157858a11f447a88e3239a055c37444638c9a106420b8f0288531f7479d842122a9104677b864d0836413a206cf272222106c88e43fd968e11c20b4c169101216e423a828b0d564e82168c8bd1071085e2ce81ef88aa07b642f896d095a25b42c2858b20e5075602b87e48243454c79d91111c3a2c948aa40d780ae4ee49108114817b0344342867322b501063b983870116035a008c041017a06642ff82d1002212ac292864b001e07bc9eb81d4817b003c9eb80d1008200440f78121017a10fc0ba87b30a1e0ff205ec00f27ae034402081ef0242085c93580bc8393053c1f980dc8083003c008862d048e49cc30d81c88023004400782d100822b2c31681ff17aa091c93984a505e6117c15182a505b6110c0e6811700de053c56f80f0808307bc008800f27ae085c16885ff03da49ac24f8465008206645c08a61214a49e409293191e150106020800f03da085c93581ef02424f5c05eca610f0a416410288c88083003c9eb801103de46f458d82d103da085c9358041017a519c5688078817b003c10b926b01790106019804083db07bc090800f00224f5c16885ff03d90ffe006801500f10ff63429136851b143c0ba41ed888601c4037856d03aa03441468969092a07b41bd428d81a20a3424a823d03db0a240f68286851b03445308785226d08f686090a70b1240aa0eac07f03322e04530812792d2429a090c1ef047a10bc09085b303aa003c9eb8217024e241c316824724e611cc0e4c2db0509049e007807f1596297c5fa89a28243003c10b812724d607fc0904127842e0b4430e85250c9618640ea81ef0022003c24c81270066040ca7d8538824f003c16882170c3212640ea801103de18742a68b1b03fe4f5c2ff81c9068601c41b884fb07fa0a3414381ed024d0a361468e7d1cf239d406a89471a990ff627d8411051226b473c89471ce9072600782d1042e075400881ef0c3a153458d81ff27ae05d41fe81c90ece00d4a65938e87fb18dc1448429135909260a784cc83ab07bc0ea423d801e4f5c10b926b094a18b448341ef8022003c5c388050aa10756007801127ae085c16885ff047a18b41ff861d0a9a092421f849902ea4b341fe840d248607bc007843f042e0b4430e862d002207243b3803503a907260e489ab0495103614b8b1908250ff600784990a4a192c2ff83fd020e14ec3b9840981160372124c217001e4f5c11e862d04910ffe00782170b8e18dc1218249a4d6241a121c43f2532101c0ba92cd07fd08f6007801127ae085c1688619094a186c94c8407087e05d496681ef8c6e0ffa093c00f02434f5c48340bd801e4f5c10b84a508ae18b42068901087603dc4b48eae815314448a94041813e01c401a8037067a07340ba92cd0a8e06641ff840901a204843c280a880230044020828e8023004406f40198a120d52008cb3b0022049c06080bd001e058c03f80250fe2006414181170bcd006609380c1017a00943f88011001e0b440b1807f0f5e045c1438245047a0922008c01909ca049c060856d017a066403f80410aa2003c10b82d10bfe041448487af004a0044a7d8471070e14643d18243039d00662728127018215b400782d10332085c24c861901c2027c0a780190fda07bc231401985a20a8c108801889cb049c0078041087e2eec1aa41278082003c093843f102e0d52093c12701320382093c12701a6018427244fb81ee2962272c04106a9135e00d801501a5049e0208551001e085c16885ff02622b2c24a80bb017e0384251814f013e1e7409384d7054604ec272861d039214ec074824d0506179a272c21705a217fc30881cf09ca090c23885a901d2174411ec23d0bcd090e233838701e2090c6f344d78262003c3f680eb0eb5049e1528b392341010602084fb0806049a020c4d7048e010406f4247801e18b403e40418082049e070821705a2028c3f74041801e))) (q (q (ReplayFast.packedGroup 6 0x207416d82d9043e221415e41b7818e18bc17c81b70a5e0adc15e41b7818e18bc3ed881d0b760b6c1628885057a102c5f781b7171206ea059c2f901260b1447586e92302209c063952502161c5c5b98869230e109c42b4093858a23ac37886d30d321ba434e91810a5211ec1c083c90ac2124c14d91b30ace16c444983950d02164c1df80930692107402780b325aa0cca17cc8250e2e0be442a80c710ea54940858acb084e225217cc875018e461c43382c71596225423e82c516fe549402e810b0c8e223c38b847f182a04642d983e101fa5344207891b08250bde3de9524857b1c5c17b8455106e0af4419918705f220d217bc0c7106e0af4419848b10310af606382bd10862b2c40c42bd8c92031c2d985bb03fe210a10dc0c7106e461c3e8840b2a4a2b2c085842704350ade29c84da8437225404a884284172654105898c83cb24740078a24834b270c03f8926829716c437e866d0ad207944b7413980fe1caa07cc8f5124e4cec2ec80f58df618fc299400f818e01fc07a821b001e18d4013822f14ba003c3998a650df21bac5ee40f580fe003c8c38257037a0b8c128813101f203d423e82c5034a0b2409c89f50f1e280c4fd8c010702124416c85bd0b6e16d457b86f90e021434375863d16160f7429285270f0e0bdc0a58683032a0adc38881d2827346d42de40f5801e2ad45528a09152652542de856908720af407a847b07021be437d86fd0c7a196432a86410272024406e80e1016201ac1e2841f025d03e60078027045e461c03f8257037a03e42d38917016202ec32f83f30912132410a8461276a03cc37a80e1012218140078ab5140a2a942eb82011815181623e868f0c0a195a37ad2e501aa487a32fc00d0a6a197c080831b00661ea2302d1810b79069623e85bd0df21bac0d245bd85b252542d886230bae2a720d2d1cd034903e607c822f004e031a07cc5bd0dea181407c45bd8dea461c16285bc8deb031c2a6807f155e276416c84770e32461c55a86f514111c662a68a648e0f18a4383470985c606f448b875b0176043c080865e8e0f15142d140f9a7e6110433580f88dff2b349ee92ee8de7037c60186b288c70384601828e87fb16e40f0408d811a0ff2208c46308211bb65ab830502ed114e2298d030ab6048c78846e799f204a473a46e599ce04a472f46e3847612b236fd0f3155644d236dc59d03da08ba36bc6d70db6445c1a291348db70d6c1a491068daf43cc86d834f21cd1b560d8895c8b072dfc0a187a30c6510f6655811d192510c621e858308611b361eb83450a251aee06a8e0a8d67168456683548d57262414446a7a2020e4487646a1993a0d3c64b46958d421a541ae835b1a011a868438cfd02ea429a34accf906d2422a33fc1231e8919e6186843f264d09ee90c92f504f50a9e15391308ce3158450046659dc632d40c18eec8cb744d41ae8d388ca30d6c0ba8d2a8c87348c0ba90de8c7304f4553852f12f1023604684708c63278c08288151d0109e6509868514b209e452f444f97fa204c0564379923e113c1bc45ad94fe29f42d68a848c57352409181291e9e3b34a33920a8c43039406b4231846204a408e8cb6846308c471e461d878e23fa21bc28f25b610da2e4c12b023a3c322deca5d03ba295a181c29308660c0a299c1d10b910b0e1c2876482af055c2de882c82af181447a857d0586055c31882c726ae14cc46940f98aba03e40828eb48c37112406f42cb8b1e0b2a30cc299259d184e1da83b71c11182e2c780288c0713d41da8589079d17ee2608fb9183917d61708199284517ce1668b99181914b629687b70836105c79245dd8bba17cc70c834d1c2917ce1b283531c21177670b8e13069e3872040cbc70101029e0cf8199014d095e12b898c89db0cfc66081a7025a3dca19fc1a71ee613b47b5833f1eea069c7b985f30be23dec9598f7c867f069c7b9833f1eea17cc7bd85f11efa3dac9098664867f0cfc0d3837489db04ac723433f834e3dcc19f8f6f069a05f219fc33f034e3dcc2828f750be23df20d3cf750a2217740be8f75034e375c1f685f51edd069e0d385fb1edd069e7ba85dd19aa0cb47b58c2709da3de466081a702fa01241da83cf86620f3c34a45fb8bba17d697a8cd48bbb3dd40d380b506e63db40be8abb1ac2176e2888596834f069c7ba8cc106d205f20d3cf7502fa0d6c1a78f6d1ede4a647c881a71ef517569208342879f1a941e741e380120c920efd2cd102e037a0eec0f70b59076e0f181dd03be076c77741dd9b9207746e741e39dd63c040f18dca88331c9420c9097084242ea20cc4190eb9174e10782cd2a2a06643c68fa305c200740e645d199923354096812515ce32a2148c291051d068e0d18fb9075917365bc92c30d8219da15dc0f718250786414817982f224c40f088df057623042e69253126517360bc8931057623044808551119e080c0688785125e18b483f42bb925e00440bc890102c6233c498820503c21a6c2ae851120d907860bc8931125e240415d89330aa218b446787db03c10aee48082bb118205e44988707119e012c478874d12450aee49782bb119e058c48042bb920205e4498918703c314cc4784179925e05e4460890102c618bc44288cf05b623c40b685d903c2179481041e197e207820bcc2bb0b9a240427487db119e05e447845cd8b9a) (ReplayFast.packedGroup 6 0x49ac0074441a51e003a21fc5cf001d10de33b800e883f1264007441d887e003a20bc47f001d104e314800e881b1254007440b8c5e003a1fec62d001d0f9e252800e87bb128c007437f893e003a1bbc49b001d0d76240800e865f15fc008864e8083146402042fd8a4a192c0af87d7006a4e94107801c85eb4bfc16acacd01bd0abe144823c853725141658b01227909e6007850309020fac4d4811a84b70ed427a833284b30a4c47f4257936a06847ee4233a0d608be2c2867a8453014c27e8148844b33840c08ccc8417003c23f880084073cac79b8f030dee37420f8c1f1040634bc1ad8d3e840705d41ae913a83e343e468b836921d5079e1a783571a5d074e1e18354837b003c0de8b1114be175c248807f13460b64528868503a6189c50986fb05c6475c3ad810b060502f62f280bc837b297c0078a5100fe1a140688a59134610d413c81bd05c61d6c8d1810f01760fcc0f3829323fe110c88941e794a2040407080a1081a04f20e9c5df021a2944342822906050736140884a8393003c2ad86208383399c73884171cc504e609c8716832f3c6c79283491e61055e02d92fa829714b42c884548273175c5d68f1481f30a6c17c40c786ee003a010c12d2a45003e010800f018e03e41979492801f052c0ab800f0272238a0abc02101f208bc007918702ad031e0cb80c70042012c00788c301f208bc007832f127a23d43a68926836704747524197832e003c4694197801e0cbc49e80f9045e065c101800f0a56465c37886d30a220dfc2ca41a58b0a41fa0cbc00f118505b6235947b19ad03e60b680f90afa06cc23e82c5001e23d448e85d9034a15e458585b307fa14940cb86f90cb218942f289350866003ca288117088a3d020cbc00f032d0696007816d034903e60b6800f01f206963749181032e23d207cc16d0afa06cc00782f501f2230a0cbd33b124d03e6063800f0afa05b40d991a511c6065c04c857907fa2c2c29283e70f0e069406f800f11ea176401080c7124e03e499d81010df604cc6ea867d03e2042c17e88d2834b031c048800f02da23d42ec857d036611f4010892726761be437d86590cfa1a3c08e82fd11a60b746398b70832f003c2be816d0366031c0108b0b0a4a0b2406e80e11f46074c02a8b5282db00848c3816d001e0cbc01080c7009624f409cc139234905b600788e282970cbc007893c827346dc112411197e22dd49a04021920a003e007940b022206940a58021018e01fc19782d504ad0446088810b267a02c40638021038205840078139034a05b40cb894d12ee2d944bf419784022efc0cb81e7055d0696063802103820584007807f0349052e063802103820584007807f02960696119899509da08044ab414b834a052a0e0c02107ba04420d2c16d0cfa1bec2de416d8042031c03f832f04ad052e010800f018e01fc12d825902da082a010c0c70222003c0a5940b0bca45fc09c82df026200843df823b004f070438e4021804e031c088800f029606941f3940b0bca2d040e48139081600843c840278296044406381a507ce2d040e4917f058e0b7c0988445088203f40138373080603843df94d0804f031c08881a5004e08bc5a0814b03e6003ca0585e522fe04e416f813106aa07343df80d508162c1405a41cd801e031c0888139004e070482e90411b06165c83741c1838204dc6b881891b65070675f81891cb906960d2814b0222031c00781391682070c070841f018e009c11781a50296070c07081c10816044416f86930b32003c09c8b41039201e42f2940b00421e441b8837303990086095866b01fa008472941cd86ea142c22085c3098906960a5811105be031c8bf82c7001e04e45a0813102a60734205809f013202dc3d3414b82220b7c06382c7001e04e4013822f168201fc098832f083a038406f87310176052c77287a70786028437f83548297031c20e80df0176104c007811102721ca439880e108160b1c16f8b41026206943d383c30142052c2f2940b000e1e2c1c68d16834b003c08882c7018e01fc16f8131004e08bc20e80e10bf6037c5eb84b90bc6147c20981390e52102c0d28b41281607cc3c58d49076a348a20ec41308160444063800f0272107406a80b50bca502c582441d818e0444209840b05be0b1c0078139168204c406e80bb083a02dc3d3841f878601c42228436816f157c05b8722834b031c0d2820112ed052e0a58a80883b031c013822f01ba01fc5eb851f0a3616720f2c38d072236720a5c0c700fe07940a589b88827031c088917f05be01fc0988153082603740708bd70962450a209c0c700fe1b047dd86da881713b408880c7001e04e42f2940b1fc606148374111801e0a1c0638027045e01fc4aa8111179204447f743c3806e0f0a1eec00f05be0a148d843c5821a23e40b488f0877f10e438b412d825a2bba1cac4a726221faa199c5d50661022e04580830ced0ade26f8b1a81eb03d4311429b879a115210fc36b06ca33aa0ddccef20aa0d9c83041b7857a081c22a4095812a02cc22a80c70c5e0be418a85e5036e207c38280ab158a36fa0dbc7170922179418a80c70c5e132c08682bd1eaa1c1408b4095816611540db80c70166115431782f90e0a0bdc15e80ab012a203438b41b7818e18bc3ed82f9103a469437786f10cea19a40dd81b7103506ee063862f0fb6)) (q (ReplayFast.packedGroup 6 0x1014870835b223d0d1e13882930bae077c8958f2d2596428a12cc25912050756274844903aa037a138c40d07ce0f7420b8442825f29a46a24077801a2e8a004c0670a4a0d1c1bb841f00ee04bc004929f0b520cbc32586cf04e20d5215cc47101da06e2004c12f00ee0d1c00483fd0ab2193c16486cf057248741aa85fb09be0e8c4a742b980ee04bc00483fd0c9e1b3c2ac86070572058c01a951f0e0a1b3458e42b9825e0ec403b4009825e01dc15c800907630cbc36781d280130ae403b8009235245941aa4009857204bc03b8347083e0ddc03380090d2a019c1a38377083e2b5c00594d507f219aa004cad7001a20841d883c1001200342fd83550d9e41dc2bf820d05c6071a1e0c04529aa137c20183f908e2204c28c898f0aad0ec61d180ab03860d5483b8baf05110ae60188033025e01dc1a3806708860cf4409867b0a4a192c0198035083e0cbc03f928707d20fec0de82af041e262c5c787e2825f0ec4292864b0826102c03b8347083e0ddc033840906aa16a42e3812f04e306e407683e908e106e606b83f317f104be221869900d61494325810b085e019c006833d102600c401a80d707d201fc10780b107f6092c3f1898b12ca09c415c86dd16161ba437786f10d3a1954334812f026e0f040dc89610bae009a1e0c99b133e26641c083c70526123c1e045c786aa1a64292864b00ce18d448183e908e203b406b80d507e600d42e34699a6322cfc019810e8c6b0d5402b85250c96042c033866f07d218d4238810f240d18d61aa80350c6919be36e842711b1043e171810f0cdd18d61aa80310b8f0a243828d8c8b530ec4204807b06a910261a384430a4a192c20f837700ce171c94f43b1a2ca01da151c5a905460d6c1a2911a854743741a790f6820f40e481d834f206d01de03b86b7020e07c60ef8354820f01dc0ef8067068e107c29281f10c96110c1bb840b08261adc03b83b101aa0154204807f028202ec1f482a305c6041c9da8025006a038c143846a8813035447e871108121a6408e8d511aa60d146a744098e12047420486351d4510261c784088e2301549724709832e0e3c78c834f1e391a666ab8d5b068a35621d8c5250c96019c06e813f01221dcc23883d911fa240c36e88ff08f20e041e3848f0761187630e88fc80ef07c435b8347083e102c410848102820b9434c807706a91c1e094811d19751ade0f8840b068e107c35b85fb29aa216430384031042179c94081408e0b1c041a7835b1f1e063c81b470182fa063c37a46db82fa0d5406e874b0db51bd68228349207116a689c85a9221519ee07c85ab29d50f7e886913b069243aa0f8c347083e0f7c0f8837700ce01ec33d46dbaa1e415233dc3550d6e535494f8ac10b8f0fe4005866a88133a2c1a78e8487bf0d1c1f485250c96107c0338b0f07bd0fa63b9840923890f7e0f883470c0e0d54197841f06ee0f7c2ac83fd0c2218548fc83e911fe241c2e3890287d312040a082a305c6179406a844307d20fcc01a87e3055e1aac09e85bf12310f7e00883df094618ca2a3c54704910f7e008863307be07c41a3841f06ee019c0b1860706aa110c33d80dd02a201e233dc5250c961dcc95f814e87bf07c41a3860706aa1494325832f083e0ddc0338013002a002402a8059238a15ac06e86c1088611c41ef9507163a19ec1ca91f90bc2093c21487210da744641a290f4849f1e14214916b223210847a341f1849e4ddc38b877b259a175c0f84699902e1202343c5850b2240fa341d03b0b1243d2272cf31023a3a8a1acc2650c6e3aa21a3c35909ca0d1a340c1df068d19f61fe82e9129e15621acc85906b2030a33dc94111f918d674a83491d0d181e1e1929e88eb175c190ccd50f162b9c668431f863e1db419084af166a030a219c4330526440a1a3c3470c690d663bd84e486a711d4303434d8b22163c8a84347868e0d941a94347868e0d341ac90d8868f43941a3910486a718d41a9835f21a919e61ea932128ad19de1e584548ceb0d7409a91aa8cdb0be422a83c910ed19ae8e284708cbf082482d4657963e497226ac4d508d51926324865722620d4c884465786ca0d3c8894649a2a644641a691368c8f00441679444849f0cbc12746358c6a438c86b834f21dd18d631a9103069244b231ac34506b64442045d4c515d9003e045800e85ef0bdc00745838b06003a317d1df001d18b633c800e8c531c2400746278e0e003a2e6c5cd001d18963ef800e899b1334007425f84be003a06bc0d7001d188e961800e8c432f2c00742438486003a0b1c163001d088e111800e8047008c007407580ea003a302cacb001d03fe07f800e8bf7246c007456b8ad6003a2f1d327001d116622c800e88af115c00745d990e2003a2eacb11001d173e3c4800e8483090400745bd8eb6003a2dbcc2d001d16d63ac800e8b4f2044007459597aa003a2c9c705001d0bee17d800e8acf2214007455f8e4e003a29fc715001d14e63ce800e8a6f4f54007449d893a003a299caeb001d14be3a8800e8a532b2400745278f06003a28dc53f001d143629b800e89eb1a1c00744db958e003a267c7f3001d131655f800e894b133c00744a3aa4a003a0ffc1ff001d127e939800e89372dfc007449991f6003a24ad3d7001d124e8d1800e89174a240074481a63e003a23fd25b001d050e0a1800e888b) (q (ReplayFast.packedGroup 6 0xe4436a44d99ae60d146ba437986f20d141ad9098886310844814379a1160d3c8424359998a060466c42cba0960d1481e416f888600ae20e802b02de0b2c24c828908e616342c790a68597157416583590b16163482d4359a0da163c89c42cb87ee1a6a0b7c02906e60dc420e816f0b46104c205855d05122054158d031211e42b4861909f0b2e1bdc35d8d9082df10740148271093209942ae837300de00ac0b78285034604f4082863706b20e3474741a380960b6c1ae83ab1dce188c8be8a330a6a133c0d1846f08da08545aa416fa11e42b4158838d1f1604f477381608053107408282cb02de00ac20e83790c6e136473280290861136631b818d09b21264008828902c2392226cc55d0bb609946f184d8886339846f18e69032213b21bcc2cb01be0384015843106f20a242f344318596038406f808300560fdc218858f09f2045c0258b308863037c0158431159a0cb41aa8de30e51114e0948ea2859705bc015841d0596114c303863519d5181e2c7860688a718dc229855d04ca328a31ac58d0b1e34a2303cc9319d633bc2c586368bcf163c37245db8c6e15741ac82650c163a3a27cc123025238d2229c49904e109de0948e6282df05bc13b80df0b461674205845289b304a47284453865a0a24a09437985120ce401c814d02463c2a19cc1291cf109de19c827685630e3433c4277883a041414480e10056107413b803d014233f464a86e7071a27ca13bc2890bce0a2407080df0106107402e80250562157440a82768563189c158416f883a04142d1840b05121b92015c2cb005605ba0f1cd4702523b22015c3790056078a1bcc16f0673102c2d1416f883a05bc2ae89e3102a3b12165c41d020905be24c802b051201a6070845301bd00ae1b883730056126400882891b8e42a484d908d205a42fc7c485910dee19e470380d506f100ae20e8373005605bc1b8855d0c0e01bc0388339226a445c710804f076e01a42be8643059501a689a806904ca0f3c2d184eb09f213f42058007201e0a2407d87a113690ce62ae8607067209942d1840b051218d485443398afa0ce414d416f86e210748349057209637ec1f6857d0c860a6a015c0d5005640f483490570bb635f2015c55d0ca2195489a90f30dbe36bc01584d906121a3435283d5040a05bc34d46558312195413281ed0b220cb480146558b3a168c196840b05123faa328d14120ea458c87e8db70c9316442cb46438672181c2ae83fd051242a448990bf0c6b426c37b8e068c0f450483a912122c61bdc714433986720ff400882891b8e26d219cc5b30b061a6a0f1c41d01c2037c0f1810513e2064c33f855b02523ae20f1c4990aba350c1328cf11a56164469c41b38366078c6908d2b069e34e20f1c1e306d20d4488b41e3a26a0d5c88341b38366194432d41b38366078c94d900f030e41a20f1cd39036706cc68a81e31a6a0d9469541e383c6100c19c8d42836706cc1b4836b225e0da40f1840322820ce69bb954c83c747fc19c84af03c506ce1b490e6825f08c43038e3d024a3ac420e81b31d720d6c1a78e8d025e3a6a303c607083a181c118811d03663d141ad834f1e3e04bc79446078256047479e41b383663cca097c05b006e04ba1efc06d07be00dc01a85fb0e023a8a2fdc5fb069e0d6c74245fb9d320d1474543df8d4232621a5c34b0bf60f7c1ad834f21bd17ee1a581d10bf644541a791328bf7079c1a585fb0c0e36e455c8fa5030a3fea303c1e70bf636e41a5834f02fa2ae40c290068bf70d2c20285fb03ce0474303834f26063caa303c037252a3cda2fdce9d069e3aaa2eeced1023a3d420f3c1e706950d26321834906ae345a0f3c1e71a460da4886434b83a2455488e85dd1a7e0d2c87c812302523d2443f8ebe8bdf107c0ea45dda23a44ec1a290f903a245542ee92f11d7d17762ee811d1e9117760e8915522760d1498190f888670d941b38d3e87f71bd482a434da23e0da4692431f83a21a041a6831f082e11141fd92cd0866096447f88fd078e440a219c681069a0c7c20b83e7088a0fec01b8323259a102c03a91bd0f0a19221a6c1d107f64b343408037069a411c888934303123fd21a6c3fb259a17bc06a85dd01461a041d183e70b6a09642058433225a41841a683b7125110ce1fd92cd069e414c897858d03123ffc3e480b5035625e421989808bdf0fec34080370ecd171e17082be8b630a2440782868aff0dec29685910821102620583e687c304cc1f0839c87f7077c06143c181da035a1d8c6dd0b7205e21a3c32f23f109c60de890682eb09c488f90e102ea3492138c27106920d5c68c42b1801a006c00880ac853f0a7c15885ef039e541a138cd41069643ea0eac3fb07620f9c20e83470782127c16d85e504e21cd40ea43fb87620f9c20e83470782127c16d85e503fe100c203827103be1cd408e8eab1d3a0d1474843c187ce1074138841707ba12341a383b109d224e449288d108fa0b642d886f90dd6473447087db0e6a03d21d8c34707ce13a420b83dd091a107413883b1119a0b642eb80f483ab0f9c20e8271068e07540ef8f2b07ce1074138834703aa3cdc1a783e7083a09c41a381d51e910ec61f3841d052609c41a381d503be443c1d88f2c868f0f041f3841d04e20d1c47f43c187ce10741388902868f0a4c1f381df068e443c1d8c11d1d3e) (ReplayFast.packedGroup 6 0xc7a182ca610a590bfe79b82ff197a0dcc79083050b2e3572182c2ff157632f217fc1931e050b2e091811d19490a8e65e81291c85096612c827f980610741d142598012096401e844304fe138c18782a30ab6037a151c11713160a7e05695072419096601e8131081a037c041805d0ab60fcc3d7825901da0e74056897126dd0a561aa82950262103407080df03a6020c02e855b07e61ebc12c80ed073a0c8c20e8326852b0d54070806704ff045c107833d083a0c9c05782590fee107c30d8983026603b41ce425985420962032c00901c2110c19e806504fe16da032c003022e083c19e806504a649fc00d827f015a00440df829504d25364a62834084ff028c0b24259895209320e3c40b0b461bcc070411380560cf40e3811284870a2412c80dd0486104c24a85a1065a1ab2121c2590486240c06e80e1051215f413f841d053e0c5c35f92ef0832042c337429f883a0384038843f08be082c48186210a5e4c641b78be5053e42cc0c79028853f240c092866e84ff157413f802b05fe0dc434d82b084ff157421c8815217109661218820849f15743184243881a110421f82218aba0a24318421b877638020f8c3b5077a380a0f3d2c5020903e666480f906d619920f2c36708660d9420d8cb483bf102c2d041db81c2037c601806103e506ce41388770c0a0252040c0810c5d025604a889c836306c441381b30c0a19b20d8c1b105f106ce17c81b108aa06cc33641cf97c22a620d9c0b3113906c61e48454835f2c4c675819120a906a639d8936800f079400341979e720d6c7a54175881a0c12087c2e3021e0502083c2df022d03e66598caf06be32d203bc0770e2d03d665c81291c7d032e08e8ca080ef045c5d6831510923d3a017d4570cc200ba02fc05f0195019e004844280671b843c080aa8013002407c882101f2065c033800900ee20c40ff840707fa00cc20e800900f6352c0ba8b93056501de03380f9032e002438b8491083a01ec21480f505ae207c083811d00ee101c69e8d010b760a0440e41078e2e124407a82d7103e109c8c3881c81f31074036800900ce107403d8107027e1074004807b01f104fe20684a30351041e206806700661074004807b020e050409f82e3102e17940f341a982820b8c14389e6820f10740838b9306a9041e8b2834881f334fc9748d0080ef1074004807b1939019e004831480671074004807b07f200cc20f806701f2102c03b831b0cea01b44108539050e0c544f34077883a01b401980f90816002456b80090066107c20e806700ee1074019800905f2101403d80f90b5206cc361840b080606a41c88107190e208440b8c8502861aaa0d4c009080a00cc20e807b01f216a40d986c308161c5c201817d19fa322414482870362262c10d410780120be4019841d00f616a40d98391069e322a03bc03d00ed03e620e8405001201ec08380f9035216ac69441a98b56114a083c107032f107403641078066107c2028009083a019c18d807b020e2b8464e8077026e322a083c41d085101de1fc841708e2117499a40338012107403d803325361f5a019c077069a00cc1a88d4080ef44f488783571a6100ce1a7834c802710341ee40098bde002420e8067006603740cb845d0146004c06e80df00620ffc06b856b035201e402c810700ee06bc1a580fb22860b2a0d4c0dd01be00c41ff80d70ad6075403a840b01a210a43c286d3226d065e01980dd01be00c420e8079001211bc3258525284a10a45614033801200cc099846f0c962ca42929425130a0174560403380121074033801303aa065c03a840b03b603843bf83c30066054499484a307ee090c40991870c6d065e0cb8009083a019c00981a903b603843bf8055078600cc08383df023a073c5338259022a3c9a0edc5ef01aa11741aa41cf837a081421141a9832e002420e85ef085e16040d480d500aa1dfc24292e50786149499485b30dba0b1430486ef0c7e10a42fe4107820e0fea0d4c41d00ce00242f780e108ba07c20cbc013083a019c00485ef001a0ffc3bf83e106a9004e20e81de801310740ef841d0012004c1aa83fb03524a540cb8429214e0474751877f01aa1b8c36d41a9806200cc01a817d031e53aa03bc07704b20624882407784b23fca004c41d03aa00241e1877f0d86019c20b85ef07f206a2009c41d03aa002403385ef082e01dc00983f90d860f0c0d4c32309620a7c3e38470802710740ef841d03aa06a4205807700121b5c1aa83ff01aa126c06b8013230e17941a585bf079a162c2c788ed1df9004e0d48077083a07542058355006201e400980ad059201641ff80d501ae126c03a8009093212b42fd811d06f20a1417381cf02ce49f407d81ed03b6093c4e941cf86aa02d40e782ab04fe0c5c36282a303da08820d4c41d035207c494a83ff0ad61872165c5db016907c620e81f0835f175c48141a980ee00c420e81df03a501de20e81d50012038406e877f00aa00d41e18077059606bc1a281df03510d16004849908160b441fb813d078e18e20d7c41d0012069c94b81af072206ac205813c85970f0c0ea800903be1b5a0d7cd6b06b635920d5c391035e25720d4c3c301c2075400480dd00aa01dc16581ab03520d120d5c2cb09b206ac1a2c95d078e257a083c107068a0d6c82445db831e1b3226ccd9b068a3682165c4d90596))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c0028f5905121cc4446830d061e005c1b685270b960c442008505066e009400d83e50742103412985b124a2534a012cf590e622234012809b07421034070882081370a1c07680e9090e1aaa022c04300ee05a400b8005065210dc1d5846108da0e142a484010a8a538c282809b01c23d641448287051e149441082e30b62132402282371eb20a24143800919aa2b9c0ca409b886e0dc42ec4017800a010c1c480a50afa005c1b78abb016a4bd402dcaf9008f19e41eb8185031e3f4a00bc09b014a016c00b800505960a240848047085e002438b815d857a028643c85650b72175c1b0409b814a010c04d828f061a076a04dc043014a016c00282cb050e0a24107800906da069c97a888d0142026c1ae80df05ea14e403092ef109e1acc069859d0f36107c1cf8b02814b016c00b800500860294165828725ea0c9c18d809b014214e44834155a5ea0c9a052c36f06e200c4148837106de0d742da83e70a6e176422b92f514662fdc3c889f712061b2404ec43502f1016e00b804300ee027402d836f06e24ffc250853713fa28ca04ec04300ee005c002804706da4bd47ac809d07fa0c6c19380df00c24bbc42789f70642068c2df409da5ea12f203bc1df081614043dc4047800a010c147830d0ca64bd445680af0ba100d610382bc802f028c00b805b27fd005e00b80a3000a010c1ae828f00124bd401a917d064e12540238501023615ec5d08b990ab9011e7ac80a3014a077c410855f050d00d60518549064d005e1e9800500860c3c97a888d061a005c0308337023600540ce8771006a1fac4ef80d0806b10340518820802f0e9405192fb042d001601a8b79008e06fc1d2804303ca005c6f1823515ba0c44187836d07a6001400180770306545c5784077813a028c5c885010a0a0cdc5ac859d0f4e122c2cf874705be01da023c03516f2010c1878155066e011a0aac35d023614f49fd4047806a010c0f2831106da0f4c002834125f62d642998b79002e2b746f1822b06220c34001839b0d961524023801b03360f9433a840d01c2033c2cf8820808f2e44012804705b6122a023c35d008e03b408b840d08e1011e22b80f0806b010c0f28047095e0cdc19a815d0a4a1b04325843708ce0e140aa828f006a01cc8a1810128f616d410880f10d96056e134811682ab12bc19b815d0d820cd428485050a020c74001815506520dc40ad93ed045a08d40d681ff03be510a0d6c43708c214a42928287064605a40848195885e038443c871710420af41ed848f05c605045da810b032a10943588667036a14c40d681dd0ac906d60da82c50ac90c8e07081b70e2e115428885d720dd056e3608437070a119c292864b1b820c8c144828702b61b2c134933100490c8e9e1859f0e2e115442485ae82bb0cd41d58623111200ec2f4838502ce0594012822b0f7e03c4083c269020e0a1a023c043063a0794001835d023613841d58a330c46011c237837f06e20d04977815d25ea0c8c38587eb17010c8e270832307550576021835d03ca0c7408d84e1075628cc1bf92ef06820dc40ae832381be53fa0aec4e107560c74051815d051203e42ba81ee863b0d741c1917d0d8210da10fc5d90b99079602181e506e24bd466b41e58bb24bd466b85cd00b60dbc2d394408307046c3b8816481f3102c2234043837603e47d9804300ce0a3a07cc04325364b349bb916500ce0c7c38b80f91992060c20d835f06d6345a021c0430377019c18f404387a64a6c1a284df0692010c0b28db90a7a0024282831d0376087c8b2871703ca0c8a1a4d29b07a633545738067043e01b46654345a40a085a193c31b08a90c8e80081871151087e0dd831d06ca064c45441bb843e06ea18eccdd043e418218dc72919aa2b9c2c8877885ff04cc05c85350ead069e5718761034e064c39142f786de4b9a165c2cb198613b40c98f8685970b2c680818f19cd0b2e0c6947c85471bfc061417b8d360fdc45240ab8d361c1c18e403d85960a8a00cc0ab015a13a401e801902f50bb60ea81c685a7080c7a4422385fe3d2210fc21f19da0da4829401586ba30941a0811b002a0e0c9e941a5a0be069483841af835e05f20c1ccc90cca106c69f901503063f120e8c2bd1b8e081c46d885710c214ac2888670839f073c2b08569139a2f844ed41cf839e281c4df41cf981e158c0e741b38a2a24920b4c1d102d2088c17d81b2844705a443b41d1904e05a60e8831b0446136c169892503c203dc0b4892a84470b4c18d81d10446292c54d8a7d09d226fc16c8a9717a225cca4581e0844703dc169831b04460b142dc81690b5a249452684d10b2625d2111c1d114a62a842eb943108b21c3c4958a2d0262103417b87db04463b52169c32b03a20f7424682ed085e0c8c5b381ff05a60b6c2d984510c1d0c8e2a688fe863707440ea42ed87ce07460e882ed0f9a102c525840b11fe103400484a485db102c52641d18826102c52940ff887203fc096c43b14aa128c49640ff877e105c22280ff024a3c2c0968a6100ea0344073815988721c82096c47f0872240a07fc1d107ce04b40ac853708c20bb41ae845f0d922f6c9f483bf243e2f6c186838901fe035436080b5024a3c2c77a8f070cf215f42c491c71e250bb629b840d0b92049471b8439120604148c385e51e2a3c3421c8734854b0a9417643178886) (ReplayFast.packedGroup 6 0x4007808f02020b840398373061e01bc17f830d00fe002c03b8503065a309405a818f00ae4c6413690b3025639f203bc79100bf027448140538002003c1b9807f0bd6002c08b8005120615fc483402f801e023c0808001061e0dcc03f800b00be045c170807300a605ac1f5826d04ae40ac017902680a70004007808f020201fc02f811705c201cc98c805306e6002c0028791120604ac0e040738006378c6398b7880bf014c007800106e601fc00580050822240a02bd43503d6085413e845703ce1eaa029c001061e003c03782ff011e040403f800b06ba13fc8dc811b23f20b8410a8383075a4abc55d80a30c322de4987902b136a0bbc017c58b120d003e0008037000a01ec3d880731bd60dcc18781f900ae12dc38b800f005e1042007c1f90e2e003c017c5c72371003e0a5837a8017000401b800505ba002c017807b0f6201cc6f58373061e003c3f5805702ca0afc05a818f06f61c5a017c00b05ba0004002835d00fe154403a804b04be058c5bc805306e60c3c03785d9002a045c2f283ad157602d40c7837b005e0dec096812080a700dc029400b800200dc005807504be017c029c32500a601e202fc0010016058c5bc825f009601d42a8807f05ba00141b9830f00de045c2f28411002a010c0f6802f825a50d43c84015a4ee15544fb8c6c80170b740008037000a01ec3d880731bd60dcc0078057057e104438b4001800a0d7400b8375001200bc000800f00162aec2618055002a0eac21b8769082a128c30294bb08b21d148c3924d13ee15c40db804502f6197a022c63704ca39ba005c001001e00bc0058045036d014e8de8b6e808b0b740cc84a70592508c9ff84c680170004005800f88161eea005c00105ba00bc00585a528e2126c5fc800f16de07e40fd84a7288210540228717289a532c0e88454808b0ff40ff80d9034a0a949008173008716fc0d48f02801f000416e849f000200bc00583952391002e16e83ab00624ffc0539422800300bc00b80050712002c1d5803115764ffc26287b103f230bc00093070fcd0006143800f2056408c8128df7204e11cc1db8000801f1c5c5d683a8801700bc00b800503b2002c021805f15760154007801528820b9456a846b050e0944029829d047207dc02285990f7501161c481b7067e0114a2b86890aee01dc0c28fe124c217b47f14077816e4122029c005002e0dd4005802f00be0154a20846b050e094458e8abb086e11b40078043002a2b5420a82ad001207641c486ab170213742e285cb0a3e13ac0848611036e01dc19f81a528ae1a2434685770d4a0d8c09c81850292014c82441399faa0ed47ef405f800a005c1ba800b008600bc004861900be0a1c170820f027201cc3f184dd0b96184417e4139802e002c02f828703f2010c61793071455017e00581f90c3200bc00b846b29b61b04a2085f5098e30bc2f282e50271010e144816c80170ab400b800506ea00bc004805927fe10dc230800b00be0a240bf8043053a07ec569825d0a82153c2a581b7114a40c2021c017005e01640bf828927fe10dc23684611042051402194bb25560cec35e417f85ca208202fc059082a510402f824b0e06137456982132999017e14382e104da0514410400b805e01649ff843708c21ec400584152882005c00283750012017c1968043032a0a1c0b9817e832b092c26e85cb0212025e11e845480870abc1218454805f005c002837500fe010c08b806f05fe023c080807100120e240ca82dd04be17940cd8285043a1ebc04b88890756188c0788abb08da08ec0f380b5005e07ac0f681a90b7e0b4a017cb1d008e00bc0228afb28ae1a343528343076e144c2c5904a812f001400b83750086066c142821d0bca058c12f855100fe045c0388389121e27dc9a091f9163a07e455d8097266e011c017822f1df9025e0d48097004a144401790491af60714837419b82c6097c2a8800928aa05bc35689f72681065603f8043022e0a1c2f286731e2a05565db8902823f3c3c78585911de9010e00b806f05fe023c080807f00e200141ba800905c2012c10a8043003a3b9c01591430ae6036e04d80a58dba05e40ee890281370b1436e40438096094400b806f05fe01fc00281d90712010c2358b1d0512087404d80a5008e00bc02294570d1215dc4b48513016f08a47ed4045808a0f5a017c18f0302081c0178ff0814b012c03f84ed016e465448382071171026e002801706ea11ac1448b1d00fe00241c4857d021205e436e804709da02d455d83ab080253142dc850e80870b8400b806f05fe023c080800506ea00241c4817301362aec05a80430afa30a48cd84010c4e157444486230b3a11b40f581d70f560bbc33c87372045010e04d8abb016a05cc1ae857100960b8400b800506ea00241c481fb023e010c2b980d902dd010e03f86330086241a04dc17300960d741d5843708020364230863307b9010e15781a5043a081c0c7802f21f5005e0dd807a802b003c8c1400580860f4c00b8015000a03840aa40438086005c00a8005086e026c2ec850906e20384193409b8086005c00a800525ea178c1b892ef01b60c9a03bc02508a901160c28fd2804b1a1c3414015802e010c022830f004a142400a402586ba046c1c18c06802b010c02283d3000a2234186830f002e00948f18fa7002900960218077008a)) (q (ReplayFast.packedGroup 6 0xb74253849f002a085a04ed1870209018e00b800900b600dc04b805f0136018c04e80a507de528c0ff80aa814b005c02d80370bca002404b805f0136018c039409d806e005c004806700b6025c02f809b00c60c3c5bc8de30c4a172c3a385e500e5018e08b806304e609b493f82cb16f2378c12082c92031026e0048131081a128c24d8f83065a0e8410b4097802e017c033803700b60c3c1938cd716f2378c19a823504560a042f280970262128c24d86630191025e08b8073862a00f201bc03700b6208202fc003034d00de2068017000a019c57f800906ba0f7402f8037108e0a1c171853902823e0c33a405f881a04c4033830f002e001457f800900be15245bc82cb034e0a1c1d082e31f06050202fc01706ba167425b805f19ae0a1c2af930d0a71017e196850321a2120202dc0670012005c02d81c701c201cc1d286290b3a0a1c02f4073802e002402d81c70c4e016202dc017000a019c57f8073006e0a1c02d8077881a043a02dc073002e016c9e18b7880b7038406f83a500b6241a039c067061e002400b80052786037c5bc80e105960e940b782950502128c2f2805b035216fc111405b86360cb40f6404989f210f201bc037002e00140248cd702e605c417f8355074e0b2a024c0d1002e00141aa82cb0092038404b404996f20e9405181ee806f005c002804900be016c8178ce7204a00dc813405b80b633ec0c9909880bf005c00283550596335c1878b79014609e202dc05b047a294202dc05b1a0a064c860405b876a33f40c990a68093218c43b8017000a031c43c84550e2e123c08686b4806f01241c4825a802f005c01b947100024bf406b8480806f005c2068001000a0d74222803700ce01c41b98047003612245f8805b01d6017c1438fb109360b7c2f280d11576142c1d584370a7a185a02fc35d088a01c402380eb081a1a641b9846b00be2aec051814328b21ab202fc13101ba0eac09d801c80b7136c25184810c660a1c55d8011129611aa023c1b90ad500de1ae8017088a0004033803585f60d74222862906e62fc414386b908d60c748a194db095e4a12012c41d1215005e00b804700de0094000800506ba00d455d844901a600dc316930d06e61524a6d8409120602743c8937500e6193201ac017004a011c3138001000a037401a80a300b20dd4485821f074a16747d4807680b3026c00480a4808f0094000801725fa208401ac57d0712077c2058fa907ce03e45a483732286016c05a402580020014012803525fa005c1ba830d01a21c5c0238849054e209a023c43503c100d601a8017000a00941ba830d000203440f683a501ba11242558047024a04ac0478e38808f125c08e87851d6500d60028001006a016422480d10f0a011a02cc0050002009400b837508aa00d402f806f061e225c49b80d10872016202fd375082224da01ac01708aa01bc002802506ea0c3c44b8001126e00d422480d1087201649ba817706f6063c483830b04aa378a02cc0050f22378c0c189070a1609542f240358002005c012800506ea0c3422a893700b2045c02f8a59086a00d44b28e052166425c1f690a480bf005c0028375061e0c3400084a1230e172c21c803504ca259485c405980de0bfc1ba830f112e01649ba817706f6063c05a841916f20cd4133826101461fe4078801d107501661ba803588721e4415a8b78804b003c1ae802507ba005c1b98a3308b210dc36080310f62057a012c009001e0004012803510424c1c9ba947117f20ff42f280fb109247843a1869b0a2245a201ac025001e1c5c004947117f2000402f882107fa212401a80592a3e05dc20a94c504aa175c34d85dc806b07b400092fd000a142c29e94db006a02d41198b1c80bf0004068402588aa003e00b8373000200141c4802526ea4c1c01b8abb0146003c3c2805f008f4164835904d07da37f2007c1ed0d8202d40078b1c804b000400b8373004a00dc00b806f05fe0004004837306ba0e2455d80a30a6a0f74387845908be034451985cd1dca02d4023805b120e01f44b2817704ce09840f380f080bf235410088c4808f069410382051165009600b8373000200141c480371576028c02f83fd01a201e436089f7016a547c58e8047001f0094a2b868d0d4a0d0c007822f1bf20eec8354079805607b48c385bf0352045c169405f8002005c1b9803700be0344005405f802e01bc29a82ff00e200041ae863b0d820e7c319841f001217fc30a847101a253ec077824d00af0abc1384037858610da007d26503021f2c6f783bb1ff1002e0f6890680030004005800f006e015c1b9805e80af00dc000800f00ae12fc5bc807f0016001418f890b061e12dc143859d080205cc03b40378002003c02b84bf16f200dc235805900f20dcc186830f0f7612dc209859d0b961004283844a811f023c77e85851e01023e2c485911e8d015e007800b000200dc02b80790efe017c02c84d480bf00dc1ff831f00f24d0c5b8800925521864a148db90d55015e007807f00160004186805f005e003c03f800b00a6003c0008373005e023c080830f0016015a039c30b031e0dea02bc28709160b840a38073023605cc3c84053847a241a017c00f00de0bfc047810100020c3c1b9835d005e014c170821500e6015c27f811b23f2098c1c183ad1576186405a92ab261e063c07f90b280af) (ReplayFast.packedGroup 6 0xfc018c05901ba06ec06f806f005a00c4008856d029e016c360832f2312072c5fb82b709be175408d848b02c6547c0318b1d0f220494047823d01d60b9c8e94063926e10e43c8405b8062004402c80df005a07b409e863303da06ec06f806f0ada004401680dd02c6126c02d81bf016a24dc3c2843920ca063c8a9405b88f624dc3c2893f0872018c85b86af05ce2d0a018c05908ae06ec06f80dd00de00c45b0801b008e06e402d81ed027a01e446282c1010e078449b81dd127d021e20b82c112520e6449f40798942241a02dc1bb0ab20cbc2508bf70682137c2ab84c10bc20c14481405981ba037c01881bb005a0dc420f8079003602640238059081616542ac805a80b306ec20e80df00f2006c06e8099010e04d4016841f06ee016423883e5096612ec26080910aae00ac2798632812316742c08ae880b3037c03c801b01ba00c402385ff00b101e60dd80df005a107c1bb8371083a03740188101015a04cc03c859d03be150c36083e90396024423882a909260272048c01107c603a42e586ab012102760dd80df00f2167429280dd006202b42a1816903be004420e86010b9606ec1b9841d0dba0ec40bc88fd120611e41a98c23189e0e2c5e7407981ba037c01880ad002206ec0808133083a00b403c864f0d8246241f48ae50386072c04e816309361784a8f80a508d60b9c142869b042a143c3cb40a58936058c0dd80df005a0404099841f06ee0dc420e806f01ba00c43d792e1230e0724a7d8471163a02942df81a9040631ba052d5550f0a31a203cc0df037604041b881ed00f203b4240890700b706ec02d802a80f3037406f8031015a06ec3c38011020204cc016841f06ee0dc420e8471070e130425884b90b9617842c18079013b004406f86330059026e115823b01e102460b48091212a07c485540918c26086c84e405b80f2461c2f2405185120a1416d82f1093e0b242ac404f959e20bc36f402d87ce016c0388051005a013c70d80d5029a0292027c051016203740e4805b06e600b48768ead016244f482f8051014e01c403783c1037242c402786892aa2453417980b8809f013c278869103120cc480483bd0f5650d48a5402d80a2029c02d83730122035404e802d20861bdc707402d814e016c028809101aa072404e84f10156025c6ff8dc50b2200b404d40ab80b6029c028809101aa02741c4838d015637fc71686c10173063c05a40ab876e1bdc1f68169034a0d1c83c409da0e2389c02783b70c0605a4863916d013a025c1e78389068e0a6a04ec4eb09fa3ef480b409180b601bc05c805106e601c422c80dd037210dc0a6809107a203740a680eb013a02ac09b8e928157192409b8e72813b03746c28d95031e35b400e813b02b50146053805b06e6015402880ab01aa116421b80c7012202746c28603023a36f406480cd1b29027606b8459086e024404e9043023a032484980b7031e3e6204ec4f100a219242cb8d67013a2e0c2be8689065a043419792870aee3f940ec814881af116421b809100a241c4301811d22da3b0486380cd865a02dc0af40918b460a6c09e80cd071e024487d40cd9b3e0e346dd40c99d263b043248d54818f417c89e90b1023a3ab40c7817d047600ac05bc4e1066902ae02a80a7090202ac06380b701920edc0b48fa1125245bc2c89082818f417c89e8189201102de05b80c70193389c6ff81891be9031e1db8169036609ac49482fd053502ae02d80a709020dc405b806f261e02aa05bce0d21620edc0b48483125102ae24080550156201c210914f21061bdc71940ab8156240c49284e90f0a034458340ab8b423eac12f8902814f016c1b88373083a01bc8878c3d20a230fc870911f0c9216446d180d503123ff405380550902047474f90a3261e44ac05585a102223eac13381eb03cd02ae2eb8936814f016c1b8911f20a20dcc870910f0c92368c06a81891ffa164403881c9078206e4955912b21461eac08885be814b3ab409b8daa813b165c32481a481230eac09e86a70b2e0e4c8a240559e72024402a8f231e960da41a78365197e3cb47a192991f223d4c2f68f5481230154791809107cd025e027809680ab029404e8054814b3d2c6af86491e0902767a585911e09025e1db833280ab065c7a5809700aa285404e4055812e3d2c2698197060e0e241ea86a30d160c240168e451e96015404ecdd307da3cb41b883e680ab00c406a8055010651a428d80cc8137489499083d4812f32fc1838f4b06aa4bd40c58ef281230dcc7a5841d197e0acc78b819121923ba202fc561104d016e0ea8316807f15bc204890308121b7402f88fd08f20c7c01f82d711d20b64464828b03ba240403188d9012222e4166887b00b5024620b8457073205a2031c5bb239a4b8c1f8405f88120c7c01f82d911920a2c36e890303ba24042fb84cd130603f446c403f8812240c18f84090e661be437586a90cb21b7422b847d28f20aec16285791616236448085b30a4a105c207873901e603f447e868f17a2024445c80e1059a01bc01f405b8ba6066404c89b30ada303201bd2f506a9005e1ac818d177900562068820800b005c00a80050185005600b800506aa00dc02d8067061e005c00a871703be102c07c93070b462de41f58474802b005c02f8067006e016c1878009012e026c031809d24a2519c91f943502ee))) (q (q (ReplayFast.packedGroup 6 0x126c1fb84a300fe06ec2ea802d00e203542058077015e038c2df85e5004d00a600383f70946000c0dd85d5005200b40388377081601dc05785bf0bca3b34095915a8053128c03f80e10a1a10ac010804716ae0b2a010c0e1093602ec16f81bb0baa04c401d8e4d0d8202b41be802b0f7e46c2003c003065601fc0038377005a037c07080210ab600a403b803b013e01042ac875f02d2007c28b800f21a2005c1da842b008f08940c3818d1ec5005e00b827719d10106001800706ee00b4070802900ee00ec01081bb00560104a1c826d0979010600381bb0052000c2ea832b06ee00b406f80770786531497783548053000c0038377005a037c07080210ab604ec05f845b00fe04c4227811901d600a42d180d10bca078c33984ef037900a677292c0804316f417182870006001c1bb802d0b7a0b8c01085e50ce6048c78a40218ce604fa00fc02d03760db435940078026001c00f82870041007e20680070b9e15f424085bd0026000c0dd85d500e2035414380ff009a362c00f8cc72112165c859401f9b1640a461081ab2169001e0038013837601dc03883f4800f06ec2ea8813015e0a1c33985e5000e04ac85d40078bca0102001c445002606ec2ea840d0262000c015810507d2001c00f80850052004425183f715ca46247c1863704ca2db423840078376000c2ea8013001a01dc003840b08260a0c1274007888a06ec0068077000600ac2f285d5020a004c572800707fa0a0c4f180418ce63a0a003c5e50376175408283f70c6e09942df8ed08007004c2068131008e006c0068211000603840568011059a001c020863305be45fc28691a123a61efc970859b0f0d01060038047001a006c00180e1015a0b3403b80130816010455e828725b20122020c40d02621e1c23880ed0091001e023800d0036000c07080ad059a004406f8211002606ec2ea840d0262119c2368041070e20f459c808d0cba12c425c941b05be04ec04d92ef0c661b44007806902d20ed467d90250c164212001c047001a01dc00d844503760dc41b9800f00060fa41c3851d289e01642ce81ed01aa16fc003813c80070034206813100920ae400182a901aa124a024c00d00ee08440dd85d5081a04c42de84a305320aa4143847129f60f8c32390188007003403b85e500fe2fc41088013081a04c407282b90542000c122840b07ee16fc013404783760124038804680930124032808501be02fc1f981f303a5012603280130c6606ec0328085010e111403f85d50022034402c80bb07e620ac08084b90a42038497788131772003c11880490b1e06f2043c1bb00ca004c2ea840d026218cc2ff853b08e217041f240858026007c00880290c650196251918716820462014c445002606ec2cc8059017602fc08088b6803f0fa42228013037617542068131003e104c2cc875f00b202ec97783f30202074a00fc5590bfe1f64238400f803e04940dd800f06ea007c829912d023a42940148ea0803f019400f800f1e5e04ac71c81bb1df20dd4798802995ba25aa00fc00f0342007c8298fff031244b200fc12b0052007c06f80e10ab6326200fc1bb00e2007c00781a11cca39540c48ea280cb003c1f380291e1633f4852806524f206ec03880850baa02ba042c0e5037601c49fe8d7f015e461c10786330022202a03cc01b0ec90196007804d0376003c0388409050e01dc01f404d837601c4852927901fe007e07281b8801f00a40078d3100f200a4026800f1962007c67e81bb083a107c070811d193200e40878105023a32648c3823b120610840438d2e803f33f4658811d19320a1411d81ae801f013400781bb005a107c20e80850bca0194857905d1e6e44ec08e818f003e3aaa042c1bb00560a1404540658ce6128c2ca81e10e6a03dc1e28e391df23cc4785818f003f08ec0be400f809a06ec01680790052021400f8065001e01c420f810f083a10bc048841312d21392048c3b1120615940488ef91e623cd40c782f302f90246210864480cb3c2c08e8e78803f003c0dd802d00e2107c087801f00ca00ac144808ba8f60bba032c1bb083a019417783b11e9a42b2032c1bb083a4b1c11d817d076244e40c7905a803f003c0dd802d00e2107c0878377083a17fc008841300ca0b3ca1494fb003611c409392c7047614ec58e8519261e099c3e08219003e05cc06c8b6080cb0a240b082ee801f06ec0168071083e043c2ca91870816012c015947b163a547c25d800f0c9d013603282ef00ca06ec20e8029010a33f4016807106e6107c0dc869901d6409c85381891fce013408b8275003a044c8548647230e16341d8808b0561013603f8077009901960dd8065012200b40378099022e09b458e4099883e01fc3768b1c812306bc032c1bb000600a4042810700ca0384016806f00e20dcc0dc841f06ee083400e83ab01da00ac11a808c80cb041c0324085837604d4099810115b501960dd86c1005600ec3df815302ca02142598005015900a60dd806b0122026406f80e1013a0d54032827f026204ec01482590f7e2de204ec1231df2064c798409980d6030a032c1bb083a300c014825909ce0192048c1231e1601ac06f80e10ab60ce2043c26f0e5101e603c8d1b01be038409181291e4a156c74a4079a08a441484a8189031e3fcc0be930f05e644342f6910a80c709fc061405b80b2) (ReplayFast.packedGroup 6 0x1e00081bb000e038400580d1237e00bc0114007800e002e00091bf000a00040018a61004e003a003c001037603448df82dd0096058c00380d52696067c0178b60800f00048de80d10aa2058c8e3804b237e01d40018117000a0032000c0030002037c0708083000e034c03080290b3a1e1400080df01c2020c001800701a6018406181bb083a054459884d7020603d409180ca800f001c17080170032000406f80c10006045410a827b0015005e00b8019800e000406f80c10032002a009c4130035002e00980010052002a00cc2e1068247a40fa82ab0f35005e001800101c2001c13680130376005c47f8903083a05e400c810b003e282c483401f8c4e006a00bc0130002005c005c0030b3a002a003c0130002001c2ce85a1082606ec001801d0a4a192c01480e10ee6037c00184630762107c1bb811712064bbc25d94c516f61c1c23883c507ca03a472040078006045c00989030bca241c3398bb7000d004e000800300ea012c0b181170bca007c009803d28aa0412009c00101c2000c08b85e5003e00f4082823f007253ec0098bb8803f000c306401398c60012006c2d1177208c2000c1bb000600041b8803f000206ec03783410042003400081bb00de0d0425c84af23d20dc42ec82f7005a000c1fe801f03da188c09e803101aa008c02784b50f0a112409285f11e9d00060dd802d0006004c0ef802b230e045c2f28001083a10fc03a80250b8637542ec837508ca1e145f8803102020c4c073850b01aa0224173811b02a619f429140018376004c016802b230e17940018117058e077c000800f00e201bc01a82dd02c6089c08087af026600ec02181a90b7e06241018b7d231e3bc201dc1ed0b0a1644926871320f900d63c28bf10a22179402181a903123bba015c013005a0ff40ef8001001e000c015803502c61e14020855d0d3600ec31b8eca8083004c01a8163059206ec038806f00061074012845700b6082c26b8546806b00ac00981bb005a0ff40ef8001001e000c6e38035008201d401284490ab20b4409740418006157434d803b0c6e01140c78e508077161434f40358056004c0dd802d07fa077c000800f000600c405a80250aba1a6c0c78209008900ae00981df0376000ca3b810500ea009426b80308027000c00081bb005a004c209801b003b107401f401b8006036a009c00312d100060078001209244642c4801304e206ec01684130006159448184392222107439781788027003c00091192092162400181df0026012c3c24013822e06a47934001801e06ec03880130036000400e802b20d640447a38125023a43048a98ebb083a50a4a7d8105013606047e0402b876a000c4928785009617940d985d71e9100760dd802d00020ff400780130036000c08b804b230e11240188389004a1a6c2ae8e25202645a427b80968003003c009801b037601bc001801d022e04540768035076a0edc0158e23089243049658a612936000400685870f4900d600188fe80570a24860401d801e004c00d80570036000c48388ff011e0ed401a811d20d6404475d818104763f0200dc1bb00e200b40b4859d081601041da83b720d640446338e2301aa090c10781811f82430400e80b704d2267475d4013801e00b4001801326ea006c0b4840b076a0edc8b58e23089210c47a3401b8376004ca8f84af00de05dc9ba802d00e2000c01d83fd230e059c00d804705d201240f6802b06f624da024c4b9095e06ec038806f0006155419780a300f20922023c2db179a0baa00dc1bb2a3e01bc0bb82db0976000c224811504da006c8d8800516c100ee0dd806f02ee4dd400189030f0a45ac2108f4704da4302009c00f000600ec9a085070082004c14381170aa2058c4fb81ed035216fc7a440138376004c12381630cae51544fb80d5005614cc01140138006045c0094041805a05a42058287076a430201dc00f0376012c1708227020204cc01d8169076a0edc6348e2301aa07a41218db1026e43049628eba8077012c001800b009600d40dd82e1044e04040b9804b001e00b4001930f0c664adc10c80d914c100d60018052805303840318354804f055c16a402189760014197401f8aa6169c2aa40198006045c170833d23820a7a00bc45707ce037c070808300062cc402e855b03760df408b83a51806012c1708af30c420684308863303fa47041514013850e000c4838155023d0036001800a800f023c79b4003800601fc00392a10009001e00184db037601fc2ea8007001a0ff417d84a30e42042c0e7400d800e000c00680770bca01fc34286730026037c05f8177050e40cc68481871fd9004e03f80350375001e001800d00ee17940038673050e4332003c007000606ec00680770bca01fc2ea82fb07ee16fc3158bf1203606248b540078006003403b85e5000e41f417d83f70b7d00360dd807108d1001e2f2867320f9000e001832b00fe001c16f800d01a206ec204840b2912145c349802a801b001c24d80bb1682000c0dd8029004e0384010850d0076003404f801306ee019403e8019005601443948169003e0ed400b4013804e038401d809f000e00841fb8003065601fc0dd85d5002610244518cc9027a1ca421d8a99145e2ac44be83b9099500ee00380270042038424d80bb05be000c03f8077015a1cac226856706ee05646644027800e)) (q (ReplayFast.packedGroup 5 0x5d408580108013002c29b800b0002019c20e87170872175c248859500120a04452855d0bf21b648c0861f000e000422a810510963aa42c48e6e8013002c0338595000210748c38318800b00240098001000e128c0858455002a21a42b08017051a01ec002806d237e34ea00bc0070016000422a843f0e2e282c43540158016001c00084550a6e10bc38b83150601004e00088630e2e000400985df16e6043437d91d7060621da009c00b000210fc38b943110f1004600080070cee0a4c5d9842c801f17fc3fd400980020c54004400d80022cdc17c400b8002002c006800708aa003c00a840d104e017c00987db0022452c1e5841d109604147674013883e0004206800b000e115402f800f087202a2007c001001646fc93085d70872003c00281b08023175c21c8822801b1034006400fa266107c8a7400d8bae00260048001175a002e00087168013179408b8f031e6e001c00084550b223d22003c001000e102c004800b0fb60414425800d0aba0eba005c00b000e102c16e844c801b002ca3580068013001c205800907cd001e0078015099e002c007800d05120a1c170820f0026005400381310022005c363826d02bd005e11a92af29ca168a00ac0010029004e005800d0512003c5ba8080801b004c035800b001e001c09882e5001a004451889e916f200da009c00f1a16002c007800702620b9400680110b46536c81a90c7031e3e32008cb9916ea2bf427d400d801e0034003840d093a1104127400f800220840008413001a002c20684f5098a10fc0078011057a1c5c21c80a08023000400580c505ca04c40cc801106322e641668ad5183a172ca77401180160a1c2f98288801f0004209800f081a003421f87170a6e10bc0ae400f801a103421f800b0e820882006c00100ce01ec0058bbb0185002e005840d001a164c205807d05be501437686930fae371c0af400d8002002c007800d0e2e042c0868001081a2ea2007c0010016103429f8565058a003c43c81dd0e2d003e20684a4801b000438b8009000221145e288788017000400680070816002c0048717001e1f6c08b8055023a0f12007c0070816002c03e8009020a0a1434d855d0002102c03e81cd1da500360008007081601f400580cf065612545b386e103fe0b6c08393ed00ce0a142f2823f00660c5403981df06e63ea405a82f90e2e2eb4778818511c9002e1f3840b000f0004410400387021c32000c0070002102c01682ec8003000c006817912060f6c0008027001e002c00381690bae036c07b84770022104c31383b317723a7a006c00303760074003400b8376001c001801d000e0384016840b0025) (q (ReplayFast.packedGroup 3 0x124400180050012126c05880130129000e000871700160004003800505f2115424885d7087200442b2832b08f6005443b83810ac246cc00986f90dfa02c434b863d0c8200341ec83db00060a5c43c82931042003c20e84c501790056000800b0bae1244428951910c620841719185016221dc009c0070002001417c84550ac22f8a008c0070002001417c801108a900360038001000a0be423d8455106e00341cb4011812621da004c00110610016003800108aa001400487170022004c20e8879104205d40858a0b10ed004e00585368023001c000800500121c5c2eb849108aa21dc2b091b30df61bf441091d70c82) (ReplayFast.packedGroup 0 0x16000c2ca80010e2e001c00080050006115405980010bae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31983 : (runProg 6 (evenMask 217) (s31983,get4 s31983 0) p31983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h20 h60 h63 h64 h76 h78 h80 h84 h88 h103 h104 h107 h116 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u16 (R u14 (R u12 Z778 12) 14) 16)
  have u8 := (R u16 (R u14 (R u12 Z788 12) 14) 16)
  have u32 := (R u16 (R u14 (R u12 Z789 12) 14) 16)
  have u48 := (R u16 (R u14 (R u12 Z790 12) 14) 16)
  have u28 := (R u60 (R u20 (R u12 Z1433 12) 20) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4675 u48 48) u107 107),(R (R Z7606 u104 104) u116 116),(R u1 Z3 1)⟩,⟨(R u20 Z1202 20),Z5634,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2175,(R Z6508 u28 28),Z2175,Z2175⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7119 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4857 u8 8) u32 32),(R (R Z7686 u64 64) u88 88),(R u1 Z195 1)⟩,⟨Z1440,(R (R Z5791 u48 48) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2357 109),(R Z6712 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3591,(R Z7245 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5261 u15 15) u32 32),(R Z7762 u64 64),(R (R Z506 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6054 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z6833 u28 28) u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3886,(R Z7339 u88 88),Z3886,Z3886⟩⟩,⟨⟨(R u20 Z990 20),(R Z5495 u107 107),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u45 Z1873 45),Z6352,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2843,(R Z6979 u88 88),Z2843,Z2843⟩,⟨(R Z4404 u48 48),(R Z7513 u28 28),(R Z4404 u48 48),(R Z4404 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4773 u8 8) u15 15) u32 32),(R Z7632 u64 64),(R u65 Z31 65)⟩,⟨Z1327,Z5670,Z1327,Z1327⟩,⟨Z2209,Z6556,Z2209,Z2209⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7158 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z286,(R (R Z4884 u8 8) u48 48),(R Z7703 u28 28),Z286⟩,⟨(R u93 Z1488 93),(R (R Z5826 u103 103) u107 107),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2484 u80 80),Z6760,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3689,(R Z7265 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u12 Z569 12),(R Z5283 u15 15),Z7788,(R u12 Z569 12)⟩,⟨Z1760,Z6114,Z1760,Z1760⟩,⟨(R u113 Z2726 113),Z6851,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨(R Z4196 u15 15),Z7360,(R Z4196 u15 15),(R Z4196 u15 15)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5537 u32 32) u48 48),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,Z6386,Z1967,Z1967⟩,⟨(R (R (R Z2891 u88 88) u104 104) u116 116),Z7004,(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R (R Z2891 u88 88) u104 104) u116 116)⟩,⟨(R Z4496 u48 48),Z7535,(R Z4496 u48 48),(R Z4496 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4809 u8 8),(R Z7650 u88 88),(R u65 Z70 65)⟩,⟨Z1352,(R Z5713 u32 32),Z1352,Z1352⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R Z6606 u104 104) u116 116),(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3335,Z7185,Z3335,Z3335⟩⟩,⟨⟨Z332,(R Z5215 u15 15),(R (R Z7719 u28 28) u116 116),Z332⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5962,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2515 113),(R Z6794 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3741,(R (R Z7282 u64 64) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R Z773 u80 80),Z5421,(R Z7809 u104 104),(R Z773 u80 80)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6156,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2772,(R (R Z6873 u64 64) u116 116),Z2772,Z2772⟩,⟨(R Z4227 u15 15),Z7381,(R Z4227 u15 15),(R Z4227 u15 15)⟩⟩,⟨⟨Z1128,(R (R Z5560 u103 103) u107 107),Z1128,Z1128⟩,⟨Z1999,Z6430,Z1999,Z1999⟩,⟨Z2979,Z7039,Z2979,Z2979⟩,⟨(R Z4539 u32 32),(R Z7553 u116 116),(R Z4539 u32 32),(R Z4539 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4836 u8 8),(R (R Z7667 u88 88) u116 116),(R u65 Z127 65)⟩,⟨Z1388,(R (R Z5741 u32 32) u107 107),Z1388,Z1388⟩,⟨(R u109 Z2319 109),Z6648,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3495,(R Z7228 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5241 u15 15) u107 107),(R Z7740 u64 64),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1590 93),(R Z6006 u116 116),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2555 113),Z6814,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3863,Z7313,Z3863,Z3863⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5458 u32 32) u107 107),(R Z7833 u116 116),(R Z930 u84 84)⟩,⟨Z1833,(R Z6212 u116 116),Z1833,Z1833⟩,⟨(R u63 Z2795 63),(R Z6947 u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z4336,(R Z7495 u116 116),Z4336,Z4336⟩⟩,⟨⟨Z1161,(R Z5598 u32 32),Z1161,Z1161⟩,⟨(R u109 Z2116 109),(R Z6468 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7088,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩,⟨Z4616,(R Z7575 u88 88),Z4616,Z4616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4695 u48 48),(R (R Z7611 u64 64) u104 104),(R u65 Z19 65)⟩,⟨Z1254,(R Z5645 u48 48),Z1254,Z1254⟩,⟨Z2182,(R Z6520 u28 28),Z2182,Z2182⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7124 u28 28),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4864 u8 8),(R Z7690 u28 28),(R u65 Z232 65)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5797 u48 48),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2363 109),(R Z6723 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3632,Z7250,Z3632,Z3632⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5266 u15 15) u32 32),(R Z7772 u104 104),(R (R Z511 u76 76) u78 78)⟩,⟨Z1735,Z6064,Z1735,Z1735⟩,⟨(R u113 Z2617 113),(R Z6837 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R Z3998 u8 8),(R Z7344 u28 28),(R Z3998 u8 8),(R Z3998 u8 8)⟩⟩,⟨⟨(R u20 Z996 20),Z5511,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1924,Z6362,Z1924,Z1924⟩,⟨Z2850,(R (R Z6984 u28 28) u104 104),Z2850,Z2850⟩,⟨(R Z4426 u32 32),(R Z7517 u28 28),(R Z4426 u32 32),(R Z4426 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4777 u8 8) u15 15),(R (R Z7636 u28 28) u88 88),(R u1 Z39 1)⟩,⟨(R Z1333 u28 28),(R (R Z5682 u48 48) u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2213,(R Z6572 u104 104),Z2213,Z2213⟩,⟨Z3304,Z7164,Z3304,Z3304⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4890 u8 8) u107 107),(R (R Z7707 u28 28) u104 104),(R Z295 u78 78)⟩,⟨(R u93 Z1492 93),(R (R Z5838 u48 48) u107 107),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),Z6765,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3708,(R Z7269 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (R Z5288 u15 15) u103 103),(R Z7795 u64 64),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1765,(R Z6122 u88 88),Z1765,Z1765⟩,⟨Z2748,(R (R Z6857 u104 104) u116 116),Z2748,Z2748⟩,⟨(R Z4204 u15 15),Z7365,(R Z4204 u15 15),(R Z4204 u15 15)⟩⟩,⟨⟨Z1107,(R Z5543 u103 103),Z1107,Z1107⟩,⟨(R Z1972 u104 104),(R Z6402 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2927 113),(R Z7011 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R Z4518 u32 32),(R Z7539 u104 104),(R Z4518 u32 32),(R Z4518 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4818 u8 8) u103 103),(R (R Z7654 u88 88) u116 116),(R u1 Z92 1)⟩,⟨Z1356,(R Z5721 u32 32),Z1356,Z1356⟩,⟨(R u45 Z2297 45),(R Z6614 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3372,(R Z7204 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z347,(R (R Z5224 u15 15) u32 32),(R Z7725 u28 28),Z347⟩,⟨(R u93 Z1528 93),Z5978,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),Z6799,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3774,(R Z7286 u64 64),Z3774,Z3774⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5426 u48 48),(R Z7813 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,(R Z6168 u64 64),Z1821,Z1821⟩,⟨Z2776,Z6879,Z2776,Z2776⟩,⟨(R (R Z4234 u15 15) u48 48),(R Z7386 u116 116),(R (R Z4234 u15 15) u48 48),(R (R Z4234 u15 15) u48 48)⟩⟩,⟨⟨Z1140,(R Z5566 u107 107),Z1140,Z1140⟩,⟨Z2033,Z6440,Z2033,Z2033⟩,⟨Z2992,Z7055,Z2992,Z2992⟩,⟨(R Z4560 u103 103),Z7559,(R Z4560 u103 103),(R Z4560 u103 103)⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4841 u8 8) u103 103),(R (R Z7673 u88 88) u116 116),Z139⟩,⟨Z1392,Z5754,Z1392,Z1392⟩,⟨(R u109 Z2323 109),(R Z6660 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3531,(R (R Z7232 u88 88) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5247 u15 15) u32 32),(R Z7745 u104 104),(R u65 Z441 65)⟩,⟨Z1645,Z6014,Z1645,Z1645⟩,⟨(R Z2574 u116 116),(R Z6820 u88 88),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3873,(R Z7319 u64 64),Z3873,Z3873⟩⟩,⟨⟨Z934,Z5469,(R Z7837 u116 116),Z934⟩,⟨Z1837,Z6220,Z1837,Z1837⟩,⟨(R u63 Z2807 63),Z6952,(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨Z4356,(R Z7500 u64 64),Z4356,Z4356⟩⟩,⟨⟨Z1186,(R Z5606 u32 32),Z1186,Z1186⟩,⟨Z2150,(R Z6476 u88 88),Z2150,Z2150⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z7093,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨(R (R Z4631 u48 48) u103 103),(R (R Z7582 u28 28) u116 116),(R (R Z4631 u48 48) u103 103),(R (R Z4631 u48 48) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4704 u48 48),(R Z7619 u116 116),(R u65 Z23 65)⟩,⟨(R u93 Z1286 93),(R (R Z5658 u32 32) u48 48),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2186,Z6536,Z2186,Z2186⟩,⟨Z3195,(R Z7137 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z247,(R (R Z4871 u8 8) u48 48),(R Z7695 u28 28),Z247⟩,⟨(R u29 Z1473 29),(R Z5807 u48 48),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6751,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3642,Z7255,Z3642,Z3642⟩⟩,⟨⟨Z555,(R (R Z5271 u15 15) u107 107),(R Z7776 u116 116),Z555⟩,⟨Z1751,(R Z6078 u116 116),Z1751,Z1751⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6841,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨(R Z4016 u8 8),(R Z7348 u28 28),(R Z4016 u8 8),(R Z4016 u8 8)⟩⟩,⟨⟨(R u20 Z1005 20),(R Z5524 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1940,(R Z6370 u104 104),Z1940,Z1940⟩,⟨Z2859,(R Z6989 u28 28),Z2859,Z2859⟩,⟨(R Z4450 u48 48),(R Z7523 u104 104),(R Z4450 u48 48),(R Z4450 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4782 u8 8) u15 15),(R (R Z7640 u28 28) u88 88),(R u65 Z62 65)⟩,⟨Z1342,(R (R Z5693 u48 48) u107 107),Z1342,Z1342⟩,⟨Z2244,Z6582,Z2244,Z2244⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7169 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z300,(R Z4899 u8 8),(R (R (R Z7711 u28 28) u64 64) u104 104),Z300⟩,⟨(R u93 Z1496 93),Z5848,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),(R Z6771 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3718,Z7273,Z3718,Z3718⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5294 u15 15),(R Z7799 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1788,Z6134,Z1788,Z1788⟩,⟨Z2757,(R (R Z6862 u64 64) u104 104),Z2757,Z2757⟩,⟨(R (R Z4212 u15 15) u32 32),(R (R Z7371 u104 104) u116 116),(R (R Z4212 u15 15) u32 32),(R (R Z4212 u15 15) u32 32)⟩⟩,⟨⟨Z1114,Z5549,Z1114,Z1114⟩,⟨(R Z1976 u104 104),Z6412,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2942,(R Z7023 u116 116),Z2942,Z2942⟩,⟨(R Z4526 u32 32),(R Z7544 u104 104),(R Z4526 u32 32),(R Z4526 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4827 u8 8) u32 32),(R (R Z7659 u64 64) u88 88),(R u1 Z103 1)⟩,⟨Z1360,(R (R Z5728 u32 32) u103 103),Z1360,Z1360⟩,⟨(R u45 Z2306 45),(R Z6622 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3385,Z7212,Z3385,Z3385⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z5229 u15 15) u107 107),(R Z7730 u28 28),(R Z351 u103 103)⟩,⟨(R u93 Z1535 93),(R Z5988 u28 28),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2524 49),Z6804,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3826,Z7290,Z3826,Z3826⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5441,(R Z7818 u116 116),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,Z6184,Z1825,Z1825⟩,⟨Z2780,Z6908,Z2780,Z2780⟩,⟨(R Z4246 u15 15),Z7395,(R Z4246 u15 15),(R Z4246 u15 15)⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z5572 u48 48) u107 107),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2052 u8 8) u48 48),(R (R Z6452 u28 28) u88 88),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R Z2996 u124 124),Z7066,(R Z2996 u124 124),(R Z2996 u124 124)⟩,⟨(R Z4590 u103 103),(R (R Z7567 u28 28) u88 88),(R Z4590 u103 103),(R Z4590 u103 103)⟩⟩⟩,⟨⟨⟨Z180,(R Z4845 u8 8),(R (R (R Z7677 u64 64) u88 88) u116 116),Z180⟩,⟨Z1396,(R Z5769 u48 48),Z1396,Z1396⟩,⟨(R u109 Z2328 109),(R (R Z6672 u64 64) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3563,(R Z7236 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z455,(R Z5251 u15 15),Z7749,Z455⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6026 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R Z6824 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3877,Z7330,Z3877,Z3877⟩⟩,⟨⟨Z979,Z5477,Z7844,Z979⟩,⟨Z1853,Z6242,Z1853,Z1853⟩,⟨(R (R Z2834 u103 103) u127 127),Z6969,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨Z4374,(R (R Z7504 u88 88) u104 104),Z4374,Z4374⟩⟩,⟨⟨Z1192,Z5613,Z1192,Z1192⟩,⟨Z2157,(R Z6486 u88 88),Z2157,Z2157⟩,⟨(R u60 Z3060 60),(R Z7099 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩,⟨(R Z4643 u103 103),(R Z7591 u116 116),(R Z4643 u103 103),(R Z4643 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4769 u8 8) u15 15),Z7625,(R u65 Z27 65)⟩,⟨(R u93 Z1299 93),(R Z5664 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,(R Z6546 u116 116),Z2198,Z2198⟩,⟨Z3207,(R (R Z7146 u104 104) u116 116),Z3207,Z3207⟩⟩,⟨⟨Z276,(R (R (R Z4878 u8 8) u48 48) u103 103),(R (R Z7699 u28 28) u116 116),Z276⟩,⟨(R u93 Z1484 93),(R Z5819 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2467,(R Z6756 u104 104),Z2467,Z2467⟩,⟨Z3675,(R Z7259 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z5277 u15 15) u103 103),(R Z7783 u116 116),(R (R Z562 u76 76) u107 107)⟩,⟨Z1755,Z6086,Z1755,Z1755⟩,⟨(R u113 Z2713 113),(R Z6847 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨(R (R Z4032 u8 8) u48 48),Z7353,(R (R Z4032 u8 8) u48 48),(R (R Z4032 u8 8) u48 48)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5533 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1949,(R Z6378 u116 116),Z1949,Z1949⟩,⟨Z2868,(R Z6995 u116 116),Z2868,Z2868⟩,⟨Z4462,(R Z7530 u64 64),Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4804 u8 8),(R (R Z7644 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z1346,(R Z5708 u32 32),Z1346,Z1346⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6592,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7180 u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),(R (R Z5211 u15 15) u32 32),(R Z7715 u28 28),(R (R Z325 u8 8) u15 15)⟩,⟨Z1500,Z5954,Z1500,Z1500⟩,⟨(R u113 Z2511 113),Z6775,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3735,(R Z7278 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5301 u15 15) u107 107),(R (R Z7805 u104 104) u116 116),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z6146 u116 116),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨Z2768,(R Z6869 u116 116),Z2768,Z2768⟩,⟨(R Z4219 u15 15),(R (R Z7376 u64 64) u104 104),(R Z4219 u15 15),(R Z4219 u15 15)⟩⟩,⟨⟨Z1119,(R Z5554 u48 48),Z1119,Z1119⟩,⟨Z1985,Z6422,Z1985,Z1985⟩,⟨(R u60 Z2958 60),Z7029,(R u60 Z2958 60),(R u60 Z2958 60)⟩,⟨(R (R Z4534 u32 32) u48 48),Z7549,(R (R Z4534 u32 32) u48 48),(R (R Z4534 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4831 u8 8),(R (R Z7663 u88 88) u104 104),(R u65 Z117 65)⟩,⟨(R Z1383 u28 28),(R Z5734 u32 32),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2315 109),Z6634,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3452,Z7223,Z3452,Z3452⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5236 u15 15) u32 32),(R Z7735 u116 116),(R (R Z401 u80 80) u104 104)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5996,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2530 49),Z6809,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3858,(R Z7308 u88 88),Z3858,Z3858⟩⟩,⟨⟨Z908,Z5450,Z7825,Z908⟩,⟨Z1829,Z6198,Z1829,Z1829⟩,⟨Z2784,Z6923,Z2784,Z2784⟩,⟨Z4318,(R Z7490 u28 28),Z4318,Z4318⟩⟩,⟨⟨Z1148,(R Z5579 u48 48),Z1148,Z1148⟩,⟨Z2083,(R Z6460 u88 88),Z2083,Z2083⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7084 u28 28),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩,⟨(R Z4603 u48 48),(R Z7571 u88 88),(R Z4603 u48 48),(R Z4603 u48 48)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4852 u8 8) u32 32),(R (R Z7681 u64 64) u88 88),(R (R Z191 u76 76) u84 84)⟩,⟨Z1407,(R Z5781 u48 48),Z1407,Z1407⟩,⟨(R u45 Z2337 45),Z6692,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3572,(R (R Z7240 u28 28) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z475 12),(R Z5256 u15 15),(R Z7757 u116 116),(R u12 Z475 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6046,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6829 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3882,(R (R Z7335 u88 88) u104 104),Z3882,Z3882⟩⟩,⟨⟨(R Z984 u84 84),(R Z5484 u103 103),(R Z7850 u64 64),(R Z984 u84 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6274,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6975 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,⟨(R Z4392 u103 103),(R Z7508 u88 88),(R Z4392 u103 103),(R Z4392 u103 103)⟩⟩,⟨⟨(R Z1197 u88 88),Z5623,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2164,(R Z6496 u28 28),Z2164,Z2164⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z7112 u88 88) u116 116),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨Z4659,Z7601,Z4659,Z4659⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4676 u48 48) u107 107),(R Z7607 u104 104),(R u1 Z4 1)⟩,⟨Z1205,(R (R Z5638 u48 48) u107 107),Z1205,Z1205⟩,⟨Z2176,(R (R Z6510 u28 28) u116 116),Z2176,Z2176⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7120 u28 28) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4860 u8 8) u103 103),(R (R Z7687 u64 64) u88 88),(R u65 Z221 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5792 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2358 109),Z6718,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3596,(R Z7246 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z5262 u15 15) u32 32) u107 107),(R Z7769 u104 104),(R (R Z507 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6056 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6834 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R (R Z3984 u8 8) u15 15),(R Z7341 u88 88),(R (R Z3984 u8 8) u15 15),(R (R Z3984 u8 8) u15 15)⟩⟩,⟨⟨(R u20 Z992 20),(R Z5497 u107 107),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u109 Z1905 109),(R Z6354 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2844,(R Z6980 u88 88),Z2844,Z2844⟩,⟨Z4406,(R (R Z7514 u28 28) u104 104),Z4406,Z4406⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4774 u8 8) u15 15),(R (R Z7633 u28 28) u88 88),(R u65 Z32 65)⟩,⟨(R Z1328 u28 28),Z5673,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2210,Z6560,Z2210,Z2210⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7159 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z289,(R Z4885 u8 8),(R (R Z7704 u28 28) u64 64),Z289⟩,⟨(R u93 Z1489 93),(R (R Z5828 u48 48) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6761,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3690,(R (R Z7266 u104 104) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R (R Z5285 u15 15) u103 103),Z7789,(R u16 (R u12 Z570 12) 16)⟩,⟨Z1761,Z6116,Z1761,Z1761⟩,⟨Z2731,Z6854,Z2731,Z2731⟩,⟨(R Z4198 u15 15),(R Z7361 u64 64),(R Z4198 u15 15),(R Z4198 u15 15)⟩⟩,⟨⟨Z1091,(R Z5538 u32 32),Z1091,Z1091⟩,⟨Z1968,Z6392,Z1968,Z1968⟩,⟨(R (R (R Z2892 u88 88) u104 104) u116 116),(R Z7008 u64 64),(R (R (R Z2892 u88 88) u104 104) u116 116),(R (R (R Z2892 u88 88) u104 104) u116 116)⟩,⟨Z4498,Z7536,Z4498,Z4498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4811 u8 8),(R (R Z7651 u64 64) u88 88),(R u65 Z71 65)⟩,⟨Z1353,(R Z5715 u32 32),Z1353,Z1353⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R Z6608 u104 104) u116 116),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨Z3337,Z7186,Z3337,Z3337⟩⟩,⟨⟨Z334,(R (R Z5217 u15 15) u48 48),(R (R Z7720 u28 28) u116 116),Z334⟩,⟨(R u29 Z1509 29),Z5966,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),(R Z6795 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3756,Z7283,Z3756,Z3756⟩⟩,⟨⟨(R Z774 u80 80),Z5422,(R Z7810 u104 104),(R Z774 u80 80)⟩,⟨Z1818,Z6158,Z1818,Z1818⟩,⟨Z2773,Z6875,Z2773,Z2773⟩,⟨(R Z4228 u15 15),(R Z7382 u64 64),(R Z4228 u15 15),(R Z4228 u15 15)⟩⟩,⟨⟨Z1131,(R (R Z5561 u48 48) u103 103),Z1131,Z1131⟩,⟨Z2001,Z6432,Z2001,Z2001⟩,⟨Z2982,(R Z7042 u28 28),Z2982,Z2982⟩,⟨(R Z4546 u32 32),(R Z7554 u116 116),(R Z4546 u32 32),(R Z4546 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4838 u8 8) u32 32),(R Z7668 u88 88),(R u65 Z128 65)⟩,⟨Z1389,(R (R Z5743 u32 32) u48 48),Z1389,Z1389⟩,⟨(R u109 Z2320 109),(R Z6654 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3498,(R Z7229 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5242 u15 15) u48 48),(R Z7741 u104 104),(R u1 Z408 1)⟩,⟨(R u93 Z1591 93),(R Z6008 u116 116),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2556 113),Z6815,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3864,(R Z7314 u116 116),Z3864,Z3864⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5459 u32 32) u48 48),(R Z7834 u116 116),(R Z931 u84 84)⟩,⟨Z1834,Z6214,Z1834,Z1834⟩,⟨(R u63 Z2796 63),(R Z6948 u28 28),(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨(R Z4338 u103 103),Z7497,(R Z4338 u103 103),(R Z4338 u103 103)⟩⟩,⟨⟨Z1167,(R Z5601 u32 32),Z1167,Z1167⟩,⟨(R u109 Z2128 109),(R (R Z6470 u88 88) u116 116),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7089 u116 116),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,⟨(R Z4623 u103 103),(R Z7576 u88 88),(R Z4623 u103 103),(R Z4623 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4696 u48 48),(R Z7612 u116 116),(R u65 Z20 65)⟩,⟨(R u29 Z1255 29),Z5648,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2183,(R Z6524 u28 28),Z2183,Z2183⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7125 u28 28),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4866 u8 8),(R (R Z7691 u28 28) u116 116),(R u65 Z233 65)⟩,⟨(R u29 Z1468 29),Z5798,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2381 u78 78),(R Z6725 u116 116),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3633,(R Z7251 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z512,(R Z5268 u15 15),(R Z7773 u104 104),Z512⟩,⟨Z1736,Z6066,Z1736,Z1736⟩,⟨(R Z2626 u116 116),(R (R Z6838 u28 28) u64 64),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨(R (R Z4006 u8 8) u32 32),(R (R Z7345 u28 28) u104 104),(R (R Z4006 u8 8) u32 32),(R (R Z4006 u8 8) u32 32)⟩⟩,⟨⟨(R u20 Z999 20),(R Z5513 u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1925,Z6364,Z1925,Z1925⟩,⟨Z2852,(R Z6985 u28 28),Z2852,Z2852⟩,⟨(R Z4438 u103 103),(R Z7519 u28 28),(R Z4438 u103 103),(R Z4438 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4778 u8 8) u15 15) u107 107),(R (R (R Z7637 u28 28) u88 88) u116 116),(R u1 Z42 1)⟩,⟨Z1335,(R Z5683 u103 103),Z1335,Z1335⟩,⟨Z2214,Z6576,Z2214,Z2214⟩,⟨Z3305,Z7165,Z3305,Z3305⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4892 u8 8) u107 107),(R (R Z7708 u28 28) u104 104),(R Z297 u78 78)⟩,⟨(R u93 Z1493 93),(R Z5839 u107 107),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2495 49),(R Z6767 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3710,(R Z7270 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R (R Z5290 u15 15) u103 103),(R Z7796 u64 64),(R u16 (R u12 Z578 12) 16)⟩,⟨Z1770,(R Z6124 u88 88),Z1770,Z1770⟩,⟨Z2749,(R Z6858 u104 104),Z2749,Z2749⟩,⟨(R Z4207 u15 15),Z7368,(R Z4207 u15 15),(R Z4207 u15 15)⟩⟩,⟨⟨Z1108,(R Z5545 u107 107),Z1108,Z1108⟩,⟨(R Z1973 u104 104),(R Z6404 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2928 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨(R (R Z4522 u32 32) u103 103),(R (R Z7540 u104 104) u116 116),(R (R Z4522 u32 32) u103 103),(R (R Z4522 u32 32) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4820 u8 8) u107 107),(R Z7655 u88 88),(R u1 Z99 1)⟩,⟨Z1357,(R (R Z5725 u32 32) u103 103),Z1357,Z1357⟩,⟨(R u45 Z2298 45),(R Z6616 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3373,Z7206,Z3373,Z3373⟩⟩,⟨⟨(R Z348 u103 103),(R Z5225 u15 15),(R (R Z7726 u28 28) u64 64),(R Z348 u103 103)⟩,⟨(R u93 Z1530 93),Z5980,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2520 113),(R Z6800 u116 116),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3811,Z7287,Z3811,Z3811⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5434,(R (R Z7814 u64 64) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1822,Z6170,Z1822,Z1822⟩,⟨Z2777,(R Z6883 u64 64),Z2777,Z2777⟩,⟨(R (R Z4236 u15 15) u48 48),(R (R Z7387 u64 64) u116 116),(R (R Z4236 u15 15) u48 48),(R (R Z4236 u15 15) u48 48)⟩⟩,⟨⟨Z1141,(R Z5567 u48 48),Z1141,Z1141⟩,⟨Z2036,Z6444,Z2036,Z2036⟩,⟨(R Z2993 u124 124),(R Z7056 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩,⟨Z4564,Z7562,Z4564,Z4564⟩⟩⟩,⟨⟨⟨Z141,(R Z4842 u8 8),(R (R Z7674 u88 88) u116 116),Z141⟩,⟨Z1393,Z5757,Z1393,Z1393⟩,⟨(R u109 Z2324 109),(R Z6664 u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3536,(R Z7233 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z446 65),(R Z5248 u15 15),(R Z7746 u104 104),(R u65 Z446 65)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6016,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2575,(R (R Z6821 u88 88) u104 104),Z2575,Z2575⟩,⟨Z3874,(R Z7320 u88 88),Z3874,Z3874⟩⟩,⟨⟨Z936,(R Z5473 u103 103),(R Z7838 u116 116),Z936⟩,⟨Z1838,Z6222,Z1838,Z1838⟩,⟨Z2810,(R Z6953 u116 116),Z2810,Z2810⟩,⟨Z4362,(R (R Z7501 u28 28) u88 88),Z4362,Z4362⟩⟩,⟨⟨Z1187,Z5608,Z1187,Z1187⟩,⟨Z2151,(R Z6480 u88 88),Z2151,Z2151⟩,⟨(R (R Z3051 u107 107) u127 127),(R Z7094 u64 64),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩,⟨(R Z4633 u103 103),(R Z7583 u28 28),(R Z4633 u103 103),(R Z4633 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4714,(R Z7620 u116 116),(R u65 Z24 65)⟩,⟨(R u93 Z1287 93),(R Z5659 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,(R Z6538 u104 104),Z2187,Z2187⟩,⟨Z3198,Z7138,Z3198,Z3198⟩⟩,⟨⟨(R u14 Z256 14),(R Z4872 u8 8),(R (R Z7696 u28 28) u64 64),(R u14 Z256 14)⟩,⟨(R u29 Z1474 29),(R Z5809 u48 48),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6752 u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3644,(R Z7256 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5272 u15 15) u48 48),Z7778,(R Z559 u76 76)⟩,⟨Z1752,(R Z6080 u116 116),Z1752,Z1752⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6842 u116 116),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,⟨(R (R Z4020 u8 8) u103 103),(R Z7349 u28 28),(R (R Z4020 u8 8) u103 103),(R (R Z4020 u8 8) u103 103)⟩⟩,⟨⟨(R u20 Z1008 20),Z5525,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1943,(R Z6372 u104 104),Z1943,Z1943⟩,⟨(R Z2861 u64 64),(R Z6990 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨(R Z4451 u48 48),Z7524,(R Z4451 u48 48),(R Z4451 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4800 u8 8),(R (R Z7641 u28 28) u88 88),(R u65 Z63 65)⟩,⟨Z1343,(R Z5694 u107 107),Z1343,Z1343⟩,⟨(R u60 Z2245 60),Z6584,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7172 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z5208 u15 15),(R (R Z7712 u28 28) u116 116),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1497 93),(R (R Z5853 u48 48) u107 107),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),Z6772,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3719,Z7274,Z3719,Z3719⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5296 u15 15),(R Z7801 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1789,Z6136,Z1789,Z1789⟩,⟨Z2762,(R Z6863 u116 116),Z2762,Z2762⟩,⟨(R Z4214 u15 15),(R Z7372 u104 104),(R Z4214 u15 15),(R Z4214 u15 15)⟩⟩,⟨⟨Z1116,(R Z5551 u103 103),Z1116,Z1116⟩,⟨Z1978,Z6416,Z1978,Z1978⟩,⟨Z2946,(R Z7025 u116 116),Z2946,Z2946⟩,⟨(R Z4527 u32 32),(R Z7546 u116 116),(R Z4527 u32 32),(R Z4527 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4828 u8 8),(R (R Z7660 u88 88) u104 104),(R u1 Z104 1)⟩,⟨Z1375,(R (R Z5730 u32 32) u103 103),Z1375,Z1375⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6624 u104 104),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3390,Z7213,Z3390,Z3390⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5230 u15 15) u48 48),(R (R Z7732 u28 28) u64 64),(R Z352 u103 103)⟩,⟨Z1553,Z5990,Z1553,Z1553⟩,⟨(R u49 Z2525 49),(R Z6805 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3829,(R Z7291 u64 64),Z3829,Z3829⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5444,(R Z7819 u116 116),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1826,(R Z6186 u88 88),Z1826,Z1826⟩,⟨Z2781,(R Z6909 u104 104),Z2781,Z2781⟩,⟨(R Z4247 u15 15),(R Z7396 u64 64),(R Z4247 u15 15),(R Z4247 u15 15)⟩⟩,⟨⟨(R Z1145 u88 88),(R Z5573 u107 107),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2053 u8 8),(R Z6454 u88 88),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2998 u124 124),(R Z7067 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩,⟨(R Z4592 u103 103),(R Z7568 u88 88),(R Z4592 u103 103),(R Z4592 u103 103)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4849 u8 8) u32 32),(R Z7678 u88 88),(R (R Z188 u76 76) u84 84)⟩,⟨Z1400,Z5770,Z1400,Z1400⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3564,(R (R Z7237 u64 64) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z459,(R (R Z5252 u15 15) u107 107),(R Z7754 u116 116),Z459⟩,⟨(R (R Z1657 u80 80) u88 88),Z6030,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R Z6825 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3878,(R Z7331 u64 64),Z3878,Z3878⟩⟩,⟨⟨Z980,(R Z5481 u103 103),(R Z7845 u64 64),Z980⟩,⟨Z1859,(R Z6246 u88 88),Z1859,Z1859⟩,⟨(R Z2835 u127 127),(R Z6972 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨(R Z4378 u32 32),(R Z7505 u88 88),(R Z4378 u32 32),(R Z4378 u32 32)⟩⟩,⟨⟨Z1193,Z5618,Z1193,Z1193⟩,⟨Z2158,(R Z6488 u88 88),Z2158,Z2158⟩,⟨(R u60 Z3066 60),Z7103,(R u60 Z3066 60),(R u60 Z3066 60)⟩,⟨(R Z4644 u103 103),(R Z7597 u104 104),(R Z4644 u103 103),(R Z4644 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4770 u8 8) u15 15),Z7628,(R u65 Z28 65)⟩,⟨Z1304,(R Z5666 u107 107),Z1304,Z1304⟩,⟨Z2199,(R Z6548 u116 116),Z2199,Z2199⟩,⟨Z3208,(R (R Z7151 u64 64) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z277,(R (R Z4879 u8 8) u103 103),(R Z7700 u28 28),Z277⟩,⟨(R u93 Z1485 93),(R Z5821 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2473,Z6757,Z2473,Z2473⟩,⟨Z3677,Z7260,Z3677,Z3677⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R (R Z5279 u15 15) u107 107),(R Z7784 u116 116),(R (R Z563 u76 76) u107 107)⟩,⟨Z1756,Z6092,Z1756,Z1756⟩,⟨(R u113 Z2714 113),(R Z6848 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨(R Z4042 u8 8),(R Z7354 u104 104),(R Z4042 u8 8),(R Z4042 u8 8)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5534 u32 32) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,(R Z6380 u116 116),Z1956,Z1956⟩,⟨(R (R Z2888 u88 88) u116 116),Z6996,(R (R Z2888 u88 88) u116 116),(R (R Z2888 u88 88) u116 116)⟩,⟨(R Z4490 u107 107),(R Z7531 u104 104),(R Z4490 u107 107),(R Z4490 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4805 u8 8) u103 103),(R (R Z7646 u88 88) u116 116),(R u65 Z67 65)⟩,⟨Z1347,(R Z5710 u32 32),Z1347,Z1347⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6596,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z3316 u124 124),Z7181,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z328,(R Z5212 u15 15),(R Z7716 u28 28),Z328⟩,⟨(R u29 Z1505 29),Z5956,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),Z6776,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3737,(R Z7279 u116 116),Z3737,Z3737⟩⟩,⟨⟨Z767,(R (R Z5303 u15 15) u48 48),(R (R Z7806 u104 104) u116 116),Z767⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z6148 u116 116),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2769,(R Z6870 u116 116),Z2769,Z2769⟩,⟨(R Z4220 u15 15),(R Z7377 u116 116),(R Z4220 u15 15),(R Z4220 u15 15)⟩⟩,⟨⟨Z1120,Z5555,Z1120,Z1120⟩,⟨Z1987,Z6424,Z1987,Z1987⟩,⟨(R u60 Z2959 60),(R Z7030 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩,⟨(R (R Z4535 u32 32) u48 48),Z7550,(R (R Z4535 u32 32) u48 48),(R (R Z4535 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4832 u8 8) u107 107),(R (R Z7664 u88 88) u104 104),(R u65 Z118 65)⟩,⟨(R Z1384 u28 28),(R Z5736 u32 32),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2316 109),Z6636,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3454,Z7224,Z3454,Z3454⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5237 u15 15),Z7736,(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1580 93),(R Z5998 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R Z6810 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3859,(R Z7309 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z926,(R Z5454 u32 32),Z7828,Z926⟩,⟨Z1830,Z6200,Z1830,Z1830⟩,⟨Z2785,(R Z6924 u104 104),Z2785,Z2785⟩,⟨Z4322,Z7492,Z4322,Z4322⟩⟩,⟨⟨Z1154,Z5582,Z1154,Z1154⟩,⟨(R u45 Z2084 45),(R (R Z6462 u88 88) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3007 60),Z7085,(R u60 Z3007 60),(R u60 Z3007 60)⟩,⟨(R Z4604 u48 48),(R (R Z7572 u88 88) u116 116),(R Z4604 u48 48),(R Z4604 u48 48)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4853 u8 8) u32 32) u107 107),(R Z7682 u88 88),(R (R Z192 u76 76) u84 84)⟩,⟨Z1408,Z5784,Z1408,Z1408⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6696,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3574,(R Z7241 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z5258 u15 15) u32 32),(R (R Z7758 u64 64) u116 116),(R u14 Z478 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6048,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6830 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3883,(R Z7336 u88 88),Z3883,Z3883⟩⟩,⟨⟨(R Z985 u84 84),(R Z5486 u103 103),(R Z7851 u64 64),(R Z985 u84 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6284,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6976 u88 88) u116 116),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,⟨Z4395,(R Z7509 u88 88),Z4395,Z4395⟩⟩,⟨⟨(R Z1198 u88 88),(R (R Z5627 u48 48) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2165,(R Z6500 u28 28),Z2165,Z2165⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7113 u88 88),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨Z4666,Z7603,Z4666,Z4666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4687 u107 107),(R Z7608 u104 104),(R u1 Z8 1)⟩,⟨(R u20 Z1208 20),(R Z5639 u107 107),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2177,(R (R Z6512 u28 28) u116 116),Z2177,Z2177⟩,⟨Z3158,(R Z7121 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4862 u8 8) u107 107),(R Z7688 u28 28),(R u65 Z226 65)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5794 u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2360 109),(R Z6720 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3613,Z7248,Z3613,Z3613⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (R Z5263 u15 15) u32 32) u48 48),(R (R Z7770 u104 104) u116 116),(R (R Z508 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6060 u28 28),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6835 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R Z3990 u8 8),(R (R Z7342 u64 64) u88 88),(R Z3990 u8 8),(R Z3990 u8 8)⟩⟩,⟨⟨(R u20 Z993 20),(R Z5499 u48 48),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u109 Z1906 109),(R Z6356 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2846,(R (R Z6981 u64 64) u88 88),Z2846,Z2846⟩,⟨Z4415,(R Z7515 u28 28),Z4415,Z4415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4775 u8 8) u15 15),(R (R Z7634 u28 28) u88 88),(R u65 Z34 65)⟩,⟨(R Z1329 u28 28),(R Z5675 u48 48),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2211,Z6564,Z2211,Z2211⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7160 u116 116),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z292,(R Z4887 u8 8),(R (R Z7705 u28 28) u104 104),Z292⟩,⟨(R u93 Z1490 93),(R (R Z5830 u48 48) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6762,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3691,(R Z7267 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R (R (R Z5286 u15 15) u103 103) u107 107),(R Z7790 u64 64),(R u16 (R u12 Z572 12) 16)⟩,⟨Z1762,Z6118,Z1762,Z1762⟩,⟨Z2734,(R Z6855 u64 64),Z2734,Z2734⟩,⟨(R Z4202 u15 15),(R Z7362 u104 104),(R Z4202 u15 15),(R Z4202 u15 15)⟩⟩,⟨⟨Z1095,(R Z5540 u32 32),Z1095,Z1095⟩,⟨Z1969,Z6396,Z1969,Z1969⟩,⟨(R u49 Z2895 49),(R Z7009 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z4515 u32 32),Z7537,(R Z4515 u32 32),(R Z4515 u32 32)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4815 u8 8) u32 32),(R (R Z7652 u88 88) u104 104),Z87⟩,⟨Z1354,(R (R Z5717 u32 32) u103 103),Z1354,Z1354⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),(R Z6610 u104 104),(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3339,(R Z7187 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z340,(R Z5218 u15 15),(R (R Z7721 u28 28) u116 116),Z340⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5974,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2517 113),Z6797,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3763,Z7284,Z3763,Z3763⟩⟩,⟨⟨Z776,(R Z5423 u103 103),(R (R Z7811 u64 64) u104 104),Z776⟩,⟨Z1819,Z6160,Z1819,Z1819⟩,⟨Z2774,Z6876,Z2774,Z2774⟩,⟨(R (R Z4231 u15 15) u107 107),(R Z7383 u116 116),(R (R Z4231 u15 15) u107 107),(R (R Z4231 u15 15) u107 107)⟩⟩,⟨⟨Z1138,(R Z5562 u103 103),Z1138,Z1138⟩,⟨Z2003,Z6436,Z2003,Z2003⟩,⟨Z2990,(R Z7052 u64 64),Z2990,Z2990⟩,⟨(R Z4547 u32 32),(R Z7555 u116 116),(R Z4547 u32 32),(R Z4547 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4839 u8 8),(R Z7669 u88 88),(R u65 Z129 65)⟩,⟨Z1390,(R (R Z5745 u32 32) u48 48),Z1390,Z1390⟩,⟨(R u109 Z2321 109),(R Z6656 u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3501,(R (R Z7230 u88 88) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z434 65),(R Z5243 u15 15),(R (R Z7742 u104 104) u116 116),(R u65 Z434 65)⟩,⟨(R u93 Z1593 93),Z6010,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),(R Z6817 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3866,Z7316,Z3866,Z3866⟩⟩,⟨⟨(R Z932 u84 84),Z5464,(R Z7835 u116 116),(R Z932 u84 84)⟩,⟨Z1835,Z6216,Z1835,Z1835⟩,⟨Z2797,Z6949,Z2797,Z2797⟩,⟨Z4344,Z7498,Z4344,Z4344⟩⟩,⟨⟨Z1170,(R (R Z5603 u32 32) u48 48),Z1170,Z1170⟩,⟨(R Z2133 u107 107),(R (R Z6472 u88 88) u116 116),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7091,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩,⟨(R Z4624 u103 103),(R (R Z7577 u64 64) u88 88),(R Z4624 u103 103),(R Z4624 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4702 u48 48),Z7614,(R u65 Z21 65)⟩,⟨Z1278,(R Z5653 u32 32),Z1278,Z1278⟩,⟨Z2184,(R Z6528 u28 28),Z2184,Z2184⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7127 u28 28) u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4868 u8 8) u103 103),(R Z7692 u28 28),(R u65 Z239 65)⟩,⟨(R u29 Z1469 29),(R (R Z5802 u48 48) u107 107),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,Z6748,Z2382,Z2382⟩,⟨Z3635,Z7252,Z3635,Z3635⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5269 u15 15) u103 103),(R Z7774 u104 104),(R u12 Z522 12)⟩,⟨Z1749,(R Z6070 u104 104),Z1749,Z1749⟩,⟨(R u60 (R u20 Z2637 20) 60),Z6839,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩,⟨(R (R Z4007 u8 8) u32 32),(R Z7346 u28 28),(R (R Z4007 u8 8) u32 32),(R (R Z4007 u8 8) u32 32)⟩⟩,⟨⟨(R u20 Z1001 20),(R Z5516 u48 48),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1936,Z6366,Z1936,Z1936⟩,⟨Z2853,(R (R Z6986 u28 28) u116 116),Z2853,Z2853⟩,⟨Z4442,(R (R Z7521 u28 28) u64 64),Z4442,Z4442⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4779 u8 8) u15 15) u48 48),(R (R Z7638 u28 28) u88 88),(R u1 Z44 1)⟩,⟨Z1336,(R Z5685 u103 103),Z1336,Z1336⟩,⟨Z2215,(R Z6578 u116 116),Z2215,Z2215⟩,⟨Z3306,(R Z7166 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4894 u8 8) u48 48),(R (R Z7709 u28 28) u104 104),(R Z298 u78 78)⟩,⟨(R u93 Z1494 93),(R Z5843 u48 48),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),(R Z6768 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3715,(R (R Z7271 u64 64) u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R (R Z5292 u15 15) u107 107),(R (R Z7797 u104 104) u116 116),(R u16 (R u12 Z583 12) 16)⟩,⟨Z1786,(R Z6128 u28 28),Z1786,Z1786⟩,⟨Z2750,(R Z6859 u104 104),Z2750,Z2750⟩,⟨(R (R Z4210 u15 15) u32 32),(R Z7369 u64 64),(R (R Z4210 u15 15) u32 32),(R (R Z4210 u15 15) u32 32)⟩⟩,⟨⟨Z1109,(R Z5546 u48 48),Z1109,Z1109⟩,⟨(R Z1974 u104 104),(R Z6408 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2933 113),Z7017,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R (R Z4523 u32 32) u103 103),(R Z7542 u104 104),(R (R Z4523 u32 32) u103 103),(R (R Z4523 u32 32) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4821 u8 8) u48 48),(R Z7656 u88 88),(R u1 Z100 1)⟩,⟨Z1358,(R (R (R Z5726 u32 32) u103 103) u107 107),Z1358,Z1358⟩,⟨(R u45 Z2299 45),(R Z6618 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,(R Z7207 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z5227 u15 15) u103 103),(R Z7728 u28 28),(R Z349 u103 103)⟩,⟨(R u93 Z1531 93),(R Z5982 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z6802,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3816,Z7288,Z3816,Z3816⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5438 u48 48),(R (R Z7816 u64 64) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1823,Z6178,Z1823,Z1823⟩,⟨Z2778,(R Z6906 u28 28),Z2778,Z2778⟩,⟨(R Z4239 u15 15),Z7390,(R Z4239 u15 15),(R Z4239 u15 15)⟩⟩,⟨⟨(R Z1142 u88 88),Z5568,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2042,(R Z6448 u64 64),Z2042,Z2042⟩,⟨(R Z2994 u124 124),(R Z7057 u28 28),(R Z2994 u124 124),(R Z2994 u124 124)⟩,⟨Z4576,(R Z7565 u64 64),Z4576,Z4576⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4843 u8 8) u107 107),(R (R Z7675 u88 88) u116 116),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1394,(R (R Z5763 u48 48) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2325 109),(R Z6666 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3540,(R Z7234 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z447 65),(R Z5249 u15 15),(R (R Z7747 u64 64) u104 104),(R u65 Z447 65)⟩,⟨(R Z1654 u88 88),Z6020,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),(R Z6822 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3875,(R Z7326 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u20 Z941 20),(R Z5475 u107 107),(R (R Z7839 u64 64) u116 116),(R u20 Z941 20)⟩,⟨Z1846,Z6224,Z1846,Z1846⟩,⟨Z2817,(R Z6958 u64 64),Z2817,Z2817⟩,⟨Z4364,(R Z7502 u88 88),Z4364,Z4364⟩⟩,⟨⟨Z1190,Z5610,Z1190,Z1190⟩,⟨Z2152,(R Z6482 u88 88),Z2152,Z2152⟩,⟨(R u60 Z3054 60),(R Z7095 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩,⟨(R Z4634 u103 103),(R Z7586 u28 28),(R Z4634 u103 103),(R Z4634 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4715,(R Z7621 u116 116),(R u65 Z25 65)⟩,⟨(R u93 Z1292 93),(R Z5661 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2188,(R Z6540 u104 104),Z2188,Z2188⟩,⟨Z3199,(R Z7139 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u14 Z267 14),(R Z4874 u8 8),(R (R Z7697 u28 28) u104 104),(R u14 Z267 14)⟩,⟨(R u29 Z1477 29),Z5812,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2412 109),(R Z6753 u28 28),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3645,(R Z7257 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),(R Z5273 u15 15),Z7780,(R (R Z560 u76 76) u107 107)⟩,⟨Z1753,Z6082,Z1753,Z1753⟩,⟨(R u49 Z2682 49),Z6843,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨(R Z4023 u8 8),(R Z7351 u28 28),(R Z4023 u8 8),(R Z4023 u8 8)⟩⟩,⟨⟨Z1042,(R Z5527 u48 48),Z1042,Z1042⟩,⟨Z1945,Z6374,Z1945,Z1945⟩,⟨(R Z2862 u64 64),(R (R Z6991 u28 28) u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩,⟨(R Z4452 u48 48),(R Z7525 u116 116),(R Z4452 u48 48),(R Z4452 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4801 u8 8),(R (R (R Z7642 u28 28) u64 64) u88 88),(R u65 Z64 65)⟩,⟨Z1344,(R Z5698 u48 48),Z1344,Z1344⟩,⟨(R u12 Z2246 12),Z6586,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7176 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R Z5209 u15 15),(R Z7713 u28 28),(R (R Z322 u8 8) u15 15)⟩,⟨(R u93 Z1498 93),(R (R Z5855 u48 48) u107 107),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2509 113),(R Z6773 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3722,Z7275,Z3722,Z3722⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5298 u15 15) u48 48) u107 107),(R (R Z7803 u104 104) u116 116),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1791,(R Z6138 u104 104),Z1791,Z1791⟩,⟨Z2763,Z6864,Z2763,Z2763⟩,⟨(R Z4215 u15 15),(R Z7374 u104 104),(R Z4215 u15 15),(R Z4215 u15 15)⟩⟩,⟨⟨Z1117,Z5552,Z1117,Z1117⟩,⟨Z1983,(R Z6418 u104 104),Z1983,Z1983⟩,⟨(R u60 Z2947 60),(R (R Z7026 u64 64) u116 116),(R u60 Z2947 60),(R u60 Z2947 60)⟩,⟨(R Z4528 u32 32),Z7547,(R Z4528 u32 32),(R Z4528 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4829 u8 8),(R (R (R Z7661 u88 88) u104 104) u116 116),(R u65 Z115 65)⟩,⟨Z1380,(R (R Z5732 u32 32) u107 107),Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R Z6630 u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R Z7219 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z380,(R Z5231 u15 15),(R Z7733 u104 104),Z380⟩,⟨(R u29 Z1564 29),Z5992,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),(R Z6806 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3830,(R Z7292 u64 64),Z3830,Z3830⟩⟩,⟨⟨Z883,(R Z5448 u107 107),(R Z7821 u116 116),Z883⟩,⟨Z1827,(R Z6188 u88 88),Z1827,Z1827⟩,⟨Z2782,(R Z6916 u64 64),Z2782,Z2782⟩,⟨Z4314,(R Z7397 u64 64),Z4314,Z4314⟩⟩,⟨⟨Z1146,(R Z5575 u107 107),Z1146,Z1146⟩,⟨(R (R Z2055 u8 8) u48 48),(R Z6456 u88 88),(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨Z2999,Z7082,Z2999,Z2999⟩,⟨Z4595,(R Z7569 u88 88),Z4595,Z4595⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4850 u8 8) u32 32),(R Z7679 u88 88),(R Z189 u76 76)⟩,⟨Z1403,(R (R Z5774 u48 48) u107 107),Z1403,Z1403⟩,⟨(R u45 Z2335 45),Z6676,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3566,(R Z7238 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z5253 u15 15) u48 48),(R Z7755 u116 116),(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6032,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R Z6826 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3880,(R (R Z7332 u28 28) u88 88),Z3880,Z3880⟩⟩,⟨⟨Z981,(R (R Z5482 u103 103) u107 107),Z7846,Z981⟩,⟨(R (R Z1865 u104 104) u116 116),Z6260,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2836 u103 103),(R Z6973 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨(R Z4379 u32 32),(R (R Z7506 u88 88) u116 116),(R Z4379 u32 32),(R Z4379 u32 32)⟩⟩,⟨⟨(R Z1195 u88 88),(R Z5620 u48 48),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2159,(R (R Z6492 u64 64) u88 88),Z2159,Z2159⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7106 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,⟨(R Z4651 u107 107),Z7598,(R Z4651 u107 107),(R Z4651 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4771 u8 8) u15 15),(R Z7629 u64 64),(R u65 Z29 65)⟩,⟨Z1307,(R Z5667 u48 48),Z1307,Z1307⟩,⟨Z2203,Z6550,Z2203,Z2203⟩,⟨Z3209,(R Z7152 u116 116),Z3209,Z3209⟩⟩,⟨⟨Z283,(R (R Z4881 u8 8) u103 103),(R Z7701 u28 28),Z283⟩,⟨(R u93 Z1486 93),(R (R (R Z5823 u48 48) u103 103) u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u104 104),(R Z6758 u116 116),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3680,Z7263,Z3680,Z3680⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z5280 u15 15) u48 48),(R Z7785 u116 116),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1758,Z6096,Z1758,Z1758⟩,⟨(R u113 Z2719 113),Z6849,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R Z4043 u8 8),(R Z7356 u116 116),(R Z4043 u8 8),(R Z4043 u8 8)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5535 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z6382,Z1957,Z1957⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),Z6999,(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩,⟨(R Z4492 u107 107),Z7532,(R Z4492 u107 107),(R Z4492 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4807 u8 8) u107 107),(R Z7647 u88 88),(R u65 Z68 65)⟩,⟨Z1348,(R (R Z5711 u32 32) u107 107),Z1348,Z1348⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6598 u64 64),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3317,Z7183,Z3317,Z3317⟩⟩,⟨⟨Z329,(R Z5213 u15 15),(R (R Z7717 u28 28) u64 64),Z329⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5958,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2513 113),Z6777,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3738,(R Z7280 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5305 u15 15) u48 48),(R (R (R Z7807 u64 64) u104 104) u116 116),(R Z771 u80 80)⟩,⟨(R Z1814 u103 103),Z6150,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2770,(R Z6871 u116 116),Z2770,Z2770⟩,⟨(R (R Z4223 u15 15) u103 103),Z7378,(R (R Z4223 u15 15) u103 103),(R (R Z4223 u15 15) u103 103)⟩⟩,⟨⟨Z1121,Z5557,Z1121,Z1121⟩,⟨Z1996,(R Z6426 u116 116),Z1996,Z1996⟩,⟨(R u60 Z2962 60),(R Z7033 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩,⟨(R (R Z4536 u32 32) u48 48),(R Z7551 u64 64),(R (R Z4536 u32 32) u48 48),(R (R Z4536 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4833 u8 8) u48 48),(R (R Z7665 u88 88) u104 104),(R u65 Z125 65)⟩,⟨(R Z1385 u28 28),(R (R (R Z5738 u32 32) u48 48) u107 107),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2317 109),Z6640,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3456,Z7225,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5239 u15 15) u103 103),Z7738,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1581 93),(R Z6000 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),Z6811,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3860,Z7311,Z3860,Z3860⟩⟩,⟨⟨Z927,(R Z5455 u32 32),(R Z7829 u64 64),Z927⟩,⟨Z1831,(R Z6202 u104 104),Z1831,Z1831⟩,⟨Z2786,Z6930,Z2786,Z2786⟩,⟨(R Z4326 u32 32),(R Z7493 u104 104),(R Z4326 u32 32),(R Z4326 u32 32)⟩⟩,⟨⟨Z1155,(R Z5593 u48 48),Z1155,Z1155⟩,⟨(R u45 Z2096 45),(R (R Z6464 u88 88) u104 104),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u60 Z3009 60),Z7086,(R u60 Z3009 60),(R u60 Z3009 60)⟩,⟨Z4608,(R Z7573 u88 88),Z4608,Z4608⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4854 u8 8) u32 32) u48 48),(R Z7683 u88 88),(R (R Z193 u76 76) u84 84)⟩,⟨Z1409,(R Z5789 u103 103),Z1409,Z1409⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6704,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3575,(R (R Z7242 u28 28) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z495,(R (R Z5259 u15 15) u32 32),Z7760,Z495⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6050,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z6831 u28 28) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3884,(R (R Z7337 u88 88) u116 116),Z3884,Z3884⟩⟩,⟨⟨(R Z986 u84 84),Z5490,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6288,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2840,(R Z6977 u88 88),Z2840,Z2840⟩,⟨(R Z4399 u107 107),(R Z7510 u88 88),(R Z4399 u107 107),(R Z4399 u107 107)⟩⟩,⟨⟨(R Z1199 u88 88),(R Z5628 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2166,(R (R Z6502 u28 28) u104 104),Z2166,Z2166⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7114 u88 88),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨Z4667,(R Z7604 u64 64),Z4667,Z4667⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4694 u48 48),(R Z7610 u104 104),(R u1 Z18 1)⟩,⟨(R u20 Z1214 20),(R Z5643 u48 48),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2178,(R Z6516 u28 28),Z2178,Z2178⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7123 u28 28),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4863 u8 8) u48 48),(R (R Z7689 u28 28) u104 104),(R u65 Z227 65)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5796 u107 107),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2361 109),Z6722,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3620,(R Z7249 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z5264 u15 15) u32 32),(R Z7771 u104 104),(R Z509 u76 76)⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨(R u113 Z2616 113),(R Z6836 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R Z3994 u8 8),(R Z7343 u28 28),(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩,⟨⟨(R u20 Z995 20),(R Z5501 u48 48),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1920 u103 103),(R Z6358 u28 28),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2847,(R Z6982 u28 28),Z2847,Z2847⟩,⟨Z4416,(R (R Z7516 u28 28) u116 116),Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4776 u8 8) u15 15) u103 103),(R (R (R Z7635 u28 28) u88 88) u104 104),(R u1 Z36 1)⟩,⟨(R Z1330 u28 28),(R (R Z5681 u103 103) u107 107),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2212,(R Z6570 u104 104),Z2212,Z2212⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7162 u64 64) u116 116),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4889 u8 8) u48 48) u107 107),(R (R (R Z7706 u28 28) u104 104) u116 116),(R Z294 u78 78)⟩,⟨(R u93 Z1491 93),(R Z5833 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6763 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3707,(R Z7268 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u12 Z574 12),(R (R (R Z5287 u15 15) u48 48) u103 103),(R Z7793 u64 64),(R u12 Z574 12)⟩,⟨Z1763,Z6120,Z1763,Z1763⟩,⟨Z2742,(R Z6856 u104 104),Z2742,Z2742⟩,⟨(R Z4203 u15 15),(R Z7364 u116 116),(R Z4203 u15 15),(R Z4203 u15 15)⟩⟩,⟨⟨Z1096,Z5542,Z1096,Z1096⟩,⟨(R Z1971 u104 104),(R Z6400 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2921 113),(R (R Z7010 u104 104) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z4516 u32 32),(R Z7538 u64 64),(R Z4516 u32 32),(R Z4516 u32 32)⟩⟩⟩,⟨⟨⟨Z88,(R Z4816 u8 8),(R Z7653 u88 88),Z88⟩,⟨Z1355,(R (R Z5720 u32 32) u48 48),Z1355,Z1355⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6612 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3341,(R Z7203 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z343,(R Z5220 u15 15),(R (R (R Z7722 u28 28) u64 64) u116 116),Z343⟩,⟨(R u93 Z1527 93),Z5976,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),(R Z6798 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3767,Z7285,Z3767,Z3767⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5424,(R Z7812 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1820,Z6164,Z1820,Z1820⟩,⟨Z2775,(R Z6877 u64 64),Z2775,Z2775⟩,⟨(R (R Z4232 u15 15) u107 107),(R Z7384 u116 116),(R (R Z4232 u15 15) u107 107),(R (R Z4232 u15 15) u107 107)⟩⟩,⟨⟨Z1139,(R Z5564 u103 103),Z1139,Z1139⟩,⟨Z2031,Z6438,Z2031,Z2031⟩,⟨Z2991,Z7054,Z2991,Z2991⟩,⟨Z4556,(R (R Z7556 u64 64) u116 116),Z4556,Z4556⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4840 u8 8),(R Z7671 u88 88),(R u65 Z130 65)⟩,⟨Z1391,(R Z5753 u103 103),Z1391,Z1391⟩,⟨(R u109 Z2322 109),(R Z6658 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3528,(R Z7231 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z440 65),(R Z5245 u15 15),(R Z7743 u104 104),(R u65 Z440 65)⟩,⟨Z1639,Z6012,Z1639,Z1639⟩,⟨(R u113 Z2558 113),(R (R Z6818 u28 28) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3868,Z7318,Z3868,Z3868⟩⟩,⟨⟨(R Z933 u84 84),(R Z5468 u48 48),(R (R Z7836 u64 64) u116 116),(R Z933 u84 84)⟩,⟨Z1836,Z6218,Z1836,Z1836⟩,⟨(R u63 Z2804 63),Z6950,(R u63 Z2804 63),(R u63 Z2804 63)⟩,⟨(R Z4352 u48 48),Z7499,(R Z4352 u48 48),(R Z4352 u48 48)⟩⟩,⟨⟨Z1172,(R Z5604 u32 32),Z1172,Z1172⟩,⟨Z2136,(R Z6474 u88 88),Z2136,Z2136⟩,⟨(R (R Z3049 u107 107) u124 124),Z7092,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩,⟨(R (R Z4627 u103 103) u107 107),(R (R Z7580 u28 28) u104 104),(R (R Z4627 u103 103) u107 107),(R (R Z4627 u103 103) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4703 u48 48),(R Z7618 u116 116),(R u65 Z22 65)⟩,⟨(R u93 Z1281 93),(R (R Z5657 u32 32) u107 107),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2185,Z6534,Z2185,Z2185⟩,⟨(R Z3183 u61 61),(R Z7136 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z244,(R Z4869 u8 8),(R Z7694 u28 28),Z244⟩,⟨(R u29 Z1470 29),(R Z5803 u107 107),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2393 45),Z6750,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3639,Z7254,Z3639,Z3639⟩⟩,⟨⟨Z550,(R Z5270 u15 15),(R (R Z7775 u64 64) u104 104),Z550⟩,⟨Z1750,Z6076,Z1750,Z1750⟩,⟨(R u60 Z2645 60),(R Z6840 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨(R (R Z4008 u8 8) u32 32),(R (R Z7347 u28 28) u116 116),(R (R Z4008 u8 8) u32 32),(R (R Z4008 u8 8) u32 32)⟩⟩,⟨⟨(R u20 Z1002 20),(R Z5521 u32 32),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1937,Z6368,Z1937,Z1937⟩,⟨Z2856,(R Z6987 u28 28),Z2856,Z2856⟩,⟨(R Z4449 u48 48),Z7522,(R Z4449 u48 48),(R Z4449 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4780 u8 8) u15 15),(R (R Z7639 u28 28) u88 88),(R u1 Z45 1)⟩,⟨Z1337,Z5689,Z1337,Z1337⟩,⟨Z2242,(R Z6580 u116 116),Z2242,Z2242⟩,⟨Z3310,Z7168,Z3310,Z3310⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4896 u8 8) u48 48),(R (R Z7710 u28 28) u104 104),(R Z299 u78 78)⟩,⟨(R u93 Z1495 93),(R Z5845 u48 48),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),Z6769,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3716,(R Z7272 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R Z5293 u15 15) u48 48),(R Z7798 u104 104),(R (R u12 Z589 12) u28 28)⟩,⟨Z1787,Z6130,Z1787,Z1787⟩,⟨Z2754,(R Z6861 u104 104),Z2754,Z2754⟩,⟨(R (R Z4211 u15 15) u32 32),(R Z7370 u104 104),(R (R Z4211 u15 15) u32 32),(R (R Z4211 u15 15) u32 32)⟩⟩,⟨⟨Z1111,Z5547,Z1111,Z1111⟩,⟨Z1975,Z6410,Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R Z7022 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R (R Z4524 u32 32) u103 103),(R Z7543 u104 104),(R (R Z4524 u32 32) u103 103),(R (R Z4524 u32 32) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4822 u8 8),(R Z7658 u88 88),(R u1 Z101 1)⟩,⟨Z1359,(R (R (R Z5727 u32 32) u48 48) u103 103),Z1359,Z1359⟩,⟨(R u45 Z2302 45),(R Z6620 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3384,(R Z7209 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z350 u103 103),(R Z5228 u15 15),(R (R Z7729 u28 28) u64 64),(R Z350 u103 103)⟩,⟨(R u93 Z1533 93),(R Z5984 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),Z6803,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3825,(R Z7289 u64 64),Z3825,Z3825⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5439,(R (R Z7817 u64 64) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,Z6182,Z1824,Z1824⟩,⟨Z2779,Z6907,Z2779,Z2779⟩,⟨(R Z4240 u15 15),Z7393,(R Z4240 u15 15),(R Z4240 u15 15)⟩⟩,⟨⟨(R Z1143 u88 88),Z5570,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2051 u48 48),(R (R Z6450 u28 28) u88 88),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z2995 u124 124),Z7064,(R Z2995 u124 124),(R Z2995 u124 124)⟩,⟨Z4584,(R Z7566 u64 64),Z4584,Z4584⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4844 u8 8) u48 48),(R (R Z7676 u88 88) u116 116),Z174⟩,⟨Z1395,(R Z5764 u103 103),Z1395,Z1395⟩,⟨(R u109 Z2326 109),(R Z6668 u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3561,(R Z7235 u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5250 u15 15) u103 103),(R Z7748 u116 116),(R u65 Z452 65)⟩,⟨(R Z1655 u80 80),Z6024,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),(R (R Z6823 u88 88) u116 116),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3876,Z7328,Z3876,Z3876⟩⟩,⟨⟨Z962,(R Z5476 u48 48),(R (R Z7842 u64 64) u116 116),Z962⟩,⟨Z1848,Z6238,Z1848,Z1848⟩,⟨Z2820,(R Z6965 u116 116),Z2820,Z2820⟩,⟨Z4370,(R Z7503 u88 88),Z4370,Z4370⟩⟩,⟨⟨Z1191,(R Z5612 u48 48),Z1191,Z1191⟩,⟨Z2156,(R Z6484 u88 88),Z2156,Z2156⟩,⟨(R u60 Z3055 60),Z7098,(R u60 Z3055 60),(R u60 Z3055 60)⟩,⟨(R Z4636 u103 103),(R (R Z7587 u28 28) u64 64),(R Z4636 u103 103),(R Z4636 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4716,(R (R Z7622 u64 64) u116 116),(R u65 Z26 65)⟩,⟨(R u93 Z1293 93),Z5663,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z6544,Z2197,Z2197⟩,⟨Z3206,(R Z7145 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4877 u8 8) u103 103) u107 107),(R Z7698 u28 28),(R Z270 u8 8)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5817 u103 103) u107 107),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R (R Z2433 u103 103) u107 107) u127 127),Z6755,(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨Z3672,Z7258,Z3672,Z3672⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R Z5275 u15 15),(R Z7782 u116 116),(R (R Z561 u76 76) u107 107)⟩,⟨Z1754,Z6084,Z1754,Z1754⟩,⟨(R u113 Z2708 113),Z6846,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R (R Z4027 u8 8) u107 107),(R (R Z7352 u28 28) u64 64),(R (R Z4027 u8 8) u107 107),(R (R Z4027 u8 8) u107 107)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5532 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1948,Z6376,Z1948,Z1948⟩,⟨(R Z2865 u64 64),Z6994,(R Z2865 u64 64),(R Z2865 u64 64)⟩,⟨Z4454,Z7529,Z4454,Z4454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4802 u8 8) u32 32),(R Z7643 u88 88),(R u65 Z65 65)⟩,⟨Z1345,(R Z5700 u48 48),Z1345,Z1345⟩,⟨(R u60 Z2250 60),Z6588,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3314 u127 127),(R Z7177 u28 28),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z323 u8 8),(R Z5210 u15 15),(R Z7714 u28 28),(R Z323 u8 8)⟩,⟨(R u93 Z1499 93),(R Z5864 u48 48),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),Z6774,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3733,(R Z7277 u64 64),Z3733,Z3733⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z5299 u15 15) u107 107),(R (R Z7804 u104 104) u116 116),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1801,(R Z6140 u104 104),Z1801,Z1801⟩,⟨Z2764,Z6865,Z2764,Z2764⟩,⟨(R Z4216 u15 15),(R Z7375 u104 104),(R Z4216 u15 15),(R Z4216 u15 15)⟩⟩,⟨⟨Z1118,(R Z5553 u107 107),Z1118,Z1118⟩,⟨Z1984,(R Z6420 u104 104),Z1984,Z1984⟩,⟨(R u60 Z2957 60),Z7028,(R u60 Z2957 60),(R u60 Z2957 60)⟩,⟨(R (R Z4531 u32 32) u107 107),Z7548,(R (R Z4531 u32 32) u107 107),(R (R Z4531 u32 32) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4830 u8 8) u103 103),(R (R Z7662 u88 88) u104 104),(R u65 Z116 65)⟩,⟨(R Z1382 u28 28),(R (R Z5733 u32 32) u48 48),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2314 109),(R Z6632 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3451,(R Z7221 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5235 u15 15),Z7734,(R (R Z400 u80 80) u88 88)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5994,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2528 49),(R Z6807 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3854,Z7307,Z3854,Z3854⟩⟩,⟨⟨(R u20 Z894 20),(R Z5449 u48 48),Z7823,(R u20 Z894 20)⟩,⟨Z1828,Z6194,Z1828,Z1828⟩,⟨Z2783,Z6922,Z2783,Z2783⟩,⟨Z4316,(R Z7489 u88 88),Z4316,Z4316⟩⟩,⟨⟨(R Z1147 u88 88),(R Z5577 u48 48),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2056 u8 8) u48 48),(R Z6458 u88 88),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7083 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩,⟨Z4596,(R (R Z7570 u88 88) u104 104),Z4596,Z4596⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4851 u8 8) u32 32) u103 103),(R Z7680 u88 88),(R Z190 u84 84)⟩,⟨Z1406,(R Z5775 u107 107),Z1406,Z1406⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6680,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3570,(R Z7239 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z5254 u15 15),(R Z7756 u116 116),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6036,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3881,(R Z7334 u88 88),Z3881,Z3881⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5483 u48 48) u103 103),(R Z7847 u64 64),(R Z983 u84 84)⟩,⟨(R Z1866 u104 104),(R Z6270 u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6974 u88 88) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,⟨Z4388,(R Z7507 u88 88),Z4388,Z4388⟩⟩,⟨⟨(R Z1196 u88 88),Z5621,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2162,(R Z6494 u28 28),Z2162,Z2162⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7107 u28 28) u88 88),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨(R Z4656 u48 48),(R Z7599 u116 116),(R Z4656 u48 48),(R Z4656 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4772 u8 8) u15 15),(R Z7631 u64 64),(R u65 Z30 65)⟩,⟨Z1315,Z5668,Z1315,Z1315⟩,⟨Z2204,Z6554,Z2204,Z2204⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7154,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z285,(R (R Z4883 u8 8) u107 107),(R Z7702 u28 28),Z285⟩,⟨(R u93 Z1487 93),(R (R Z5824 u103 103) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6759,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3684,(R Z7264 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u12 Z567 12),(R Z5281 u15 15),(R (R Z7786 u64 64) u116 116),(R u12 Z567 12)⟩,⟨Z1759,(R Z6100 u64 64),Z1759,Z1759⟩,⟨(R u113 Z2720 113),(R Z6850 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R Z4194 u15 15),Z7357,(R Z4194 u15 15),(R Z4194 u15 15)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5536 u32 32) u107 107),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,Z6384,Z1960,Z1960⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7000 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,⟨(R Z4495 u48 48),(R Z7533 u116 116),(R Z4495 u48 48),(R Z4495 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4808 u8 8) u48 48),(R Z7648 u88 88),(R u65 Z69 65)⟩,⟨Z1349,(R (R Z5712 u32 32) u48 48),Z1349,Z1349⟩,⟨Z2279,(R Z6600 u64 64),Z2279,Z2279⟩,⟨Z3333,Z7184,Z3333,Z3333⟩⟩,⟨⟨Z331,(R (R Z5214 u15 15) u103 103),(R (R Z7718 u28 28) u116 116),Z331⟩,⟨(R u29 Z1507 29),Z5960,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),(R Z6778 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3739,(R Z7281 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R Z772 u80 80),(R Z5308 u15 15),(R Z7808 u104 104),(R Z772 u80 80)⟩,⟨(R Z1815 u107 107),Z6154,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2771,(R Z6872 u116 116),Z2771,Z2771⟩,⟨(R (R Z4224 u15 15) u103 103),Z7379,(R (R Z4224 u15 15) u103 103),(R (R Z4224 u15 15) u103 103)⟩⟩,⟨⟨Z1127,(R Z5559 u103 103),Z1127,Z1127⟩,⟨Z1998,(R Z6428 u116 116),Z1998,Z1998⟩,⟨Z2965,(R Z7036 u64 64),Z2965,Z2965⟩,⟨(R Z4538 u32 32),(R Z7552 u116 116),(R Z4538 u32 32),(R Z4538 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4834 u8 8),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z1386,(R (R Z5739 u32 32) u107 107),Z1386,Z1386⟩,⟨(R u109 Z2318 109),Z6644,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3458,(R (R Z7227 u28 28) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z5240 u15 15),Z7739,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1582 93),Z6004,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),(R Z6812 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3861,(R Z7312 u104 104),Z3861,Z3861⟩⟩,⟨⟨Z929,(R (R Z5456 u32 32) u103 103),(R Z7832 u64 64),Z929⟩,⟨Z1832,(R Z6210 u116 116),Z1832,Z1832⟩,⟨Z2787,(R Z6931 u64 64),Z2787,Z2787⟩,⟨Z4334,Z7494,Z4334,Z4334⟩⟩,⟨⟨Z1158,Z5594,Z1158,Z1158⟩,⟨(R u109 Z2115 109),(R Z6466 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z3018 63),(R Z7087 u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩,⟨Z4615,(R Z7574 u88 88),Z4615,Z4615⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4855 u8 8) u32 32),(R (R Z7684 u64 64) u88 88),Z194⟩,⟨Z1412,(R (R Z5790 u103 103) u107 107),Z1412,Z1412⟩,⟨(R u109 Z2356 109),(R Z6708 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3589,(R Z7243 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z505,(R (R (R Z5260 u15 15) u32 32) u103 103),Z7761,Z505⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6052,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6832 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3885,(R Z7338 u88 88),Z3885,Z3885⟩⟩,⟨⟨Z988,(R (R Z5494 u48 48) u107 107),Z988,Z988⟩,⟨Z1871,Z6350,Z1871,Z1871⟩,⟨Z2841,(R Z6978 u88 88),Z2841,Z2841⟩,⟨(R Z4402 u48 48),(R (R Z7511 u64 64) u88 88),(R Z4402 u48 48),(R Z4402 u48 48)⟩⟩,⟨⟨Z1200,(R Z5633 u48 48),Z1200,Z1200⟩,⟨Z2174,(R (R Z6504 u28 28) u104 104),Z2174,Z2174⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7117 u64 64) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,⟨Z4668,(R Z7605 u104 104),Z4668,Z4668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31983 ok31983)
