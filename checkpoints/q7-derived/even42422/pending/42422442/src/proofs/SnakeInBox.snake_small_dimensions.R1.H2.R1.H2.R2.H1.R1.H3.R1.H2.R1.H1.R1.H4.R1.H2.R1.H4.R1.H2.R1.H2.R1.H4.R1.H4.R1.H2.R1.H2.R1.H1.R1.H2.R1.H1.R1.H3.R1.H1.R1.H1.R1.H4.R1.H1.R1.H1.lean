import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s15628 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 101166210285606) (lf 90119) (lf 90119)) (lf 105015777091735) (lf 15906709733) (lf 1425454)) (node (lf 918813498284261508) (lf 4362592287) (lf 7584210991) (lf 116561923440716)) (node (lf 819742003734659206) (lf 13758980235) (lf 7852466233) (lf 2097307)) (node (lf 11068532865973856059404) (lf 5973401685) (lf 3162439) (lf 118756785979406))) (node (node (node (lf 10000343173) (lf 134152767569976) (lf 10000343173) (lf 10000343173)) (lf 1515577) (lf 16577798375) (lf 138549069316126)) (node (lf 96217938911371) (lf 11806208975238779568160) (lf 141303419363561) (lf 738675560167014408)) (node (lf 999886538786652302) (lf 1062970472097464460) (lf 9445872513899808129212) (lf 747672307484590088)) (node (lf 131403384971431) (lf 1827019) (lf 3514795) (lf 118757322850326))) (node (node (node (lf 10134560903) (lf 134155988795496) (lf 10134560903) (lf 10134560903)) (lf 11584834534455200006170) (lf 15906726091) (lf 112162400469046)) (node (lf 2214731789) (lf 13758931077) (lf 139104664576181) (lf 1071941932995690510)) (node (lf 125356406513796) (lf 16309199059) (lf 3547567) (lf 129751499767816)) (node (lf 12282388627) (lf 15101305037) (lf 3383707) (lf 15570108448))) (node (node (node (lf 9597722763) (lf 9076843020541638803512) (lf 9597722763) (lf 9597722763)) (lf 4362575925) (lf 132507057823917) (lf 116558836432926)) (node (lf 1220629) (lf 13356277897) (lf 135805995245751) (lf 16845832248)) (node (lf 7046750217) (lf 65426915254343) (lf 3457325) (lf 130851279847436)) (node (lf 134702591025317) (lf 140752589668572) (lf 112159850332176) (lf 108862657576996)))) (node (node (node (node (lf 1204357) (lf 127554489745446) (lf 1204357) (lf 1204357)) (lf 135802102669463) (lf 16443613413) (lf 1671244)) (node (lf 1171471) (lf 516151) (lf 131957436268774) (lf 123159664394326)) (node (lf 963870386419851398) (lf 5167947789) (lf 1693418338057388088) (lf 1071965573368102982)) (node (lf 103915460010125) (lf 123709622509781) (lf 3359063) (lf 7969885230639977381902))) (node (node (node (lf 11074117765) (lf 118760544075846) (lf 11074117765) (lf 11074117765)) (lf 466999) (lf 16040911047) (lf 112161729380396)) (node (lf 783705509597364358) (lf 106115624304824) (lf 140753663541480) (lf 1130512367248523272)) (node (lf 35736342749201) (lf 909383) (lf 25636487230) (lf 6125057697579801018376)) (node (lf 131404458745999) (lf 2056403) (lf 3252619) (lf 135249997512726))) (node (node (node (lf 11208351879) (lf 135255768875116) (lf 11208351879) (lf 11208351879)) (lf 1548443) (lf 1941613) (lf 112163071557696)) (node (lf 79724123619464) (lf 117111747289221) (lf 139104664330421) (lf 1269792)) (node (lf 100617059360903) (lf 48933972369429) (lf 3195149) (lf 17180983304)) (node (lf 1482805) (lf 16980353229) (lf 3506559) (lf 1062957271447273504))) (node (node (node (lf 1155085) (lf 9076897081329353392216) (lf 1155085) (lf 1155085)) (lf 8389107765) (lf 139104127590605) (lf 138549069316126)) (node (lf 98966046916740) (lf 15638143173) (lf 135805928128694) (lf 16845946950)) (node (lf 7046897673) (lf 12617969311018801217558) (lf 3424567) (lf 738668406630514702)) (node (lf 6936804533563976614036) (lf 1925349) (lf 7527046280379342618640) (lf 130852890460196)))) (node (node (node (node (lf 80273610948740) (lf 135251071254566) (lf 80273610948740) (lf 80273610948740)) (lf 135802505322663) (lf 16443547813) (lf 1966192)) (node (lf 25840603750407) (lf 12953575607) (lf 131957436235950) (lf 138554572243056)) (node (lf 1269899) (lf 112713566560397) (lf 2056427) (lf 1130538760896692312)) (node (lf 1062952877763674276) (lf 123159866687700) (lf 3211609) (lf 90169885884436))) (node (node (node (lf 13221798021) (lf 135253218738246) (lf 13221798021) (lf 13221798021)) (lf 532537) (lf 15503777959) (lf 100067235512366)) (node (lf 1187857) (lf 140750441906360) (lf 16577880275) (lf 1130534357481406472)) (node (lf 10625756967207516225552) (lf 925773) (lf 141304224555201) (lf 91268592222216)) (node (lf 1071961176664260750) (lf 9224371956932425629850) (lf 3219847) (lf 747687700647411744))) (node (node (node (lf 13356032135) (lf 17181868148) (lf 13356032135) (lf 13356032135)) (lf 1564827) (lf 68726792233005) (lf 131955086458956)) (node (lf 1204243) (lf 5839052807) (lf 1135041812513849524) (lf 11006148635)) (node (lf 126455515504774) (lf 64327135043605) (lf 3277079) (lf 882782497342226444)) (node (lf 101716973740197) (lf 1843297) (lf 95667175669776) (lf 140750776483872))) (node (node (lf 95117487743115) (lf 16980123837) (lf 9298240007368016167084) (lf 112162266251316)) (node (lf 10256777044238822162438) (lf 127557845958852) (lf 7986913385) (lf 16846225512)) (node (lf 11611234443) (lf 135804250415303) (lf 3408193) (lf 972855590743441422)) (node (lf 9002857885867424645268) (lf 1990891) (lf 7822230214356251344912) (lf 8560118002699601379364)))) (node (node (node (node (lf 4630618117) (lf 118759604551736) (lf 4630618117) (lf 4630618117)) (lf 9076653869361651925142) (lf 7449927751) (lf 100066161770526)) (node (lf 96216999387275) (lf 12819292319) (lf 7584211049) (lf 8855355985369596788782)) (node (lf 10551816850382935736334) (lf 130305886822541) (lf 1711436585662906428) (lf 1130538762775740532)) (node (lf 1433647) (lf 1810635) (lf 3375457) (lf 972859988789952534))) (node (node (node (lf 4764803079) (lf 135254426697816) (lf 4764803079) (lf 4764803079)) (lf 12886417588) (lf 16175145191) (lf 117659421818926)) (node (lf 1140973577) (lf 1459221259950268420) (lf 8389566549) (lf 16845471756)) (node (lf 125906229502117) (lf 925713) (lf 141304157438144) (lf 107761266884616)) (node (lf 3691421747) (lf 6241820749) (lf 3441021) (lf 1044926379994693664))) (node (node (node (lf 9731907719) (lf 8560262128882793775160) (lf 9731907719) (lf 9731907719)) (lf 2056363) (lf 139104127639757) (lf 138552827412566)) (node (lf 14161191059) (lf 15503777927) (lf 974935) (lf 11141341222)) (node (lf 2617548809) (lf 9003002018649834406036) (lf 3277089) (lf 90169349013516)) (node (lf 134702322573461) (lf 141302345490649) (lf 131951059927056) (lf 6789149506826970382372))) (node (node (lf 112709673787525) (lf 1135012671898681516) (lf 9298240007367613317292) (lf 138550545711156)) (node (lf 100615985488007) (lf 127557845958792) (lf 7986815033) (lf 16846274670)) (node (lf 1053937981860438154) (lf 9076798002144061571222) (lf 3178821) (lf 90169483231246)) (node (lf 93696104703966975552176150) (lf 7852630117) (lf 9298113855443775946768) (lf 9002902910864219226148))))) (node (node (node (node (node (lf 1161938600137375748) (lf 107763280150566) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 135802505339063) (lf 16443580645) (lf 1474612)) (node (lf 918828891648401546) (lf 532543) (lf 909359) (lf 123158993305676)) (node (lf 963857191810515078) (lf 128656552321162) (lf 7047159865) (lf 2097403)) (node (lf 95119232770189) (lf 6510288983) (lf 3260743) (lf 127552879132686))) (node (node (node (lf 11074084997) (lf 135252279214136) (lf 11074084997) (lf 11074084997)) (lf 35737953558581) (lf 15638257863) (lf 95669054717996)) (node (lf 96217938911367) (lf 1441187619047702560) (lf 141303419347177) (lf 747682759421771784)) (node (lf 999903581552459926) (lf 8707854107422429315212) (lf 9335178535360133824700) (lf 9127067656)) (node (lf 131403384971407) (lf 2056415) (lf 3539297) (lf 127553416003606))) (node (node (node (lf 11208302727) (lf 135255500439656) (lf 11208302727) (lf 11208302727)) (lf 1564861) (lf 15906726059) (lf 116560447045686)) (node (lf 2214731785) (lf 15369674949) (lf 134706483601589) (lf 1130534357884059662)) (node (lf 1368103) (lf 14295916691) (lf 3178761) (lf 130851011411976)) (node (lf 16308953267) (lf 16980386013) (lf 3408255) (lf 15972810784))) (node (node (node (lf 11476787339) (lf 9076897063737167347768) (lf 11476787339) (lf 11476787339)) (lf 4362575917) (lf 139104396091597) (lf 117658348077086)) (node (lf 1243039678052057092) (lf 15638143175) (lf 135805189939383) (lf 13154607172)) (node (lf 3825508361) (lf 48934106488855) (lf 3457327) (lf 7305586271203111387150)) (node (lf 134702591025301) (lf 140752589668568) (lf 116557896908816) (lf 118758262374436)))) (node (node (node (node (lf 1138823) (lf 129753513033766) (lf 1138823) (lf 1138823)) (lf 100617327796375) (lf 15906676933) (lf 1736788)) (node (lf 2080514063) (lf 4228243487) (lf 1080995317913796782) (lf 131955757547606)) (node (lf 253979) (lf 7315496973) (lf 1693417238545760312) (lf 1130531064315183192)) (node (lf 130304812884133) (lf 14564384981) (lf 3408215) (lf 9076689875064563744782))) (node (node (node (lf 13221601413) (lf 127556637229126) (lf 13221601413) (lf 13221601413)) (lf 4362543157) (lf 16040911015) (lf 116559775957036)) (node (lf 783713206245908618) (lf 1153027620231151800) (lf 140753663525096) (lf 1130522262853320712)) (node (lf 53328528793617) (lf 581647) (lf 210014640652350) (lf 90169080578056)) (node (lf 855780147877691534) (lf 1728667) (lf 3424633) (lf 7305739397988488773654))) (node (node (node (lf 13355835527) (lf 17181802604) (lf 13355835527) (lf 13355835527)) (lf 2056381) (lf 68727060930637) (lf 116561118134336)) (node (lf 9731948684) (lf 1026937276964839556) (lf 134705544077493) (lf 138004279394336)) (node (lf 127005875364007) (lf 51133264076821) (lf 3244301) (lf 8560117987306438590472)) (node (lf 93091568025198314593337380) (lf 15101321431) (lf 3539327) (lf 972886377069330464))) (node (node (node (lf 42334217707533) (lf 1153056759033544792) (lf 42334217707533) (lf 42334217707533)) (lf 8389107757) (lf 130307497500845) (lf 112161729380396)) (node (lf 116558232961156) (lf 14564237449) (lf 1112522164304265398) (lf 14496784472)) (node (lf 1400875) (lf 12618104419557713788950) (lf 3359035) (lf 747675606019473422)) (node (lf 9002857885867424759956) (lf 1990885) (lf 8855211853688846254096) (lf 134151425392676)))) (node (node (node (node (lf 1089541) (lf 17181229094) (lf 1089541) (lf 1089541)) (lf 135801968320663) (lf 15369543845) (lf 2064508)) (node (lf 3154370575) (lf 12953575599) (lf 131407344877742) (lf 9297933719155262193694)) (node (lf 1302559) (lf 130305886871693) (lf 2072701) (lf 1130534363923857512)) (node (lf 1062944631225090188) (lf 1558296054108602394) (lf 3277145) (lf 127553281785876))) (node (node (node (lf 1006706695) (lf 17181491270) (lf 1006706695) (lf 1006706695)) (lf 106115288719541) (lf 9076870068535266164902) (lf 105564793733166)) (node (lf 18143082831885) (lf 1613893) (lf 16577880243) (lf 1130537656016338952)) (node (lf 1351717) (lf 630801) (lf 141303419248833) (lf 6789149491433807593480)) (node (lf 1071961176664227982) (lf 6510321749) (lf 3375485) (lf 11006148640))) (node (node (node (lf 7305658333200028598407) (lf 17181884534) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 2056383) (lf 139104396091627) (lf 117661971955796)) (node (lf 3422740499) (lf 1468229559387742214) (lf 1103514964915290292) (lf 11007123492)) (node (lf 126456052375686) (lf 134704470204565) (lf 3359007) (lf 972854491231813644)) (node (lf 101716973740181) (lf 6510321697) (lf 105562780467216) (lf 1071975465952673824))) (node (node (lf 112709673787531) (lf 12685058221) (lf 8855504637150434525356) (lf 117659824472116)) (node (lf 100615985488019) (lf 118760544960648) (lf 7986913369) (lf 15838961772)) (node (lf 15772000427) (lf 135804250415255) (lf 3440961) (lf 1044913185855111182)) (node (lf 1499191) (lf 133056612319460) (lf 9297969740255699828752) (lf 9002839860469435924516)))) (node (node (node (node (lf 4630683653) (lf 127555697705016) (lf 4630683653) (lf 4630683653)) (lf 9076626847213796245654) (lf 7986798663) (lf 105563719991326)) (node (lf 87420906365063) (lf 12819226783) (lf 7584194665) (lf 8855401025763917086774)) (node (lf 105014031999119) (lf 1062970472097464516) (lf 1711436585126035516) (lf 76974940848136)) (node (lf 11142328850567594852390) (lf 2056413) (lf 3408225) (lf 1107967979624333334))) (node (node (node (lf 4764917767) (lf 17181638744) (lf 4764917767) (lf 4764917767)) (lf 499763) (lf 16175145189) (lf 138550143057966)) (node (lf 2214731791) (lf 1459221260487139332) (lf 8389566517) (lf 10403037198)) (node (lf 98967590576260) (lf 1513271053890715664) (lf 141303352131776) (lf 108860778528776)) (node (lf 12282405043) (lf 8389369941) (lf 3473789) (lf 12348489760))) (node (node (node (lf 9731907717) (lf 9002983986652628320312) (lf 9731907717) (lf 9731907717)) (lf 2056347) (lf 130307900154029) (lf 131956428636256)) (node (lf 12013723795) (lf 126458200121478) (lf 974903) (lf 16845684774)) (node (lf 7046750245) (lf 9003002017000365523092) (lf 3162407) (lf 101164465455116)) (node (lf 103916265447589) (lf 1153045214564942040) (lf 138548129792016) (lf 8560036937906308562980))) (node (node (lf 112711552868493) (lf 1564735) (lf 1957999) (lf 117659958689846)) (node (lf 118208171532423) (lf 127557845942408) (lf 7986683961) (lf 16846323828)) (node (lf 1417261) (lf 9076770979996205891734) (lf 3195205) (lf 91268994875406)) (node (lf 93696104730989123407757334) (lf 7315693637) (lf 9298239956233342550032) (lf 9076689887159191650340))))) (node (node (node (node (node (lf 1106053) (lf 108862791794726) (lf 1106053) (lf 1106053)) (lf 101717107859607) (lf 15638241477) (lf 1490998)) (node (lf 918828891447050372) (lf 4228309039) (lf 132507192090799) (lf 123159530176596)) (node (lf 963870386419851410) (lf 1679437) (lf 1693418338862825528) (lf 1107986671322202139)) (node (lf 130303739125925) (lf 6510288981) (lf 3244369) (lf 130851414065166))) (node (node (node (lf 13221568645) (lf 127556503011396) (lf 13221568645) (lf 13221568645)) (lf 3825655861) (lf 15638257831) (lf 98967589650476)) (node (lf 6420178585566483398790) (lf 141300197744825) (lf 132507124990184) (lf 10402988040)) (node (lf 999903581552459918) (lf 1062970472097415308) (lf 25636552814) (lf 972852292208558088)) (node (lf 105015105872015) (lf 1826971) (lf 3285391) (lf 129752439291926))) (node (node (node (lf 13355786375) (lf 17181769832) (lf 13355786375) (lf 13355786375)) (lf 1548467) (lf 16040943787) (lf 117659958689846)) (node (lf 79724190736521) (lf 14295801989) (lf 139104664461525) (lf 10403086356)) (node (lf 3691372583) (lf 14430134419) (lf 3211529) (lf 134149546344456)) (node (lf 16308920467) (lf 14832804045) (lf 3441023) (lf 16509747232))) (node (node (node (lf 13624270987) (lf 9003056061838852423768) (lf 13624270987) (lf 13624270987)) (lf 8389140541) (lf 139104396091565) (lf 123155906297886)) (node (lf 117110136283283) (lf 14564253833) (lf 135805928259798) (lf 16845930564)) (node (lf 7046897701) (lf 65426915254295) (lf 3391797) (lf 7969669057857863204878)) (node (lf 134702859460757) (lf 140752589652184) (lf 131951059927056) (lf 127554355527716)))) (node (node (node (node (lf 1204359) (lf 130853024677926) (lf 1204359) (lf 1204359)) (lf 135801968418983) (lf 15906676901) (lf 1753174)) (node (lf 3154255887) (lf 516143) (lf 1080995317913796782) (lf 138552827412566)) (node (lf 1302683) (lf 59928551661581) (lf 2072827) (lf 1130533263338471512)) (node (lf 130303739076749) (lf 15101272279) (lf 3424599) (lf 9076770939857856561166))) (node (node (node (lf 11074183301) (lf 129755660517446) (lf 11074183301) (lf 11074183301)) (lf 4362543157) (lf 16577781959) (lf 117659287601196)) (node (lf 783713206245908614) (lf 140750441922748) (lf 16577896691) (lf 1044920334828765192)) (node (lf 53330676293663) (lf 909327) (lf 141304224686305) (lf 6789140484234552836104)) (node (lf 1071961176664260774) (lf 2056395) (lf 3449251) (lf 7969822184643240591382))) (node (node (node (lf 11208417415) (lf 135255903092846) (lf 11208417415) (lf 11208417415)) (lf 1564851) (lf 68727060930605) (lf 138551351017536)) (node (lf 9731948680) (lf 1630279) (lf 1135041812513980628) (lf 17181925408)) (node (lf 100067236438150) (lf 64327403610181) (lf 3211535) (lf 78074720927756)) (node (lf 93091568025198314593337364) (lf 15101321375) (lf 1179664) (lf 1071965570347876384))) (node (node (node (lf 42334217674757) (lf 9076870068527682142312) (lf 42334217674757) (lf 42334217674757)) (lf 12953559221) (lf 139104127393965) (lf 117659287601196)) (node (lf 1237015) (lf 15637979273) (lf 135805122822326) (lf 16846094424)) (node (lf 3154485291) (lf 12618104419557713690646) (lf 3350935) (lf 9529720846)) (node (lf 9002839869819446395028) (lf 1925351) (lf 9297933711458680799248) (lf 135250937036836)))) (node (node (node (node (lf 1409359877) (lf 8560118003799113007142) (lf 1409359877) (lf 1409359877)) (lf 7010591510958326464662) (lf 1892455) (lf 94568603549726)) (node (lf 81604190059559036492267526) (lf 12953575583) (lf 1974385) (lf 8855220868584682405918)) (node (lf 10551816850933027127318) (lf 130306960629957) (lf 1711436585663037532) (lf 1130537662458789992)) (node (lf 1062952877763674252) (lf 1827037) (lf 3391835) (lf 10066591766))) (node (node (node (lf 1543577607) (lf 127557845188696) (lf 1543577607) (lf 1543577607)) (lf 12416630964) (lf 1908841) (lf 112161863598126)) (node (lf 1140973581) (lf 1459221260487196741) (lf 9224480056519836713138) (lf 1130538755527983112)) (node (lf 3557138469) (lf 925793) (lf 141304157569248) (lf 8560036922513145774088)) (node (lf 8781505959233624260750) (lf 6510321741) (lf 3391869) (lf 1044925280483049504))) (node (node (node (lf 1122313) (lf 7969885253729721565240) (lf 1122313) (lf 1122313)) (lf 1466539) (lf 132507057873101) (lf 138552693194836)) (node (lf 10134659219) (lf 15503909063) (lf 1135041811574325428) (lf 16845668388)) (node (lf 1035927981531652230) (lf 9003002018649834406084) (lf 3408159) (lf 1062926485121400844)) (node (lf 134702591025331) (lf 6510288929) (lf 116557896908816) (lf 140751984590880))) (node (node (lf 112711552835723) (lf 16980091061) (lf 9298240007368015970476) (lf 123157382692916)) (node (lf 118208171532435) (lf 127556637982856) (lf 7986913337) (lf 16846258284)) (node (lf 11745452171) (lf 135804116066455) (lf 3506497) (lf 1071934784021987342)) (node (lf 65424633258007) (lf 1876069) (lf 8855355968876922372112) (lf 8560181053094384680996)))) (node (node (node (node (lf 4630814725) (lf 129754720993336) (lf 4630814725) (lf 4630814725)) (lf 9076653869361651826838) (lf 6912794663) (lf 112160789856286)) (node (lf 96216999387271) (lf 1581121) (lf 132507192107241) (lf 8265096220299510841420)) (node (lf 122606218043535) (lf 990904631520952460) (lf 141304224719085) (lf 78074452492296)) (node (lf 11142328850567594852366) (lf 1810587) (lf 3440993) (lf 90170020102166))) (node (node (node (lf 4765048839) (lf 129757942218856) (lf 4765048839) (lf 4765048839)) (lf 516147) (lf 131957033582820) (lf 105565196386356)) (node (lf 18143082815497) (lf 14295867589) (lf 7852433461) (lf 16845488142)) (node (lf 125356406571173) (lf 5839167571) (lf 3260675) (lf 118756383326216)) (node (lf 12148170899) (lf 8389369933) (lf 3539325) (lf 13288128544))) (node (node (node (lf 79174032212100) (lf 9076770962947600744504) (lf 79174032212100) (lf 79174032212100)) (lf 9224227824150015983770) (lf 139104396091621) (lf 98966650126366)) (node (lf 14161207443) (lf 14564253893) (lf 7986667575) (lf 1044926383417786406)) (node (lf 3825524745) (lf 1761367) (lf 3211559) (lf 108861046964236)) (node (lf 134702859493557) (lf 123709958095064) (lf 94567664025616) (lf 101166076067876))) (node (node (lf 112711552835717) (lf 4362592311) (lf 925807) (lf 138550679928886)) (node (lf 118209782210711) (lf 630859) (lf 7852597337) (lf 16510050422)) (node (lf 59926403915789) (lf 9076798002144061472918) (lf 3227973) (lf 101164599672846)) (node (lf 101717107957911) (lf 7852564549) (lf 1294366) (lf 1153055656032239652))))) (node (node (node (node (node (lf 1138821) (lf 118758396592166) (lf 1138821) (lf 1138821)) (lf 135802102669479) (lf 15638241445) (lf 1572928)) (node (lf 918828891648401540) (lf 4228309023) (lf 132507192058031) (lf 131955623329876)) (node (lf 963870385950048390) (lf 7315497029) (lf 1693418338862694456) (lf 1130531062973005892)) (node (lf 130303739125901) (lf 1549291054346977364) (lf 3260753) (lf 17181032462))) (node (node (node (lf 10000375941) (lf 130855037943876) (lf 10000375941) (lf 10000375941)) (lf 4362543159) (lf 16577847527) (lf 100067101294636)) (node (lf 711647915559436422) (lf 141300197728441) (lf 140753663541484) (lf 16845438984)) (node (lf 8191210140077751713934) (lf 614471) (lf 25636552766) (lf 1044909887320227848)) (node (lf 131403384938639) (lf 1728715) (lf 3482023) (lf 130851950936086))) (node (node (node (lf 10134610055) (lf 130857722298476) (lf 10134610055) (lf 10134610055)) (lf 1548459) (lf 9224444023324234301610) (lf 138550679928886)) (node (lf 79724123619464) (lf 125908377247941) (lf 139104664461493) (lf 10403102742)) (node (lf 10847144912193109417990) (lf 1089988771796639890) (lf 3326217) (lf 135249057988616)) (node (lf 1089971177462849682) (lf 16980353237) (lf 3473791) (lf 2097184))) (node (node (node (lf 7453250302387237781643) (lf 9076843038133824847960) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094074925) (lf 132507057627309) (lf 131951999451166)) (node (lf 117110136283269) (lf 15637995657) (lf 135805928259766) (lf 13288824902)) (node (lf 7046733833) (lf 65426780905495) (lf 3424565) (lf 9076473702282449567758)) (node (lf 134702322458773) (lf 1892581) (lf 138548129792016) (lf 129753378816036)))) (node (node (node (node (lf 1204363) (lf 134151559610406) (lf 1204363) (lf 1204363)) (lf 105015642742935) (lf 16443547845) (lf 1835104)) (node (lf 25840603750411) (lf 516127) (lf 131957436268718) (lf 138553498501216)) (node (lf 1269907) (lf 130305886871749) (lf 2056435) (lf 1130537661385048152)) (node (lf 846771849111306380) (lf 15101272277) (lf 3490135) (lf 972858889278324756))) (node (node (node (lf 13221666949) (lf 130855172161606) (lf 13221666949) (lf 13221666949)) (lf 466997) (lf 16577781927) (lf 138550008840236)) (node (lf 783713206178758790) (lf 140750441922744) (lf 16443662515) (lf 1130531058946473992)) (node (lf 53330676293649) (lf 794701) (lf 141304224686273) (lf 8560027915313891016712)) (node (lf 1071952929991475342) (lf 1663131) (lf 3187075) (lf 9076626829067826954262))) (node (node (node (lf 13355901063) (lf 17181818990) (lf 13355901063) (lf 13355901063)) (lf 1564843) (lf 62129722466349) (lf 117661435084876)) (node (lf 9731932296) (lf 6912925767) (lf 1135041812513980596) (lf 747687708499165220)) (node (lf 126456052433063) (lf 48933972254741) (lf 3195157) (lf 9395503116)) (node (lf 93091568025198314593222676) (lf 14967038111) (lf 86871082516496) (lf 1107994367903711264))) (node (node (node (lf 9887797105876965343236) (lf 9076897090125446414440) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 12953559213) (lf 9298240007368016167116) (lf 138550008840236)) (node (lf 47832447049751) (lf 15638143113) (lf 1112522164304265398) (lf 15570526312)) (node (lf 11745468587) (lf 119311441748119) (lf 3375425) (lf 891790796242812942)) (node (lf 9002857884217955877012) (lf 1990887) (lf 8855220860888101011472) (lf 17181212708)))) (node (node (node (node (lf 4630585349) (lf 108863999754296) (lf 4630585349) (lf 4630585349)) (lf 9076653869361651925158) (lf 7047274567) (lf 95668115193886)) (node (lf 87420906365067) (lf 12819292335) (lf 7584211053) (lf 9298113863140357341214)) (node (lf 10551816850933027127310) (lf 121509793800333) (lf 1711436585663037500) (lf 1130537662727225452)) (node (lf 1062952877763625100) (lf 1810643) (lf 3490139) (lf 891795194289324054))) (node (node (node (lf 2617319431) (lf 130856380121176) (lf 2617319431) (lf 2617319431)) (lf 12886417590) (lf 925801) (lf 116559910174766)) (node (lf 18143082831881) (lf 1459212463857246212) (lf 2007157) (lf 10403020812)) (node (lf 99517413499013) (lf 794641) (lf 141304157569216) (lf 101164197019656)) (node (lf 1466419) (lf 8389402717) (lf 3416479) (lf 11140382752))) (node (node (node (lf 1188959098322862084) (lf 9076689898154307928120) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1400987) (lf 132507057873069) (lf 123159664394326)) (node (lf 12013707411) (lf 14430036103) (lf 2023543) (lf 1044925283906158628)) (node (lf 3825524773) (lf 8117540287063797563540) (lf 3490079) (lf 140746883858444)) (node (lf 134702322573477) (lf 1585320401323098144) (lf 123154966773776) (lf 91270471270436))) (node (node (lf 95117487743109) (lf 16980091053) (lf 9298226494919463764140) (lf 131953475846196)) (node (lf 118209782145171) (lf 1044953874094915720) (lf 7986815065) (lf 15973179502)) (node (lf 15772016811) (lf 8191327264458147414166) (lf 3522881) (lf 140747018076174)) (node (lf 93696104730989123407855654) (lf 7047258181) (lf 9298077826646756917264) (lf 8781541981979301953572)))) (node (node (node (node (lf 9463472261) (lf 130854232637496) (lf 9463472261) (lf 9463472261)) (lf 9076653868811560468630) (lf 16040927463) (lf 116558836432926)) (node (lf 96217938927759) (lf 1441187619047702584) (lf 141303419363565) (lf 8855392030659290234956)) (node (lf 855771350710796430) (lf 1062962225558880396) (lf 9445872513900345000124) (lf 738665108095631368)) (node (lf 96218744414351) (lf 1827027) (lf 3490145) (lf 108861718052886))) (node (node (node (lf 9597689991) (lf 130857453863016) (lf 9597689991) (lf 9597689991)) (lf 417835) (lf 16040960235) (lf 105565330604086)) (node (lf 1140957193) (lf 15369609413) (lf 139104664576213) (lf 891797947900542990)) (node (lf 125355869642884) (lf 14430150867) (lf 3449251) (lf 127552476479496)) (node (lf 16308936883) (lf 15101305045) (lf 3359103) (lf 14496235552))) (node (node (node (lf 1006739467) (lf 9003056044246666379320) (lf 1006739467) (lf 1006739467)) (lf 1548349) (lf 132507057823949) (lf 105563719991326)) (node (lf 7748434236364146507923) (lf 15637995717) (lf 7986667575) (lf 12349300792)) (node (lf 7046897703) (lf 48934106587159) (lf 3391789) (lf 127552744914956)) (node (lf 101716973625493) (lf 1153045214564942040) (lf 105562780467216) (lf 107763145932836))) (node (node (lf 774698310208405636) (lf 4362592303) (lf 7584210991) (lf 117660629778496)) (node (lf 118209782145159) (lf 15772262603) (lf 7852597305) (lf 16846340214)) (node (lf 11068532865973856059428) (lf 1777753) (lf 3342661) (lf 108861181181966)) (node (lf 135802102669491) (lf 6778560549) (lf 1409068) (lf 1153056755543883812))))))
set_option maxRecDepth 524288 in
private def p15628 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x100421e43f587ea23ea0fec1fd020d259621482da92c70f0418d496181ca037a2a6c0190a99257e256894892bb1f8c1b287ec92b7090c10f495987420f824abc295023d2556210892691e7070406f45a18b421f72477c3c1063a1fde1d083dc8b0b16142be4121879a04822fcc32d06561fda2dbc30100cd153618488f28a9301bc2a4854c8b6322a44a445ad8a660aba2d4c2990b4b0f3444145a18fca057c3eb4597885605420c3c43f030d08ae14e822a83a7035c0e9459589e217e22b6c50d11dd045e08581168233042c08c4115821604521c9c5a10725151e2b685468acf16b42b3453d8b6e14f22acc5a50ab116162d485848a9316c42a443938b2e0e4a29ec5950725000e29e800287e30fc4238491b8712246a472c50f11c91486286852091430a4c45040df821e037a25ac50f0969111e28884468a3f143428f4121821a0482093c10d024d047e086811e8a47143429148d3809a234a471c04d11c5231602888c4912f0f2444b495384aa093c10b4951846a09b411b4197812e00420c9c193048e065a1fbc04505b5006e00d83f6929f003c03f488f852e223a4a6c0431255252e18083209293109c272494780ba001c05448d38426234a490c207046d0fde1fb892091b310bc10388d8918f0144463494584ea0972169c36305a5250e103810892830814084493f80960b6a496c4ad081e24b2495c42f1255170621784e48ad705d40d542418b8215ac120493d887e1274239493b8042017249cc403094223ea49bc403126b108421e493384aa06aa498c247035524be0f18238862f0c5c18883b08af715ec02b492d86a6078c269492b840e054a494c49d11a90df61be846e8b0305dc12e457b8b0215ea15dc0170575249e25684e491c710944714925883e124a491c3a106350ff61f8849286fb0fc426642bb87fa0d3415d437b86f60e7c1be4921869e0aea48fc41b043b0d9c169421b8436093410e491d801200140804551800a040a0f8c5a50aa107b60f8824503d9246e1df88b987960f72084c05111710416084800d020908ae11584d48c7b00a409d44d5846218f2268c3bf071e0f7223cc4d507d6134223ac47907d211d22d3c3c30a5a0f822b0c5a70ac1246629b83e2922f018403f4915895a133a489c493094904961248243079a04920aac29905360552488c2970429243e06a810289170f9c1f4848a921b102c18c847892170e1430548af881622ba273c4ad09cd13b6286853889d313a41f784ec9123043444883b087cb0a4c46642cb877e0f04165412b8256183a1f1c3e5072a0f8a2b4c5ad0ad12426307812f0c0d241e1e683dc8253181c09485fc920b018404048e5868212d2434c0bb01821d320e9c1d301d1206640c88e490c70a4c15444ff90c613fc27e885c90c7218c2818868920700f41694859837609722fcc4f509e62162017c02f01d50dbe06e836f068d17ce215804302a117c601f80ca8b5f16bc2f984b90be116be25d84bd0bf116062d885448a8716042d785429203003400780a691ff1bec27886fe91fb05bc0d544b187e6143c25883b091f7107c21e48f984fe0a7a2d5c5b90a0e14fe29f85aa8a2b0edc28a48f78b5e160247ac7b30f82056c3db4887873a0ebc18e4187830e127c204851d0a6a22a444348f188560fca443c38f0999061e24f84090a3a11c423785370a6a09bc1e088f107ba061c1d183a5091e22a444388a1099e075412e48f387ee0ae2478c53704de123c4548887114205bc26781e1031d23be264851e810f035407540838106001c04348ed878a0af418e48eb82160a2c0498116897f131425f83f28b3f09ac228851a8aeb167c2d0857482470434091412b825617f2290c3c90a4123a601182b1882207840a042af8562090c1574375809e0dd2473c5bf0b310dd61ba88c891cb20d440d84fb10852066472881909f220e2472c50309ee208a471c20502a52386212815291bf12b410484ea91bb003c08148db81aa041a361c0310021153e2d8854e8d831b0c36083b091b312b427540678222019a2c9c5a50b252346214843103590bde0a9842508620bda2a9c8d10aa5235e23d81b091ab10fc24448d3885e054a468c5c10b31233e1f884ce919b05bc0d848cb878a0d5a464c42d05b5231e21882da918b10c40aa454b8b52152a461c2710559230625684cc917f0f0418e48bd8a1a148245dc5b10af522e621881528abf16dc2af48b78b6a166a2c4c5890b8216ca2c7c5a10b1d163629f858c916b09bc44e45918af616c42c848b3886e20fa458c4bb04d21462457c43f08e122b62138488915705bc0d648a987de0fc424448a787ce0fa424444e7884e139a452c5bf0b65228e23e8524914309bc15441b584aa06d244fc89b054122760b78194913721cc294487788fa21da44cc3010761225e286827708da148a44ac047014d224e2ad829e9123037409145658b6e1592447c1bb10fb05bc139825c8ab716d42b844918b5e156a247c48f07da1242056c08b10f902ae055800b015915de2e5829f0a8315042bb488d8a52222e0ce85c70ac7169c2b1488988fa14a2443c2930a6d221606a80109107043409245b58b6e16d2440c03f014d21fe2e0855290fb042c23e828f0a52045c43dc5c90aaf16842ab45bf8b8216fa43cc26d055121de141852910eb0a8c439c5bf0b8215ba438c2ff0635) (q (ReplayFast.packedGroup 6 0xa400840538de6014c12880bd05660634000805100a6094405e82b3031a0004024868085671bbc0b386d284a300ec352405380a61ab40c68001009e011c19140538d5a0634000803b04ae094408682b30846109420f8053035a150a0c6c02903191ab601d86ad0d450876200821c8d5b109415946a38db21b4c0ac86a48d431a8c35086ac8d471a8c36e81590dad1a8e0b081670d9d1a86351815b0d410636206818d027d0c8e3fc8322807700ec002801f000117c609485cc807717c450f804300761fe4022803f064500ee377803b0db117c612b8251021a103409f818d0166000401f804303561aec2e885f100011a0635d832b0dcd020612b8249022202040418029032119b6087811100a20042335c3af073a0444041807f00560c6a2bdc5850571152e02480ae8a87033c055432386460cb4195870886f301444c04323875e0e941ce83ab0d820ca435f40bd8db2058437740b38d92000435b80bd01661a9401f86ba843b128c21e4101831e11d2037c425087900de4678470802710fc478400180021bbc00980370a061b7a01dc15b0da500de00980010dde043c08680370202082401d4037943e004c00086ef006e1b640ad81610da6008c352403b89ee1bf201bc0370dce10c41bf83a5075624ac1bc82da806f1b1c1bf83a507560b341b183770c19004e00086ef0d6e043450f80370dce105c00986a5004a008c37186d302ca056c36f86d9129a153448e86fd0af21b1c47b803b0439004e0b481610dbe1b6449586fd0072004c086806f123a1b1c2a1891e806f287c00980010dde1adc19180370d490c8e17286ea806f043c088816702d21b4c36f86c3006e1b8c2a680bf0af500de01c8037006a1b9c36c89410d8d000608781110022000419182b388020acc21e43238cd6152c191842305e519ae00082e30dce0ca43fc86f68a970c8c2a582ef0dd515f61f684768a971b8c01086c50d6e0e741d5837f069e0d5c44383090d010c8e0008257049200c40c7840105820b7c3738329127a1bda159c4a30e01000612b8249032a287c37986b700021b8c01880250da61a94159816705d21bba159c0250d4a1bac01886d302fa0e941d5816702c6056437786df0db224ac47186fd06f21b1c1b2866c80031adc3798a1f07f60c34159817d0da6008c3528013057215f42bf854b0a8e0004037c0bd0d91000602b800100dd0ace1ce83af05660c8c35b86f3061a092412b81950cd52476102891c944310940a8428185020a8250fc10f022200422b6c3c704ea15b250ec43100a225c250dc1e10279286622a845f07e5285e205840906a9285607a80fb002112fe23183c9067e0e2c15e8a0706aa21c425f4a13867e0e2c1ab445d88ba114c1f94a118982131c1f94a0f85320f3c07e8122941b0bec179842305b5282e241888c94130a6407c811e940f10e416a82f093df045c2a9c55307ad06ce14789ee835f06cc12781ae940b254c0d64a0389b2279a4f5c4bb04d6113428b85b90b76159c2b089ea94030f0445c49a587862692445c483111614aa4ffc411027d27f61db88b093f70d1406f49f984e214c415649f1851e137c4f849f782da05140cd49f5851e14a20e7c267026a08bc0e749f3881a04fa4d2c5311179141e28389a50a4d27c6077852b13df21ec08c48d78112235a4f6c40d02790e261df838893d704d40bf823f039527a609e8411081a148a2cfc3bd0b3d279e19e838106d527961e583e093c70524488445788c2115c1f949e189b2277e141852693bb136c28349db851e27124dcc277137127661e083dc80e301dc03849d78b7e2756147888893a711fc294407180e200424e8c07b08da26fa4e7c3a10641224e44985188ab7156c28d49cd80f6033a4dcc3c31371053e215814e8a0b269428249cb8686037a4e4c159101126e629689b8938f14b41f149c589b2149a4e1c40d0281270613789a083ef05140fb49bf8fee0c824dec4370a0926ee02480109373119445e49b78972136c4d3899a936b119c03d819487770eec45849b384e226821efc29b07bd26c62418528935f170c4d6c5b5116126ae1dd84b90a3126a64528518934f141c4d2c53f0b89268e1c985c893430a4c156499f852606c24cec4df0a4d266e14484db0a4d26661cf835487130f2c1c443df813e16921c4c38907bd265e04f81b0932b10940a749938a7e16e22c7c58f0b9121e6148823310f12646203813c8ba3174404985ce928b008c09f4885808e2212269c4d3099a06ec4a2498f880e10f22cbc0490b2d071e25781c6931b101c47d4971882600c44b8498b805a10440f3814093130cbc32d498782f20972222c44502f126160ef814087ff0ffc15c498385fe111a4c0c43102a1150e2a180568277076c09d497f882205024bec1bb052e08624bdc39506f125e621484a492ef09cc44e497580f60c7a4b9c407027d06261cf83dc8277062409d497182a605440a0888f027d25be209814092db104c09f496b80820172192c02302750c7e18f8399064925a623384a481ab03540cb890e8b2f069c2cb42d380760b4a155c291055524a62178150919305dc1f947fb83ba0a9c11c45f98ef20cac2fc82e70fc11fd645388fa8bf317e43fa87e28bf30dfc2fc82f1008a1f9427b88c90fd91fe620f89288feb0b943f045f985c21fd427b84fd0ff61fe44af85f892cf) (ReplayFast.packedGroup 6 0x88c14f498389b2098453b81a28a4708b42bb445988b2260a262c469098a148a563c38307ad2b1614781188d070edc34149b1851a26c2561c25700a61124124819481ab011c06a41c5821e0712560c26b0a31002e005800501092afe005800500fd2af621883f2920b09cc0c8890503292aee17a82bf07e52ae64e4872d156f1bc43538ab582c21b6a559c3d10255216e1a1885a8f6f1c8c3e081610f6d1fc60df87f08e1304343844ab188ca0f1a23bc40d08ed2abe2188a1894ef21cc4ef412b8256173233dc4db0cf5075e13981d692c309d450885228e9f093c091471b8e9e030c060871a92131f8c40381590e79239603c801090b706f44b04815881a25122bec3e70af91fc626188e4814b001c00280a485670acc30347db849a090c0f747d9804207ba3a5c24303d1154e53b876c822b154c08a472f87060e14329472d83b6216a394c72f0e961cb40ad81670e511d2e397816902be1ca2396c72d02c21f62397c72f0e96055c0b187288e9720540ac874a8e5f1fc43ed815d0e5d04be1e8812f1212177a1b9c3730245103e20784cc955b095412381ee8e9f1d3c3914aab9556200440481690e612aae555873f02be1cda555c16102ba206a554c97304b92a9e1c2861e83ef0a140fb43f780160fda380c5bf10fe05bc14b87008aef0a0c2bb89c493db1b644f6863d063d073625b81cc8fe704d43f94aa5808e040a222c03f088a029a551c007000a029a550ca7f1461066e011805c828b0514114819b03ed2a7e274885294af058440942898512295a54ec1350f6512c621684b0934b0e844d243fd87de0ff20e6c0e103990c5613b8314953709dc12e446f881a11ba275c34109d512be25784ce95330a5c455489f8506227a0e2c50f038a097254bc26103452a5614a8a9384de0ab20d1c28303452a462df89c4951f108c1f9473585321cd2362c2950d89068e11682a080c7068c0314037881200da544c40d15112a3610581aa9517059c40d4a8980460502543c8a513892a16201843d07de133a48fc425123d235e13e82a08e030a3c46b40e9804203a2143c2870e012a0e1f384ce950300c44b74a7f8012003402e497f805225fa53eca4d0a7529ee04187568cb70ce432d4a7985360aa253bc0b90e4529d614986c494e70a0c444417f84c605fa538c00501d507ae04381ea94df125c40f4a6d851e04521e3c27509920f1c2914117851e045a535c2c901ce232a534c1eb004607a2533c26d10c5299616a82f894c7101c20181ec91c3010c4704a61865620ca52fc2bd06b529761c5833f14b70af446541eb83d207ac09f4a59881a11c252bc4df0a551606288858094ab067c488491d867e0e2c1e282bd06a90fb61f6847081f303e407980108e4f054c02681aa83eb0a2436781f502291c86287891c82a706c40d5842b02a51c7e393872102b61c7a222c00700b9018e0318444946f1d3400f800b00fd02fe51b80b9017d294e1a283b094a3098c15141eb83d210440f5470983761c22527c17904b929361e484630a45292e01f805c94930f3c093419d851a11fc0ce4a47852a220a522c3c506351cd61e780fd024d0dae26e833d070203bc1b5473382ca202238ec71d0efa058c3bc47298e661ca40b28734947b0ea41cd8356939328f43f289c90e7d28f651e816102ce1f5a521c4390949290601f80430355075e12a81d7032128fe3a4881302b21fba51dc27303a228ea51ec72b02b61cc2516c28f145908560dd82149477061412e474d803e017205fc71d017e1d3251cc6a70dc205a43784a378e3a02d438d4a35868e0ec2512c28f07fe03bc5124a33851a27124a3c03f128d28c6020810683f315a40fc4a2d82de06ac455808908f628b408b4929808624a2517c02103d928b643d89f494570a6c43e46f788c21bda514c2650a3113be21384ee944f119c0c9452188c61482512c87b0229235e4fa88d7022d288e1ca89ce943714440b9825c93d7043c0de887c933b028c4ce4905826e24124e9c88300c2239a4e8c21902a301340a848cf878a233a4ddc2bd063d269618088e6933b02840084981837e12d2341c3bd0d0525ce0de801092db0f1415e86fd06a9250611f8005004a0b6c17c4773835a247c0d8417985fe0c040bc476b873a0ebc33583208ed31dac3b4815b0ee500ae01582fa927b232412e492b805225ca48fc04902a51d3e05f874e923b06fc12e488784e6221a487c1390325239e0918883008e02a21fbc00f020d08fe17d83f705e10536021814c833708fc0cd48cf857a0c6a461c1370325221e0c8885b83a209723b2c17313051c2614c825c8e0303bc08a46fd874e0c6a37bc273027205bc0c84485890a121c1f946f387862742375c28d13a504be09785cc8dcf08bc4f541fd81b607f21ffc2891339007600e83fe8dc7104450d46df8082243a36ec407028104ee014813a89ff0a542d241d989fe13c427c84f710b5071e0ec81c68db300c44b646d784e22692367c28f0a4d1b1e1e083da8d8b14bc46146c3879a14cc1f046c187ae239c29346bf835a06c403089ba8d7709944d546b786c21d9218ac46d0a4108f61878315076107ee204801283f307ec11e81f882ab055409141c781ae071a356c04111b51a0638e878302c21dea2a1c7790ef6056438e4251821e0444128437d88120df2191c047015d0ace09685fc84a3))) (q (q (ReplayFast.packedGroup 6 0x5b413f8a0a8ea3136c396419d812605b40ce4307860e1d42185c307061523f626c87c48e1b1aec38685b291e326a44ed46ab845a1aaa21fc4a9087e12aa45cc38d1171083e09b89728417083c105825c895f108c02782da83ab0754257437d8a3a0df2209c413005923ae1db84bb0b5622c2004c009000a041a474c10f00e22b0a472ca81063d062e02a818a8bd314b42f448c1821a28aa44dc24d151913161e484c49127100c48a476588b61d920a2c2850289222e02a8a3a8e5b0a3444543f987f225c225ac0550e59070e0e184b48d731ae41eb48858a662a5243dc07b144d21b62868a9a90530a5c10f481d879a048a08ac383022920061c683e284b7096c1df89988fe70edc51447cf870a1b523dcc3b707ad068e141889b03451ed6241809313e11ec63ee873702b2200238fc87311f11b1e1e089be8bdb1ec438f87b902b21ed22f5c221122117a61e186c708c6273a226c423127d112e22685e90bd6112c2f645d9866a0cdc2ec465187a20cd44c48650802706c400981aa8f9326740d847bd852a27e23d0c1bb13c51e6e1df82bd117e0e3c1d383568f330f3423847978536169222cc17708b11e0614d809f023d1d7622882a28a470984291475588062302193c327065214f42e185248ab72b4c3aa84fe854709942ad82a28e2f05bc0d5889d0e2e063a0c5c185031609723aac061004e221239ec6d9102a0c7a36ac3b307ad11c61e083e08737113c2d942598802128c238424b80aa1b52080c05504b20eb4125839b0a1a0c7408046db80aa1b6c36a81590d4d07a612a824703d11cce01886d912ee25ba23ac47508160c7238cc07311c91c5e20680128e2b0944000455180121542388c9b110f623aa387c3670f951c362df89e08e17027c14d88cc8e0f0a6c4cb4703879e11ba37fc43710d91bee1b387bc8df30a4c45546cb903a2b343a045a18b421b2c0ab87328ddb0cb43e646e980f60c72372c8a50b3d1b8602a818e8d9720040ad881a8d83027c39a42ab84da0aaa237c09f08dd0c1e18483070ea91af602a82590496064235cc57505411ad64d6859a8d6710d428546b18a5e15b2155c23305551abe11787f28d57099444946a9846215da34fc9b1114a1aea34ec30d0f310f561ea88288d330f2c1bb466d8a1a14da27cc82d0fc205f43ae44b1852623f223bc3c307960f6a237c29b1105113e2df89b0888709b4156430b86161f22208c3a7148900ae00f802a87ab20e41b387a0875310fc22181b085ef0bdc14b8a20816f1e0439e80b70f7d0dc6204851d12290c36186879706ca1f3a186c36306c21e6a12dc3bf07b9094e3e081650f75057e1e1844e80d300c402a866d14390156034805505d6057c12986e10a061bb20afc25b00aa01a4209839b075223a40af425b80d2015417586ed00d2104c129850f0a1a133427e86fa84a7015403482ed0de10156129830d04a61ba40348a8104b6104c547805484b701a4540825b03c2094c35486b30d8211dc357425b84a6096c186cabd0dd1096e12986e900d2104c28883ad04b60e8c1cd84b10dc213e437f425380d20fe41298425147201a42098a8103c21444287825311e20fe4217842511fe0ca4389425380d20fe412986f1083e2b6a129c6a700d22a0402ac43500a9057e016835880ab015412c825b04a62ae451c4069861a1b04378830d02be2a3c20886c100d2015437d84f105f60dc437f415f80d20c343608ab50de101a6034815f0d821ba20afc15f061b01a4374415f861a1bc435382e515b2143c4c283d509fa13dc38b871908de057c216845687ab14441d6825b07460e6c386870f081a13c42588710861b2b64288850f07360ea418686990d3e1c1c389830708520fcc208871505ca1c2c1aa834d0e160e8c1cd86cb07ba0f5434e469f8a22143c37c842907e6104437d84fd05ca1bb234cc30d0a22143c35786b108520fcc20886b308ef13c427e86b506e21aaa186c6a715b211dc208849708f611241cd83a90dca129437d830705ca0c3437644778046125c23d844915b2094c547813f0dca1294455830709061a62186c355069a1a7a0afc5110a1a11da034c51115b601a420f848909421c0a034c6f115b2057c2378adb059a096412583fb061a01a40ca82f50046229c09f43fb8a2209641298489091e10ac0d5415f8de22b6c0af830d06561af2186c5970d721b6c0b086a7007e03140cd415f95b61b9456e832b0a1e1bd437886bd07f60c342cb85790db623dc0b0815f159e1a9c370835d11d2252447f4add95b6127c3814adb86521be251ec0c50e9911be288850d08dd0c3600c830c930b104451e402d805a261251ec50f0a1a262c51e84cc95b30eb41cd831d031a0c6a55ec6f10d83101c3604a8f8a22143c55e43718a1e10b41b884e48d8314442878a8e861b0c3415c45fb8566183a2fbc4990df117d6213849287f31444287841307e50ad61fc834d060e0ad22bdc30707f615ec19d444f84e21b020aac20502a9113622685fb08a217d2226c44f089a17da3d8c71f02ce05843d84a8d84aa2a3256bc28309eb0edc27a4ad588ce129a46bc22711ad2b4e1e68295024525fe0f0897e95a30bfc1904acf883a240a566c1630fcd2b2e1e2835494e300345384ac980f6064a360c5310a3d13d613283d70d82166c2d185b50a8228a427a82a094ef09c429785208447) (ReplayFast.packedGroup 6 0x25bc2f8408f877a167c458862480db1824307833100da023c0fa8227879a13420fac60f066201b404781f50512023c50781f504ca0f7c14f86370c8626c4113871e853f023c50781f507be1aec2d985bf0d3e266c31842898502195c34f865285030994354408f9372184c1de82650506023c300816f05020efc48d860d09b227142e185c90b6a146c45884490c061af4139823105fa0e3c1ee83a510b2289c27481050e0a21743d7835f07250a060478601050626e4309860b0d7616cc2df89c50c1a266c29385290c0a135c23d8297115623340a48099071a0f2c1ee897b01ee01c44878010811f0a0c4dc861304ca023c48d860d138a172c2a08280811f26e4309869f0c1501b6198860f011e0f7c300808f12de01b4309408f8bfe098c04786130b3e16f42a082830501023e17e85a7138e0f2c1c785fd0506042c305808f0c190a06118829e811f0ee404741458b8e158c2e285690289090630284df0c1908b632384df0cb106063098605136e182a001c0030c1e0cc429987c6822f0bbc06640d389b21832001c60f0662000c08b86070c1207d40698297030207d41de828304ca05bc118889f05461aac23d84490c0624140d841f59372184a0c0c3df0bfa26e430980d3052e1c04516856f02920a04474822b04e6115a08bc6070c1e0cc400189b90e22184c13285fd04621eec2bb8237141e1832069ca3b0c09000e30783310006182408b80d31489045e2ff811701a60a0c52885710b6a167c19985da822f14b453d80d38c12181c2ff828303020f7c2fe83c303ea0a0c11680d30112045c43f856f14a108b60fa82630c062a5c4c1822d0ae6183444f853f07960e2423d83db0c1612a41bf84bd0d6507d6141852d0303184c1de875c81a709d428f88bd098e1304242845d095210940d7408f867a14f2001c003011e024619985cc8007000c047c6490c521fcc31a40038c76000c1de806d0c66188c13284510506146c2d985bd0b7e15044e288d70cae283c318406d8bfe0e6c2cf40038c0217fc135845102da0a2430d810b0516167c2d985bb10fe16fc0fa82410ac229b408b89c50302034c048808f00da000a31dc60f066226cc4b7864d0c5e1fcc31d49b38bfa1c46388860085130ef45124287850e11fc14447578a6226ca035c06b0ead2af643b85fe94f701ac53d4a278472216411b44d5845e1352035c5cd00d617fa198c60906621842512c27f0eb9195e32b83df0c71277e512864692e7136441c42898aae172414448c184e61c222bac3d10ae91b86139816f0dc22302393c09f0e4e1e0247ec4e911f90a86132828315ae25cc15085710b7e16d451389de948b0ccc2e94859852e2162243c48714892ae604c809d00212ad606580cd003e02124fbc28513ed27ae4f580108afb12ac2be843e921f016c067446188c2243a3eac00b018d0dce1b987d4831710340c549a9852226a24ccc299133121de131887692e30d744b84a3d807e28f225ac8a102de0a4c561826f0969221e35e8886865f0cbc3044a9b84fe2942439c227133621cc13188f89527136c31f4a8f89920d6a040c05301022b0a432c1d910c92a3619b85cc9197109417a44e385820bd2270c4e109c6232a3bdc7790f06056c3bd40818892020225ac4b5031d232e0ff88ca92470e544914a6780860172529caab06f20be2409c2f905e6101447d45f5846a0aa20cac195094a05cc2fa48078fc6201c0ad88348927204c422815b0fdd10fe254843f0925232e50d83f283cf2b2c0f388ca948b10e425446fd872e1bf243ac33710e9285e216842105f1132e0728a5a858f132c16346b985061ae24f5c10f14a503fe07f80f7002125ee1cb897a88d706ec10f445b88d6116c1f942c7858e2b2a4c3c3cf0536220c09180f51339051626d814490eb0cbc2f040d7801e035c4c344a7890a129a414c14b105120ee15e838f05e51ee63dc81aa8aeb1cbc43a41f18aea0f5a078c3350d15000e07881f1000511ce50b84728d371cbc1c8883a87e3136c34d41f983f217121f5c3eb07e125b6160831e929f13a433d87c48a1710dc117850a8f9f09ac3e747c9929e040a37bc29b021a119c139816f0dee25dc39086bd00fa12144f587c8916f25b428c47bf8e5e0e443df46ab89761aaa2d2c299133201842d248a5935622944cd487587221f52361c3c10d851ee606d87b8843708e410d47f38506098c43a89b08f9f26ac45b87ce8f73013408342a18ade16642d982a10f7214043f941f5851e042c43f85bf03ea090251dc265133621cc46b445782de0a5c4478a2d0e421af40a58456947310ec2554a2b8466299a514c1971105289e2798518943b0f3c50a8126851b05b414646b58d6a0f5a0cbc09b032d282e14d899d023d282604d8a08862b14c418a49e393ea0cb408b49e18992225a4d7c3c1120d25c60f984e912e114f629e89ae92db12dc28d844912d9273e2998a92937f21c41f949af8b862712140c265050126b604480cc935309b442c4695811a022c34a430b830612d2183c30b060d26661e6899781f2048a4c4c263053d26161db89af133525ce141826515ae0edc15084fb0a0226a44ef48b588ce22d23d5c36506c21eaa0dac24d0369223604f81ae8f5b1eac3d783610f591106204844107e5062e0c5813e806300c4158428d851a22324b8c4dd0f8925be1e685a691ff)) (q (ReplayFast.packedGroup 6 0x48c1cf8a8f0a6901364ab8015839203bc026826d01920d740e480ef05360f4400a82a110f214d400480fb006613241e389f303de1ab4066405f84da2aa44d48008809b028c08e80c906ba0a6c1e8887911b6041c0198535078a143426481e1112100ce064835d07a21efa00ac26d01920d740e480ef05360f4400a823b0466291c4ab839f0a6a13a40048aa109920f1c4f084c513e62604009825503de236c02681af0fea1eda00ac0c906ba1cbc1e88391060a0724077829b022604340cc823b0466255c3b8853515421c9405b801502de11b4443401580660d741fb8009010e01fc3c78753002a017c2a4809484770724077826d14f107ae00481eb01f709543dc40c981f6032443c894e81f707240778703151903c619b838481930cbc0e480ef047603c404f80c901ea149c1c9867e81eb09d42318a4d098e13042428459035e12942128a108193027c14d8a490e6a03ec07a8719050a032450e8023004208dc0f48152858f027c14d88c7111a0a2e0d588a9114e10a446440f184760a2c07842a1813e0a6c086816f04e61c2c03d87210e2d0a2e0e4870301dd0a160ba85b684770724077860d065e261c2ec828506fe08ec485428587a2072407783cf0536283c14283890a720dcc3e282c705422a4a143ca4d098e1304242845914862842142c32f04ff09d452681c901de131c260848508b228442318a4284770cfc53541f183e2180403b80ef056617f443c87b50c09045630d861f0e1a1882077c27f10f203ba045c08b0ba103be13f81f10c0201dc08a823b0516277c1db80ee8477186431082850475045608a835d07a21ac4297869a822b0a1c2fe40ef8c0a03bc08a42c7866e176a13fc60103e20b1c1c5861306620f4413f8505076a1822198c33104ff09fc26f438b84fe0e0c27a42c78c0201dc30d81f105160e2c32683b707060b1a1c5c3d10716192c28283f10c910e2e1d984de850f1844143860483e307c430643858bce178c3e785dc83e307c4546832f066a29dc43c86130c0a0edc4cd85c30b8a16d429f83850c16079e19f82bd071622dc0f3887b04d50e16114838487270a8434641f1865e01dc15981f087130edc30943318766182a0f8c71103e10b1e04989ee83e30cd430080770cc60f442fd8389078a0cfc32f81f107260dfc163891d057a130c5038330872709fc232438983e2197c1c98273151a26d403d838887272a9c26d861f07ae166c2d185b50a821aec54d869283e30f442fd861b08c60f1c55381f1076619820f8ca8d072607c42304527876e1a3226dc3b707661a5a232c4f50cd1118613f8a510c290e161c284b913b90fc61da84de86670f1415e833f123a281c16384c3066328644df4185830a060c18f429d8e320ef4067407780ee1802132c3ef150501de03b860284770edc26f41f78b420c9455541e1874e0f1452f41738e32033a03bc077151a181c4d885c50b8e15a42b1832f066a120c14a826d14ee184c43c82a90c0a088426d89f703ee17fc11d8173114a182a0ebc4d90d1506561d68a4e82e701ec23389ba80ef180c3008077151905b626c83f080ef0cd4197816d04ca119403b8ab104ea0f4403d83c9112e21ec4da8a2306421184260833103ae07841278173074e0fcc19984390722065440c4265853a184c30882650dd6172c2a0823111f10a7614e83d10a7205b4197827308ce2b544da84ab02e624920b6c32f0a4e17fc069816d10e61814396808904f5149e50785ff10e61812227c44f0add147e04d81970e3225b228dc0f310b50cd619a861082e305c42db450987061832282c275099229f42b644df958e2a442cc447b80f6119c472887a88bb0a644cb4457848a256a229c04711ba0c8a228c04f02050ef602d805900210ee61d08122872709dc03d846d113a26d41c4c17106bf033c0658059015d0cce086886d066605c450a433381be065c09343319316021c3a7819080ef01dc46142fd82b620320a2c14513610ab628286ce83031c640c0427b8532282413d811e818f18f419280c6849b10dc117824c85471fd4471888c85132124140c497109909ee07987190195093640d89910fb906fe0bb88ac83030c7c19082c906020042098c933043d045e26c89a7146502461268255037e004a046c1350fd1000e001809081170234045861681230244304410b89b2279c2c489aa811f12ec13488f080db17f40778604800701b43078331000614cc400400380da0cc4001860f0a660abc110849507c60dfc058829d0216044c14a888507be25bc09882ad0afa156413684350b0e0cec309860d011e13644c9850882171824307806d0662042c29982af04420f8c08b89cf05220dfc1c78180822f183c0368331021614cc1f1827b04da26842be82ef022e0a24067427b8502184a085ca7513f20a44085864f05461872085c5fd13f20a4413d86d708a6057c4dc8533055e042c35882348217042c53a82af046a284421c84a908f60bf41af84d90a56171c2b183330c5618dc4fb864286670ee4199435f8c7218b4322809302da1d42199c4d9067a268c295426b84d617fa151c6350f6a190214fc2690c050a260058061015d0a062fe828f0c1a2a1c047406d80da181a0fac6e5138901b6198860f000601b40fa82890502246c30642898be207d430586bb0b6616fc386860d141e266c30241f58c26) (ReplayFast.packedGroup 6 0x240014225801215ea109c009070d083e004833a83f3002434441f1801219920ecc0090c1d073e0048684839b00242eb41cb809e010417a41678de2059c35341b9871a28020d1c8c90361063e287851107e505c6004868e825b012c4b2411d861a1c3c3e2411787821ba2089c0090ce903861bf8116813f027c43281d910be13ec437409f896e16540ec88670a02218204ac8890b9615044c4408d88fa0232047c4d9051e141a03bc65b0013002403b812d151a023c2fe860d0e061804227800900ee04b42fe8a8d011e18340898603141e0474302408f813e2a3203bc1710c0e063c54680770c060cbc0f8809480ef2a340c781cb0bfa063c546832f076e023c4c289fd0976183430285b30b7216fc2b389d50c22079c03b80f701c217fa0c7c60104ce073a0b8c613066a181c53b832e822707e40b8401582de09cc370820f031d002600a800880ef01ec45a40098c062a3400481130c260cbc2848269076e01dc0d188b10d8216cc10985fc8013044c546890b00120cba0d1c509121618140dc899b044a068c2e141cb813e1c0c306411382260e2435a861282272a3419781130c160026004860d0396181c53b833483970cbc03b81cb0bfe21dc25f8610801301dc19781cb0bfe0f24004860704e227a454e40098012184403b832f03962af2089c32f07661b540e6859d0c0e14fc53b81130c210736130822b0d71068e2b28a5d039a247203bc601136601dc13381a31366090419a4267876e09a425d839b0a3109063628612834726cc03b860704c2120c0d1423b846a0aba119ca19064108b60208102844719bc09a8678840711b44ba41f9865e0a8404a41cb80f611b413b889c813f0cd4004c009002a072c3014009865e072c04f8a770712073c301800903e301ec25a41cf82e2180a04fc3d10bf60cbc03b809f0196180c03d80948397072c1c184d9045e23aa0e5c1cb065e29dc30941cb8a46181a0bbc46710f605dc03d897683030f140c041c9852e281208ec261023906de22f8a3882ef11ec4f64171839207c20a1c07502e104be10184e081af043c06b411f8c7a0c9406740e184ce04d411781cf039603840db89fa823b09f41114113897a142a07dc42d127d028e241847d0bdd025600a83d3001202540978014812b0cbc0e481f1001200541e885fb0e06027c19a827b09d2025405187f10141028e27482410145039e4648446801307240f88a8d02261c0c43c8781013e0fdc0668a31156a00241bf81df0e5d00260e481f102262a3443c870308de0e8407d86c50f0200241368863013e0fdc0668ab50526043407686ad0c1a136439382211342047446780e7093e2ab40d784b7028605dc323811f0c4d05de0fc83fe823b136427483d107221e3408e858d0b8a0cb4292411d86560db207dc1c903e22a3443c829302261c9c0bb87030f0213a42378395073e027c13689a110c604341e882c7054614d407d811d12e613a433d8838823b1cbc1e380ef08e503ee07d800907ee0e4426483c7031607bc07286ad11b604743ea41e780ce0472089c1130bf9047e2d58ac0822708cc136822d002a044c0e483d103e2184c55985ff134221e413585350c0a22944cd860b0b8616d42cf860900ce079c08f422d845a08ce00a8113056508b60e481f114ea0cd20cac3af032907ae407874502c2210200ac32f002a0e0c3068335002a07ac1bf833283d7242c00ac1eb071200542fe83d70b32084e2df887f13c507ae13f833483c30a5c0a4846a83bf0d0c265411f820a216c08e406782ea0264180807300cd04761de80cd019e027438c410790e2122207ac9011549039e4ff80e681e3205c39d8169105503be15e82f081cf0f140e881df03161b64208835a8193234449f406b80461f6202fc74914ae2112019c05d033628ba00ac01501920d7408681c901de00cc2ba86cd01ce017c447806b013e2824243877705b60cac3e8406b810601ac30440e780be146c15e83c50536028426183410fe20d6c0738a0b133a03e4109856a816f29843c340a387a20e44397886a8143121c50c8a39094d00ce01981c901de028404f887481430724077810d01420f4443c84ed111e00cc29c827510b205d455a88748143032402fc35d11f900ce01983d100be21e4050405f80660f4402f80a18a0a14e202fc1c901de00cc00a852f053602dc04f86f701920d7402f8a3715420ee4476405f802a03241ae81c901de00cc297829b016e028c050809f0dee04340788917133a26ec476885b09460eb402f819f0f6d03c601980c906ba0af400a81c901de0a6c00481231246128c17a88c70f6d02de064835d09d21f141e281c901de005437b829b1106047c1cf83a1016e033435682bd14b6233c1ad837f089212dc07883d7076e25c433e40f18b3616d428a822c816f0d741fb800900fe23b204ac09f01ea14e2019c033039203bc1e880150a7209d42318286806707240778033013e005437b852f01e100ce064835d0e5e0f441c881c901de0a6c019811f019a1dc4196832b00821f4c4b287ca8067072407780150dee03241ae829b07a2047c04a853904ea293426384c1090a06c40d788c9029600ca04ac3d10e5e0e4443c852f154202dc1c2404d918e0a2c0d74015802a1f1a019c23703d5005632883d10a76072407783d1002a013414d8033078a216c4ce80e70592)))) (q (q (ReplayFast.packedGroup 6 0xb8c3f0822505d21f7c06180170072015c0018545060a22ec19482b907ea1fa2112c2e30fc20ba43ef822504db030c3d94225892a08943f3849d04cf0ca43f4423f92ce08fa132c9c50b8616d413589aa82171eb4085885506ce2172085c36304cd01b6305860d00da042a12fc4830519026e04d82fa84bb154455f87c884b71b644b1818d117d02661c68098849b0efc509417d908e05f43b041d783ae206a0d5c8d1035502561418094844b005c1124245884a263a089c11312c108c64e381d882a7054c0ec407180e207620e6c75703b101de03b81cc845f0f541b183610f51047608e869c84531e7c1ea8365106108660b7826f0526097209ac2190269088e16588b88433126424d8846840710c402883cb05b5040e0208a310b52040a013c0270005047e08f87c0804f009c0ec86f305d6080a0ffc431119507f61c781d883f3076429882ae804f009c06741f583b214c41f141f18e86056440641d78932207a0d5c8c7127e06aa046c533011907561e681d883a71b0c0ec41c793b207620e1c4f90bfd06fe399819282e308c4114863e82a709d42968520825f013c4b2412b91fe17fa08fc4990f8503de19587cc81cb119c25540c987960762063c3df03b1026e02e804505e102662968476810b095452a40378102228411a84b5004f01ec001400b801622840b7826f052627e404083bf071e13440c483a3074a09740138357038e096a013c2c3058a074c0ea835880170e3c0058175004e0334067809d1236283416282bd0109009e48d808107be0a4c0058247055205d4082823510b60ef2005c0030102246c1ef800b020a216c0f3400b83ce246c04083df020a002c14989cb048a17d2005c3bf011a14cc14989f90102002c03380270042290400880e501b204ac01b8099071e0d5204cc0bd115e1dca013c38f0016033404e80cf0e3203640728293077e023429989f90256243401b83548017002c14989f9011a14cc1df80810196246c06780c909d2008455c80e501b20e3c11a802706a60bb404f402786aa2a14178400b85260204013800b010a02640a9408d81020a4c04d40818526076404085ad114202340b889f9018e21e408f80f7030204bc25d869083030994493412f8d5e17fa07bc11f0b5a246c23c85ff03fa1aba040c1d9018e0a4c10380f704de273c45584b10b62229c040812e81ef0234308887903b2047c06382070a6603da046c17103b20a4c4fc80c710f212540c080030782070c10381ff036602040df86f9023e023433741c383b206040b8829313f221e44508223049906fe14984270b62229c45489e5031e0a9c49e41b3835606fc0d741a7837207620c0c171045e031c26b8171114612ec2e2853f137905c643c860281ef03dc1f182ef0925031e0ec829313f2031c3094135907a125c41f41138786076207bc05f132228fa063c87903b203dc2998611018e0f7c305829f0bfa26ac4eb85b2818f21e4063822103b20f7c07b85330c22246c30184bb01a617f421b82ac81ef076443c89c10bfe03dc08f8603100204d437381d70ffd03de0ec89c10bfe0f7c289887907c603dc32e81710ce211c41cf811282e30a3c0fa88010ce503de43c81d91382047c1f180f70bfd044e050838f08f2070a07bc4bb0a2604d43fe838f08f1031e43c8297018e07240a482af10c62284122825f048e09c410c8707133e03b404485ff02e2069c08981f1158a12ec2aa85570b6a172445883bb0a2e276c34181cf089207e407b8180834f14cc0d386e7032219720d3c6770cce2b142aa85570b6a17241dd89db0d0e246c345417182e219e4299869108fa08bc40f419183662752063c2af052e21e4431824504e209bc10b82190296069c001806704da031c06680cb003e03fc2fc81910bfd09b629983c1019a22a445387f50166133c175809e834306844a94131852e04c2134c3090a9a1614107401b869e006a0c4c3970311086e235821a83df07bc0dd823684cf1eac42b426181ba040a12bc197024108ee1cc8958844f0e643fb41fd8d0e12e434841019096126c422409b888608ea038c4ff012e2b4c24a807103fa04040798999000613fc04b83bd01361ef41e087990a3e1c6416080bd063a24fc17f825905e907f613088b882030f7c12b84e9092a123c240810080e30f7c24a848f09fe025c569825704c222e4038807b019e0ef4079847f09d20406080814589b22132080c1450c8901c6086829504de2b4c27f809b055222e40fe8a1b079a0f7454a8227012e0c0c08080710ab603cc448823500aa1af41be81ee8203033c1de82eb1122040435e42618782000a12bc3df0c01092626c8a030b1e228a0c8c135022504ae46783a109a1041e1b7818f076102f61f383ec816723540834081821e020404e80010e32000a040c24905260aa4029844904ae043c124829301660204561819100fa28f438a86bf008e012402580bd145604e44bf805308920434130826704d212ac299812b0f6d09a6377805309361842133c3a5075623ec174848506ee13a44c0426180a611241d7839d063502ce088810d014e014c2248249157e099c36b82610166014c224876b0895099e086812b0d9102f635180bd000a1c52130c53313410906000871504ae09240298449032219aa05ec6a30dba02f4352422b80f6119c18f401b803600262c882128007) (q (ReplayFast.packedGroup 6 0x2cc00b40578e761cc401cc03d083a051a00bc209000611f417182e9060a02c44178743104e00e400b80570a8a22ec00e81e5018508260628003092a0b9c176847d01661e14195882e816707641e0841f016507e60ec80cf05de0bb447741f58c1a13a426c88228217183408284e9021507be41d81d882af00243d8815702c61cc20f2c0cf00f624aa0f1c5a115122aaa0e7c2fb0db227220e6c9ad13e106fe194832b103e165c3be419d89561edc40a88f48323200c0ac873881332654462814d05f10196032809883030d1434c417b905e1e9c1b1883681c314b40708230825702d43064107871a041c30640978532282413d881d012e03cc14e410780060e3c05a852d01c3118c11d896305d212aa05ac60b06ba002c309870d0c0d02b63ad80b50ef9024e1178228811f0cb4194876e810307bc11c4077857a0e3c477407186ea231c10b406d812604aa026c2630bfd00de180835e8017000c0058a770c26002c30684d903b214cc01b82ab153d00de001800b14ee183426c81d90a66180c25d88510302214a005c61100160ce42e6400b806e07640268ad30c2211f403889f50b8a171c2c68563033a01dc3008081001601b432c864706d61952036c17b04d601b203bc1d902be14c40e681f9096e0f8c31c822106fe023a038c1d9009a2b4c2fe403783b2013456985fd0c1a0764001803702be14c418a81cd03f212dc1f186230442038201bc1d9000601dc308847d051e013456980ad00e200dc03d848f01960d7c0678065022e0bb445940ad83b2000c03b804d15a6002c2ff807b01960d7c03288ec80ef173419c861080e318bc132862a809b1834308800303b2013403b80ad00e201ec22980ca815b03b40f180ed0116064419c85ce80ef0134001861103b201dc29880ad0522041c229848f01da06fc1d083d903ca097447681ce83cb033406581e512c60bb409a41e5817a0c6411f41bf809a000c30881d900ee14c40568291020e114c247847d078203b41ee84d1039e0334065822d05de043c06e813506260ec42fb8712820f0f040868071079a241c26889a513a60c8423a83eb017a041a056c10507ee0a5403883cd11cd013630881d901da013403881e2809b079403b81d901da04142a8808101ea097404080030a621844026831f057a06fc43480ac809b0a4c026808107d60ea405e825911aa2aec53381ae83cb00dc0f2810501ea226c1f284b107f60524120821883cb076401b861101da078e1e684d1039d01de0ec80030c2201dc08281e30102123c23e884e83c7184407681e2815b0924056866083c70f8c1c781cf867206fe12485d480ef01c43cc80768357090c4984109852e05bc52040e9837e0c7a06bc0d701d20d941b3878881d31adc3b140d78f161e341b1876681730c6425182fa8133018445f407f82ea05bc03f403589661392004c1d900121f8400180b90fca0b7c21183c101821fbc10e82270635002606087e300121fb427987eb0fde02e43f2893904cd002605c87e50842006c39580c10fc6092c36980090fba14040ae87eb0fde1f5c20184ad126e0fcc01a82df02120de40ec8211041a2324296858109a606ac44981e5049900d605c87e501821f8c00487dd0fde14043f5893904dd00263f780090fc202e43f28035080a24d42508266806b006c06082f2801302e43f2803500361cac06087e305be1f7c04c87eb05760d34004409981721f9416f893703b2035c3aa809912a9035e49b83bf12aa284c04c81e3112502e600d80c10fc610d428184f70fba1fb413880c1086a0be400dc01b05da1f9406087e3044a02e43ce801b05c21f8417687e501821f8c13384fd0fd613dc3f6820909cd02e600d82e10fc20bb43f28417006a03043f186d105a613f42c187eb0b26084c28184f70fba1fb4496879106920d2c193401b81821f8c05c82e70fca13f43f587ef09ee1fb428187dd006a1f7c00d879103c60dc4022824b0ff624bc49d81f5054a08d448a808107d203a40018ac901ad02e63f082670fc2030417881cf0fbe00d43f187f90fce02e43f5850109e60ad43ee87ed0af2253447b89030fad02e606080b905e1073e06087e30836106420e87ed0fd21f5c4a687dd0a021fac05cc9390fdd00d61ae80c10fc600d43f2827309ee13f43f687eb12be17e407d826e806b03043f1838106ba00d413682e705da1f841b083630fda1e7421081cf00060f1413e87dd0a021fac4af8266806b03043f1835d04ea03043f18003060a0e041ae82770f3a0d8c3f082e705be1cac3ef8035002e0adc2bf854700ae02e4226877884ef03043f1800307820d7413b87eb0a021f741048907020909de1ae895484db09cc06087e307020d740e78003057a0f1413b842104da1e7413e87dd0a0225543f5426d81821f8c00183050702073c15e87df0e56005c15b857f0a8e00d4136805684fb237c10484eb06a909de06087e306ba09d63f6895d06c21e7425787e084e703043f1835d0fca13dc27e85030fda1fac3ee88d9139109c64a189c8844b140c3ee40c1818207641c682710ef20cac3f088c7044a2722138c27104e61f82138c225018209c44e4427381820894134c9c903b20e3446340c1844a1f940ec838d0bf20bac3ef8a3d0eb2030421b8268818328f43ac80c10f6509c62cb826684df099c3f0422581860bbc39540c38f66) (ReplayFast.packedGroup 6 0x1d3451e80b1038e069c2fc820301bf0764068c8250153056c401402980ea008c134809b00ea00a417d82bf063212942428379039d026e03a8023013609a403a80230152026e17082e5003e005c04d40c984ba03ec21480a1087d02fe03a80230153071c10189c880fb031403e407585be108c062807500fb0fcc4388455087901d617182df00d3100403a4029805201a4211845b05c601d2034c07b00d201143a640759246071a034c029004609a417d402985c2008c16f80c500fa01d416e82bf062200a446389c880ab17c42f640298192299416b818f13d5008e062805500460b0436c8029062201d403480c905ae27aa034c0230db200a40c1807b063209ac0748031112e2a0416082bf05ba0b8403480550152043c49f8681017e08dc0bd88c1090a022a05fc0e50962123a054c429094a04d4308402980461b6415f80a905aa0b6401440a9818a0fcc22d8ad08053008c13580e905820b74170806912ca287c01440a38a6e017a014c20d0db200c42098a8103a20b0415e8055061e222c2338029001e050c1a3811103aa033c05586f9005b17c43db4029912e0044014829102f500a6062802901ba04140ea83b08053062406f402384d603a406883e705aa0b64016802908920634029812d074e0c0405182fb004601744a283bd151208940de80df1116080408240a387ce0b5416c8029031a00b4218842d0852090402a8133059a0b9405186e313da076c054815f04ba2962054c12d07420824224823706fe033c3db871b0bc618342f885ff067a0a64091870901da05ac1b4858b0abe05fc2ef40a3831a04b418083a70892014c4b480a3047208dc09b888b040223cc00840a3939a1be430680a90d02061c05f823f0146136437f4029805a0c7c11a86fd005209441808141027e00440e8830b01be080412c823681a3090413580e900aa03141f9840d063e248c11a813b075e0344172810105b624fc09c88c704da06142588a2684db1034136831e8273031413580e904820fcc206831f12460344080893f05b60b941bc813904db033455f4139881a0c7c120807b027208e407281870d02123409a823e84830314120426b818a108c16f840707e6090617f8871031a04b2074c24104d6045c03d80e914a60b841144117844e08ea074c26b048201ec074845b08622aac113811684d709ac022819a84d7090417d8069155509061728101118e2aaa08bc23b008a0b8408b819a821f0fcc3b2813e81cb03ec0724001821e000438c824082cf059c060416584d600240b181650e7d09ae0048a8b0e6d099e062818f05b60fcc00682ff146906061a38110809b0604026426585de071a12fc2610006097c511846300ee04aa131c1d504bd0986064825f8006041c0e3404f84060b6c027821e81cf28640734193832625dc36e425b84b61f1212ec0fb0951096e37d879484b30a540824257820e090a053c24d01c5012602480a6849b041c00b424b852e06ca124c23908d608da121c0fb01c5071613c81c4832f040c0cb822c80431b7c3568021053203cc51440c7818a0c7c18e84a30742031a11fc6950bc9039e1f9848501cd083e40581590e81076610785850039044606281111131070e0c981c280cb01940ec407780ee076204bc09703b1041e08381d881c303840ec423b84b60762101c20303b1023604681d88207040c0ec423592c60762117c25703b108a647781d88447088c0ec418983120762113c22703b108964d781d8822f045c0ec42198b4a0762109c99903b1084645c81d8841b1b1c0ec42098f3607620fcc5e903b107363cc81d883831e5c0ec41b995a607620afc15f03b1061e27f81d8830326e40ec417b92320762090c12103b1049609281d8828b241c0ec412d917e076208cc3d903b104061c681d881ff14b40ec40fb8a660762071c3e303b103561f081d881a30f740ec40c787b60762062c3c103b1005e00b861081131124029849300be008c4e181bb031501e626a823903ad01ce0ec80ff0301006642783291065005e0ec8003078222e400b8019019a01cc17a812d01f6183423e814480e7000c00b8019019e0c6409a849500e6031c247407380060064067831900e6033400b8135025a125430685b10112126c378882b0dde210c18b836700f21e8a044c31900a620b437a8849062e0d9c3d28079808e0982039c1d90006005c00c807307b20402039c1d9019e033417c89d905f6012c1e5831912ca04d200cc1d9000606e400c82eb0c1a0b8400b8495086e20d4415811906c216c4421401983b2000c0dc8059002e006411382f1022e096c4b288c7001211f4044883e8033076400181b900b60b9421b860d002e1254039860103ce034403c882b104a046419582d1059e16c43c18843018a165c26e8367063e1d7c40487a3030e00640a380d5108215743c9854f06a2038a08cc82b016f0ca441f408989320bf203cc1d9047602dc06288be80e7076400181b905ca12540cc8481091e213c240800b092a14dc2478027105e0cac12f85fe802f000c0fc81d9000612540398209019a005c4ec89af0796113423e82f3057e1834044806f00f1022624a848f064605ea03cc1d90006005c4d789d90796183410480cd001601ec03c8ab90c0e17f453985c90aae0a0c23e80cd0112073408c85ff0c0a03b404a81c10bd5005e001849505d2))) (q (q (ReplayFast.packedGroup 6 0x7421384f10e8d008602f82a50145003e00880070e760bd400d800f003b0ca43a14013892a0bcc17a800f01820034013815900d5003e3fc88fb0e82202c2038159018500160038001047208dc14b86db037621f400882f5000a0c7c495819905e607cc18280c1032200742bc849100ae18440ac880b092e02cc4064005800208e411b8297000e1b6c0dd887d04420014067871b0bca17fc04a85d2801b07c40604005800e00440f782f3000208dc11c81bb052e0bd42008935043e0dbc36d887d018a24ac18983b1023228fa000c029001e001c0088005002600340a58149000200dc01086108027001c00880130856052400080370026165c12280090e3a058c1958816806f0bd41fc8164804309144b386cb0012058c537400d852e2aac0ab81c9035a101c21088c8800b00142478029002200840ae806a800b123c003801103de00dc0378a21001a001401d84d50043008440b403b81d6298a01bc48f0052001c00880f10c22075c0b480b68053001c0088029091e001c00880290026165c06681c10be21c8a014c743004f0ca439d4013955626340ab400f82e2003c008881700260086194881e8027004440b80071026004c1748045080e06fc0ab4013837e2aaa007c171000e004440b8329103e122c0a788fb1555001e0628013001e29fc00389470422040c090400f802607540038011018a0514014810100b60bbc1758037001e11740a6802701b6008411b8951030e0a54274848f147a10cc18f812d08b60652010c0c5028a040402d803701b6075401082eb05de168401d8a3d00f6049453481f680770434065831f0236062a013c1cd0372048429b8237147a009c39e85a0806f065c11740298026001c0e980c5028a025c17782eb029a08dc11585a10482251440a83e71225007e0fe80ee8027069c0098059003e00ec0038011018a03840148a3d08a602bc01b807712960bac233881504861834012880712520f52014c1a7003e004c070803b000e0044065803d00f6041c17880ef022e0c6425285f3100e1834012c601022a01b41c0864a8027001c0d3801f0076251c01e860d14fe08b4008803f004a0bac5338029129225a436c85f1002500fe00f803b0022041c178403d892a0c1412e80fb0be6038c07281b705d606744a285f901be02ec3bd403b85da006a01cc00b011617c43b6401f8072069c00b801f0076002c2f8811e8077001c2474039802e001c4a38011047e123c3c283290efd00de01b812c803f0bb41778229003e0bbc00381a7002228f449a801714fe183411680298116035a00fc2ef05da01a200dc439087601f2009c76906561bb2003c00705d600a4003801b003e019c00980250022015407783bd014208dc07f8073025500a6003801b003e05dc36c80550b420bac15e82bf0142121407f84a5099a2864217809e803f005c00dc007004a0044533805d14960bac15f81af008212140d3860d0126092c277401380260056046801680270a4c00380250022299c02e8a4b05d6004c02081b306f6002a003c01100aa0bc4080800b000d004e07d80a0800f026c008805505e20404003831f003e28f43a68a67035e072c00989490261004e11b8171102e0cac3be40078136004402a82f1020206640038013008600fc014819b0536168411b81f3002a091c0ee81ad0036127c050401b860a006c068801d0af2124401c815b101e16c42788810802b004402a80070136010c01f819b0b4208dc0f98a3d025a0eb403280130052005449d803b03320c140408a270882018c20a8075003600742bc849100d6056c0a3803d105501ae40283291019010e008805505e2001c009809b03fa06ac0218237052e06ec03c805d00d61024266851d011101e6008805505e204040038043046e06bc00981cb12920782021c0070136004402a82f10202168440a819b021205c40fa40138472078a003c03b002201541788101013618340fe80430e9a04b41d08007012208e426a80a900f2091c0d8801303f611a441080ad0b5d01e6008805505e2026c02180a9047204040cd85f90e9a04b41d683a1017e049c03c8aa111a6068410540bf8be2094a054c4d50472040414b81f48123010c49d819b015207b40f48409002602443a540a9929a08dc14b8205024e01262f8825a800f026c021874d025a0e8453380071276066c01d801100aa0bc408081fd0092165c0cf81a500f202a411b814b02a902a61d681ed0812110426984cd085e05c40a981d702da208a03cc07904be184201cc82b0072202204dc01100aa0934178405585da0154022809b035e238421282970345026e51e812d0742099202ac40112460992022c485016500a60328880804706bc14b81ad04aa05d444a88288023004416e82e1017d0046014801100aa008c02281a7118d01d641280a90035015621182df12ce0c7a008c02900220b7c17180c6802300a403a82bf005e0b542188010805f03141f982ff0465004603a82e100461a8415e82bf00520044511897904cd0046064807505c2008c3948239156e1a8415e82bf00520b740fc84cd0582286421682d90022003c1a3823d03aa1144124802f0fb500463948ab70d42004404d823d03aa033c02a409b846e037406c8457010101d60148023063e2abc022c9c9025a0b94113402980460c1403a809b092a00a402282e105ca) (ReplayFast.packedGroup 5 0x93400d8015044e004c2238019052e06b40a581130332000c0d380048037007c00c82970022033412a819f010a085c1ba8003003a0be200ac013044e006414b80150022033404e81ad0296005c00184a5087608c4073817302ee0712009c0e3003e006414b8011019a004c04281ad0036109410e401f849a00540cc8017000608c40d380050471006600c80150022033448f8237000600760f28156803300440678017094a12a4001824d0171004600b801905de089c17680a70946004200cc01f0032016400e82da803f0064053801701fe000c00f812a803b0fbc00080028037033c17c82fb0056231c20582228027004c00cc1a70005004e06680cf008e283418c8002802308d4001400f80060934112400d87fa0002003c24d04850016001860d0c02079c0ef80b4800300440038005001a003c0f782f305f2101416080130162204c21e806f0002285c36d823700321b6400d80230156022c2a1401b846e075414c824901f203cc07e8180803308dc0628a99028a02c405581290aa5004e009800f002d004e003800500220bcc16082f9080a003c00685e508fa204c0378001101a1d0c42781590a6e002436c82b1112d003e003800500220be421c82f3080a00bc18880e707e6286416081ef001a031410880e309ca128407f8447021e103c12a824f048e003c0408013010e0922009c2f914e22882007c15713a20262006c1a7001500160038011000a0bd4080800b001a0014003800f005a041c0008237001e0404006860d002208144908048801f075400380050022138c0fe80c501aa003c000866d046e0a64109812306de0442007c1d5021a0afc00380050022138c0fe800f08ce1b640b28167046e08f414c836f0245003e0028007018a1294242800f155608dc10c894b0425003e2cb842b02a20482006c107000a001c06780cd063201ec36c86111392165c09a4005801e0ba400c8001046e0014003801b0fea1844006820703fe259c144400d800e0044006844900250036060820f092e003200dc10101a50066080800a800b003c1228005080e003c21e88fb0c22040421080d30501003e174801a800b18440298011092a003c00c8005105a20f420388fb0652211a00cc10100160002002c18d081a001c36d8011003204f436c86e3027e076c17a8967020204b405e815f000a08dc0bc870903ca029401c4019802211b400e87f90202002c29b8018803b001c00882f510562a044458329065620fc34081a9091d003e24a800f00a6001c008843502c22aac17a880b00621b6454088970042222a007c1fd000e004439d8741081a003c36c82e908da116c39f84cd03d6)) (q (ReplayFast.packedGroup 4 0xc26a87ba801700141318261001318342f888fc80070014005829712fa1e8410a85c1095a00ca000c0050006002c11b82970472098c2f8800102de119c36488868003041c002800304c6069c306800107de08e411b81bb00160a5c2f88007044e071c4a0823b0012013c08e896b05f100260028263000e08dc2f8820711e9001e003800904c21132004c00b0382001400382e705be0b8c00585f101c6089c25084a3046a06bc2a985e100a20bdc18388cd0105001e083800504c617c421d800b01c612840038009088a2a8c48082f3044601fc35f8297001d002604780f70ee9001e002826301c612842f88007000a038c25184a10016111455182f303261ccc2ff81c3065205f40044011800a002c14b88c7002203d409781b500e10046463800b052e086c488842d0069003e11b81710215002e005800f03a6000a007c00f00060894005400f8c0e003c0fe86a9009a02d2006c0050b99002e0068101001600142f889b2801f0404306400d8006001407180fb015600342f880078eda0cb43e14005800a005c001824d034e03840718227093e233c0954005802203340678061001e0014057804b000e093417c40078026001c00b4013802203340678061001e0014057804b0a96005c001824d034e01ec0f780e103ca18340128908800b) (ReplayFast.packedGroup 1 0x300021842001c3390019000612b8261000600041318007000a004408382f8800b001413180088007001400082630be229fc130822d0016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15628 : (runProg 6 (evenMask 217) (s15628,get4 s15628 0) p15628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h40 h60 h63 h64 h76 h78 h80 h84 h88 h100 h103 h104 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4049 u12 12) u14 14) u76 76) u78 78)
  have u81 := (R (R (R (R Z4050 u12 12) u14 14) u76 76) u78 78)
  have u33 := (R (R (R (R Z4051 u12 12) u14 14) u76 76) u78 78)
  have u97 := (R (R (R (R Z4052 u12 12) u14 14) u76 76) u78 78)
  have u20 := (R (R (R (R (R Z4905 u12 12) u14 14) u76 76) u78 78) u84 84)
  have u39 := (R (R (R (R (R Z4913 u12 12) u14 14) u76 76) u78 78) u103 103)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s15628 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7567 u24 24) u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1392,(R u113 Z2549 113),(R (R (R (R Z4907 u12 12) u14 14) u76 76) u78 78)⟩,⟨(R Z295 u78 78),(R u29 Z1556 29),(R u39 Z2797 39),(R (R Z5158 u14 14) u78 78)⟩,⟨(R Z559 u76 76),(R u109 Z1906 109),(R u60 Z3068 60),(R (R (R Z6490 u24 24) u64 64) u88 88)⟩,⟨(R Z1119 u24 24),(R u60 Z2245 60),Z3642,(R (R Z7111 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7640 u24 24) u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1413,(R u113 Z2603 113),(R (R Z4935 u12 12) u76 76)⟩,⟨Z340,(R Z1629 u64 64),Z2871,Z5974⟩,⟨(R Z772 u80 80),(R Z1974 u104 104),Z3208,(R Z6780 u80 80)⟩,⟨Z1187,(R u109 Z2319 109),Z3763,(R (R Z7336 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7675 u24 24) u88 88),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u29 Z1483 29) u61 61),(R u113 Z2713 113),(R (R Z4993 u12 12) u76 76)⟩,⟨(R u40 Z368 40),(R u100 Z1751 100),Z2979,Z6154⟩,⟨(R (R Z933 u81 81) u84 84),(R u109 Z2115 109),Z3339,(R (R Z6824 u24 24) u88 88)⟩,⟨(R u93 Z1292 93),(R u109 Z2357 109),Z3881,(R (R (R Z7428 u24 24) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7721,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1501 29),Z2773,(R (R Z5066 u14 14) u78 78)⟩,⟨Z459,(R u100 Z1848 100),Z3041,(R (R Z6452 u24 24) u88 88)⟩,⟨(R u20 Z999 20),Z2197,Z3531,(R (R Z6978 u24 24) u88 88)⟩,⟨Z1348,(R (R Z2485 u80 80) u104 104),(R (R Z4759 u14 14) u78 78),(R (R Z7503 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7572 u24 24) u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1396,(R u113 Z2553 113),(R (R (R (R Z4912 u12 12) u14 14) u76 76) u78 78)⟩,⟨Z300,(R u63 (R u29 Z1566 29) 63),(R (R Z2834 u103 103) u127 127),(R (R Z5178 u14 14) u78 78)⟩,⟨(R Z563 u76 76),(R u40 Z1937 40),(R (R u60 Z3077 60) u64 64),Z6586⟩,⟨Z1138,Z2269,Z3716,Z7138⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7653 u24 24) u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u60 (R u20 Z1422 20) 60),(R u113 Z2613 113),(R (R Z4957 u12 12) u76 76)⟩,⟨(R Z349 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z2891 u88 88) u104 104),Z5996⟩,⟨Z785,(R u40 (R u39 Z1983 39) 40),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z6793⟩,⟨Z1194,(R u109 Z2323 109),Z3854,(R (R Z7341 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7680 u24 24) u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1487 93),Z2734,(R (R Z5003 u12 12) u76 76)⟩,⟨(R (R Z402 u88 88) u104 104),Z1756,Z2991,(R (R (R Z6302 u24 24) u80 80) u88 88)⟩,⟨Z979,Z2140,Z3373,(R (R (R Z6828 u24 24) u64 64) u88 88)⟩,⟨Z1307,(R u109 Z2363 109),Z3885,(R Z7448 u80 80)⟩⟩,⟨⟨⟨Z247,Z7830,Z247,Z247⟩,(R u29 Z1507 29),Z2777,(R (R Z5071 u14 14) u78 78)⟩,⟨(R (R Z506 u76 76) u78 78),(R u100 Z1858 100),(R (R Z3048 u124 124) u127 127),(R (R Z6460 u24 24) u88 88)⟩,⟨(R u20 Z1009 20),(R Z2211 u47 47),Z3575,(R Z7068 u80 80)⟩,⟨Z1354,(R u113 Z2507 113),Z4804,(R (R Z7508 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z7576 u24 24) u88 88),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1404,(R u113 Z2557 113),(R (R (R (R Z4917 u12 12) u14 14) u76 76) u78 78)⟩,⟨Z317,(R u93 Z1580 93),(R (R Z2838 u103 103) u127 127),(R (R Z5188 u14 14) u78 78)⟩,⟨(R u109 (R u93 Z664 93) 109),Z1957,(R u109 (R u93 Z3151 93) 109),Z6648⟩,⟨(R Z1143 u88 88),(R (R Z2291 u76 76) u124 124),Z3726,(R (R Z7203 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7658 u24 24) u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u60 (R u20 Z1431 20) 60),(R u113 Z2617 113),(R (R Z4967 u12 12) u76 76)⟩,⟨Z353,(R (R Z1658 u80 80) u88 88),(R u113 Z2933 113),Z6016⟩,⟨(R Z802 u12 12),(R u40 (R u39 Z2033 39) 40),Z3306,(R (R Z6806 u24 24) u88 88)⟩,⟨(R Z1198 u88 88),(R u109 Z2328 109),Z3868,(R Z7398 u80 80)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1491 93),Z2754,(R (R Z5025 u12 12) u76 76)⟩,⟨Z406,(R u39 Z1783 39),(R Z2995 u124 124),(R (R Z6353 u24 24) u88 88)⟩,⟨(R (R Z985 u81 81) u84 84),Z2156,Z3427,(R Z6936 u80 80)⟩,⟨Z1335,Z2435,(R (R Z4737 u12 12) u76 76),(R (R Z7460 u64 64) u80 80)⟩⟩,⟨⟨Z276,(R u93 Z1530 93),Z2782,(R (R Z5118 u14 14) u78 78)⟩,⟨(R Z536 u12 12),(R (R u100 Z1865 100) u104 104),(R u60 Z3054 60),(R (R Z6472 u24 24) u88 88)⟩,⟨(R u93 Z1076 93),Z2223,Z3615,(R Z7075 u80 80)⟩,⟨Z1359,(R u113 Z2515 113),Z4831,Z7516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7636 u24 24) u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1409,(R u49 Z2587 49),(R (R Z4925 u12 12) u76 76)⟩,⟨Z329,(R u93 Z1591 93),(R u40 Z2846 40),Z5555⟩,⟨(R Z750 u47 47),Z1969,(R (R Z3181 u61 61) u64 64),Z6704⟩,⟨Z1148,(R u109 Z2315 109),Z3758,(R Z7300 u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7671 u24 24) u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1465 u76 76) u84 84) u124 124),(R u100 Z2660 100),(R (R Z4973 u12 12) u76 76)⟩,⟨(R u40 Z360 40),(R (R Z1735 u33 33) u36 36),(R u60 Z2958 60),(R (R Z6056 u24 24) u88 88)⟩,⟨Z927,(R u40 (R u39 Z2040 39) 40),(R (R Z3313 u124 124) u127 127),(R (R Z6819 u24 24) u88 88)⟩,⟨(R u29 Z1255 29),(R u45 Z2334 45),Z3876,(R Z7417 u80 80)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z7712,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u93 Z1497 93),Z2768,(R (R Z5045 u12 12) u76 76)⟩,⟨(R u65 Z441 65),(R u100 Z1801 100),(R u63 (R u60 Z3005 60) 63),(R (R Z6402 u24 24) u88 88)⟩,⟨(R u20 Z992 20),Z2185,Z3472,(R (R Z6947 u24 24) u88 88)⟩,⟨Z1343,Z2467,(R (R Z4747 u12 12) u76 76),Z7490⟩⟩,⟨⟨Z286,(R Z1552 u78 78),Z2786,(R (R Z5125 u14 14) u78 78)⟩,⟨Z555,(R (R u100 Z1869 100) u104 104),(R u60 Z3061 60),(R (R Z6480 u24 24) u88 88)⟩,⟨(R Z1091 u81 81),Z2238,Z3632,(R (R Z7083 u24 24) u88 88)⟩,⟨Z1384,(R u49 Z2527 49),Z4887,Z7536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z7568 u24 24) u88 88),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1393,(R u113 Z2550 113),(R (R (R (R Z4908 u12 12) u14 14) u76 76) u78 78)⟩,⟨(R Z297 u78 78),(R u63 (R u29 Z1557 29) 63),(R u63 (R u39 Z2807 39) 63),(R (R Z5160 u14 14) u78 78)⟩,⟨(R Z560 u76 76),(R (R Z1920 u97 97) u103 103),(R u60 Z3072 60),(R (R (R Z6492 u24 24) u64 64) u88 88)⟩,⟨Z1127,(R u60 Z2248 60),Z3647,(R (R Z7112 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7641 u24 24) u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1414,(R u113 Z2604 113),(R (R Z4952 u12 12) u76 76)⟩,⟨Z343,(R (R Z1630 u24 24) u64 64),Z2877,Z5978⟩,⟨(R Z773 u80 80),Z1975,Z3209,(R (R (R Z6781 u24 24) u80 80) u88 88)⟩,⟨Z1190,(R u109 Z2320 109),Z3764,(R (R Z7337 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7676 u24 24) u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1484 93),(R u113 Z2714 113),(R (R Z4995 u12 12) u76 76)⟩,⟨(R u40 Z371 40),(R u100 Z1752 100),Z2982,Z6156⟩,⟨Z936,(R u109 Z2116 109),Z3351,(R (R Z6825 u24 24) u88 88)⟩,⟨(R u93 Z1293 93),(R u109 Z2358 109),Z3882,(R (R (R Z7430 u24 24) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7730,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1502 29),Z2774,(R (R Z5067 u14 14) u78 78)⟩,⟨(R (R Z481 u12 12) u14 14),(R u100 Z1852 100),Z3045,(R (R Z6454 u24 24) u88 88)⟩,⟨(R u20 Z1003 20),Z2198,Z3540,Z7059⟩,⟨Z1349,(R (R Z2486 u80 80) u104 104),(R (R Z4761 u14 14) u78 78),(R (R Z7505 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7573 u24 24) u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1400,(R u113 Z2554 113),(R (R (R (R Z4914 u12 12) u14 14) u76 76) u78 78)⟩,⟨(R u39 Z309 39),(R u29 Z1567 29),(R Z2835 u127 127),(R (R Z5179 u14 14) u78 78)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u40 Z1940 40),(R (R u60 Z3078 60) u64 64),Z6632⟩,⟨Z1139,(R u100 Z2270 100),Z3718,Z7143⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7654 u24 24) u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u20 Z1424 20),(R u113 Z2614 113),(R (R Z4959 u12 12) u76 76)⟩,⟨(R Z350 u103 103),(R Z1654 u88 88),(R (R Z2892 u88 88) u104 104),Z6004⟩,⟨Z786,(R u40 (R u39 Z1984 39) 40),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z6794 u24 24) u88 88)⟩,⟨(R Z1195 u88 88),(R u109 Z2324 109),Z3860,Z7344⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1488 93),Z2748,(R (R Z5005 u12 12) u76 76)⟩,⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z1763 u97 97),Z2992,(R Z6328 u80 80)⟩,⟨Z980,Z2149,Z3375,Z6833⟩,⟨Z1329,(R u109 Z2409 109),Z3886,(R Z7454 u80 80)⟩⟩,⟨⟨⟨Z263,(R Z7832 u64 64),Z263,Z263⟩,(R u29 Z1509 29),Z2779,(R (R Z5093 u14 14) u78 78)⟩,⟨(R (R Z507 u76 76) u78 78),(R u100 Z1859 100),(R Z3049 u124 124),(R (R Z6466 u24 24) u88 88)⟩,⟨Z1042,(R Z2212 u47 47),Z3589,(R Z7069 u80 80)⟩,⟨Z1356,(R u113 Z2508 113),Z4809,(R (R Z7509 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z7577 u24 24) u64 64) u88 88),Z35,Z35⟩,Z1406,(R u113 Z2558 113),(R (R (R (R Z4919 u12 12) u14 14) u76 76) u78 78)⟩,⟨(R u39 Z320 39),(R u93 Z1581 93),(R (R Z2839 u103 103) u127 127),Z5220⟩,⟨Z724,Z1960,Z3158,Z6660⟩,⟨(R Z1144 u88 88),(R (R (R u45 Z2312 45) u47 47) u61 61),Z3729,(R (R Z7232 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1440,Z2626,(R (R Z4968 u12 12) u76 76)⟩,⟨Z355,Z1712,(R u113 Z2934 113),Z6020⟩,⟨Z883,(R u40 (R u39 Z2034 39) 40),Z3310,Z6807⟩,⟨(R Z1199 u88 88),(R u45 Z2330 45),Z3873,(R (R (R Z7399 u24 24) u80 80) u88 88)⟩⟩,⟨⟨⟨Z139,(R (R (R Z7687 u24 24) u64 64) u88 88),Z139,Z139⟩,(R u93 Z1492 93),Z2762,(R (R Z5036 u12 12) u76 76)⟩,⟨(R u1 Z420 1),(R (R Z1789 u33 33) u36 36),(R Z2996 u124 124),(R (R Z6354 u24 24) u88 88)⟩,⟨(R (R Z986 u81 81) u84 84),Z2182,Z3460,(R Z6939 u80 80)⟩,⟨Z1336,(R u40 Z2450 40),(R (R Z4740 u12 12) u76 76),(R Z7470 u80 80)⟩⟩,⟨⟨Z277,(R u93 Z1531 93),Z2783,(R (R Z5121 u14 14) u78 78)⟩,⟨Z550,(R (R u100 Z1866 100) u104 104),(R u60 Z3055 60),(R (R Z6474 u24 24) u88 88)⟩,⟨(R u93 Z1077 93),Z2225,Z3616,(R Z7076 u80 80)⟩,⟨Z1360,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4836,Z7519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z7637 u24 24) u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1410,(R u49 Z2589 49),(R (R Z4926 u12 12) u76 76)⟩,⟨Z331,(R u93 Z1593 93),(R u40 Z2852 40),Z5694⟩,⟨Z767,(R Z1971 u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z6719 u24 24) u88 88)⟩,⟨(R Z1170 u24 24),(R u109 Z2316 109),Z3759,(R Z7305 u80 80)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1469 29),(R u100 Z2666 100),(R (R Z4977 u12 12) u76 76)⟩,⟨(R u40 Z362 40),(R (R Z1736 u33 33) u36 36),(R u60 Z2959 60),(R (R Z6122 u24 24) u88 88)⟩,⟨(R (R Z930 u81 81) u84 84),(R u40 (R Z2056 u36 36) 40),(R (R Z3315 u124 124) u127 127),(R (R Z6820 u24 24) u88 88)⟩,⟨(R u93 Z1281 93),(R u45 Z2335 45),Z3877,(R (R (R Z7423 u24 24) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z7715,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u93 Z1498 93),Z2770,(R (R Z5047 u12 12) u76 76)⟩,⟨(R u65 Z446 65),(R (R Z1817 u97 97) u103 103),(R u63 (R u60 Z3006 60) 63),(R (R Z6404 u24 24) u88 88)⟩,⟨(R u20 Z993 20),Z2187,Z3498,(R (R Z6971 u24 24) u88 88)⟩,⟨Z1344,(R Z2482 u104 104),(R (R Z4749 u12 12) u76 76),Z7495⟩⟩,⟨⟨Z289,Z1553,Z2787,(R (R Z5132 u14 14) u78 78)⟩,⟨Z556,(R (R u100 Z1870 100) u104 104),(R u60 Z3062 60),(R (R Z6484 u24 24) u88 88)⟩,⟨Z1095,Z2239,Z3633,(R (R Z7095 u24 24) u88 88)⟩,⟨Z1385,(R u49 Z2528 49),Z4899,Z7537⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7569 u24 24) u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1394,(R u113 Z2551 113),(R (R (R (R Z4909 u12 12) u14 14) u76 76) u78 78)⟩,⟨(R Z298 u78 78),(R u29 Z1564 29),Z2817,(R (R Z5173 u14 14) u78 78)⟩,⟨(R Z561 u76 76),Z1924,(R (R u60 Z3074 60) u64 64),Z6525⟩,⟨Z1128,(R u60 Z2254 60),Z3691,(R (R Z7114 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7646 u24 24) u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u60 Z1417 60),(R u113 Z2605 113),(R (R Z4953 u12 12) u76 76)⟩,⟨Z347,Z1639,(R (R Z2889 u88 88) u104 104),(R (R Z5982 u24 24) u88 88)⟩,⟨(R Z774 u80 80),(R Z1976 u104 104),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z6786 u80 80)⟩,⟨Z1191,(R u109 Z2321 109),Z3823,(R (R Z7338 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1485 93),(R u113 Z2720 113),(R (R Z4996 u12 12) u76 76)⟩,⟨Z380,(R u100 Z1753 100),Z2989,(R (R Z6186 u24 24) u88 88)⟩,⟨(R u20 Z941 20),(R u109 Z2122 109),Z3352,(R (R Z6826 u24 24) u88 88)⟩,⟨(R u93 Z1299 93),(R u109 Z2360 109),Z3883,(R (R (R Z7432 u24 24) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7820,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1504 29),Z2775,(R (R Z5068 u14 14) u78 78)⟩,⟨Z495,(R u100 Z1853 100),(R (R Z3046 u124 124) u127 127),(R (R Z6456 u24 24) u88 88)⟩,⟨(R u20 Z1004 20),Z2199,Z3564,Z7061⟩,⟨Z1352,(R (R Z2487 u80 80) u104 104),(R (R Z4764 u14 14) u78 78),(R (R Z7506 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7574 u24 24) u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1401,(R u113 Z2555 113),(R (R (R (R Z4915 u12 12) u14 14) u76 76) u78 78)⟩,⟨(R u39 Z310 39),(R u63 (R u29 Z1568 29) 63),(R Z2836 u103 103),(R (R Z5181 u14 14) u78 78)⟩,⟨(R u109 (R u93 Z660 93) 109),Z1943,(R u109 (R u93 Z3141 93) 109),Z6636⟩,⟨Z1140,(R u100 Z2273 100),Z3719,Z7156⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7655 u24 24) u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u60 Z1426 60),(R u113 Z2615 113),(R (R Z4960 u12 12) u76 76)⟩,⟨(R Z351 u103 103),(R (R Z1656 u80 80) u88 88),(R u113 Z2921 113),Z6006⟩,⟨Z787,(R u40 (R u39 Z1987 39) 40),Z3304,Z6795⟩,⟨(R Z1196 u88 88),(R u109 Z2325 109),Z3861,Z7346⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7683 u24 24) u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1489 93),Z2749,(R (R Z5010 u12 12) u76 76)⟩,⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z1765,(R Z2993 u124 124),(R (R Z6348 u64 64) u80 80)⟩,⟨(R (R Z983 u81 81) u84 84),Z2150,Z3384,(R (R Z6889 u24 24) u88 88)⟩,⟨Z1330,(R u109 Z2412 109),(R (R (R (R Z4733 u12 12) u14 14) u76 76) u78 78),(R Z7457 u80 80)⟩⟩,⟨⟨⟨Z266,Z7838,Z266,Z266⟩,(R u93 Z1527 93),Z2780,(R (R Z5096 u14 14) u78 78)⟩,⟨Z512,(R u100 Z1860 100),(R (R Z3050 u124 124) u127 127),(R (R Z6468 u24 24) u88 88)⟩,⟨(R u29 Z1044 29),(R Z2214 u47 47),Z3613,(R (R (R Z7070 u24 24) u80 80) u88 88)⟩,⟨Z1357,(R u113 Z2511 113),Z4811,(R (R Z7510 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7582,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1407,Z2575,(R (R Z4922 u12 12) u76 76)⟩,⟨Z321,(R u93 Z1582 93),Z2840,Z5231⟩,⟨(R Z747 u47 47),Z1967,(R (R Z3179 u61 61) u64 64),Z6664⟩,⟨(R Z1145 u88 88),(R u109 Z2313 109),Z3735,(R (R (R Z7295 u24 24) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7667 u24 24) u88 88),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1463 u76 76) u84 84) u124 124),Z2628,(R (R Z4970 u12 12) u76 76)⟩,⟨(R u40 Z357 40),(R (R Z1733 u33 33) u36 36),Z2942,Z6024⟩,⟨(R u20 Z894 20),(R u40 (R u39 Z2038 39) 40),(R (R Z3311 u124 124) u127 127),Z6812⟩,⟨Z1200,(R u45 Z2331 45),Z3874,(R Z7405 u80 80)⟩⟩,⟨⟨⟨Z141,Z7698,Z141,Z141⟩,(R u93 Z1493 93),Z2763,(R (R Z5040 u12 12) u76 76)⟩,⟨(R u65 Z434 65),(R u100 Z1799 100),(R Z2998 u124 124),(R (R Z6356 u24 24) u88 88)⟩,⟨(R Z988 u81 81),Z2183,Z3462,(R Z6941 u80 80)⟩,⟨Z1337,(R u40 Z2453 40),(R (R Z4744 u12 12) u76 76),(R (R Z7473 u64 64) u80 80)⟩⟩,⟨⟨Z283,(R u93 Z1533 93),Z2784,(R (R Z5122 u14 14) u78 78)⟩,⟨Z551,(R (R u100 Z1867 100) u104 104),(R u60 Z3056 60),(R (R Z6476 u24 24) u88 88)⟩,⟨(R u93 Z1082 93),Z2235,Z3618,(R Z7078 u80 80)⟩,⟨Z1376,Z2522,Z4872,Z7533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7638 u24 24) u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1411,(R u49 Z2591 49),(R (R Z4928 u12 12) u76 76)⟩,⟨Z332,Z1606,Z2867,Z5797⟩,⟨Z768,(R Z1972 u104 104),Z3195,(R (R Z6736 u24 24) u88 88)⟩,⟨(R Z1172 u24 24),(R u109 Z2317 109),Z3760,(R (R Z7308 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7673 u24 24) u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1473 29),(R (R Z2676 u84 84) u124 124),(R (R Z4980 u12 12) u76 76)⟩,⟨Z364,(R u100 Z1749 100),(R u60 Z2962 60),(R (R Z6124 u24 24) u88 88)⟩,⟨(R (R Z931 u81 81) u84 84),(R u45 Z2084 45),Z3323,(R (R Z6822 u24 24) u88 88)⟩,⟨(R u93 Z1286 93),(R u45 Z2337 45),Z3879,(R (R (R Z7425 u24 24) u80 80) u88 88)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z7716,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u93 Z1499 93),Z2771,(R (R Z5060 u14 14) u78 78)⟩,⟨(R u65 Z447 65),(R u100 Z1846 100),(R u60 Z3009 60),Z6426⟩,⟨(R u20 Z997 20),Z2189,Z3500,(R (R Z6973 u24 24) u88 88)⟩,⟨Z1346,(R (R Z2483 u80 80) u104 104),(R (R Z4753 u14 14) u78 78),(R (R Z7501 u24 24) u88 88)⟩⟩,⟨⟨Z292,(R u29 Z1554 29),(R u63 (R u39 Z2795 39) 63),(R (R Z5136 u14 14) u78 78)⟩,⟨Z557,(R u45 (R u39 Z1873 39) 45),(R u60 Z3066 60),(R (R Z6486 u24 24) u88 88)⟩,⟨Z1114,Z2240,Z3635,(R (R Z7107 u24 24) u88 88)⟩,⟨Z1389,(R u49 Z2530 49),(R (R (R (R Z4904 u12 12) u14 14) u76 76) u78 78),(R Z7565 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7571 u24 24) u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1395,(R u113 Z2552 113),(R (R (R (R Z4910 u12 12) u14 14) u76 76) u78 78)⟩,⟨(R Z299 u78 78),(R u29 Z1565 29),Z2820,(R (R Z5174 u14 14) u78 78)⟩,⟨(R Z562 u76 76),(R u40 Z1936 40),(R (R u60 Z3075 60) u64 64),Z6548⟩,⟨Z1131,(R (R Z2264 u12 12) u36 36),Z3692,(R (R (R Z7117 u24 24) u64 64) u88 88)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7648 u24 24) u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u60 Z1420 60),(R u113 Z2612 113),(R (R Z4954 u12 12) u76 76)⟩,⟨(R Z348 u103 103),Z1645,(R (R Z2890 u88 88) u104 104),(R (R Z5984 u24 24) u88 88)⟩,⟨Z776,(R u40 (R u39 Z1978 39) 40),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z6787 u80 80)⟩,⟨Z1193,(R u109 Z2322 109),Z3830,(R (R Z7339 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7678 u24 24) u88 88),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1486 93),Z2731,(R (R Z5000 u12 12) u76 76)⟩,⟨(R (R Z400 u80 80) u88 88),Z1755,Z2990,(R (R Z6246 u24 24) u88 88)⟩,⟨(R Z962 u17 17),(R Z2133 u97 97),Z3359,(R (R Z6827 u24 24) u88 88)⟩,⟨(R Z1304 u81 81),(R u109 Z2361 109),Z3884,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88)⟩⟩,⟨⟨⟨Z244,Z7821,Z244,Z244⟩,(R u29 Z1505 29),Z2776,(R (R Z5069 u14 14) u78 78)⟩,⟨Z505,(R u100 Z1854 100),(R (R Z3047 u124 124) u127 127),(R (R Z6458 u24 24) u88 88)⟩,⟨(R u20 Z1005 20),Z2209,Z3566,Z7066⟩,⟨Z1353,(R u113 Z2506 113),(R (R Z4766 u14 14) u78 78),(R (R Z7507 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7575 u24 24) u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1403,(R u113 Z2556 113),(R (R (R (R Z4916 u12 12) u14 14) u76 76) u78 78)⟩,⟨Z314,(R u63 (R u29 Z1569 29) 63),(R (R Z2837 u103 103) u127 127),(R (R Z5185 u14 14) u78 78)⟩,⟨(R u109 (R u93 Z663 93) 109),Z1956,(R u109 (R u93 Z3150 93) 109),Z6644⟩,⟨(R Z1142 u88 88),(R u100 Z2279 100),Z3722,(R Z7195 u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7656 u24 24) u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u60 (R u20 Z1428 20) 60),(R u113 Z2616 113),(R (R Z4964 u12 12) u76 76)⟩,⟨(R Z352 u103 103),(R (R Z1657 u80 80) u88 88),(R u113 Z2928 113),Z6008⟩,⟨Z797,(R u40 (R u39 Z2032 39) 40),Z3305,Z6800⟩,⟨(R Z1197 u88 88),(R u109 Z2326 109),Z3866,Z7351⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1490 93),Z2750,(R (R Z5023 u12 12) u76 76)⟩,⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R u39 Z1782 39),(R Z2994 u124 124),Z6350⟩,⟨(R (R Z984 u81 81) u84 84),Z2151,Z3413,(R (R (R Z6934 u24 24) u80 80) u88 88)⟩,⟨Z1333,(R u109 Z2421 109),(R (R Z4734 u12 12) u76 76),(R Z7459 u80 80)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z7840,(R Z269 u14 14),(R Z269 u14 14)⟩,(R u93 Z1528 93),Z2781,(R (R Z5100 u14 14) u78 78)⟩,⟨Z531,(R u100 Z1864 100),(R Z3051 u127 127),(R (R Z6470 u24 24) u88 88)⟩,⟨(R u93 Z1070 93),Z2219,Z3614,(R Z7073 u80 80)⟩,⟨Z1358,(R u113 Z2512 113),Z4822,(R (R (R Z7511 u24 24) u64 64) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7634 u24 24) u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1408,(R u49 Z2578 49),(R (R Z4923 u12 12) u76 76)⟩,⟨Z328,(R u93 Z1590 93),(R u40 Z2843 40),Z5296⟩,⟨(R Z748 u47 47),Z1968,(R (R Z3180 u61 61) u64 64),Z6680⟩,⟨(R Z1147 u88 88),(R u109 Z2314 109),Z3739,(R Z7298 u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7669 u24 24) u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1464 u76 76) u84 84) u124 124),(R u60 (R u20 Z2646 20) 60),(R (R Z4972 u12 12) u76 76)⟩,⟨Z358,(R (R Z1734 u33 33) u36 36),Z2946,(R (R Z6054 u24 24) u88 88)⟩,⟨Z926,(R u40 (R u39 Z2039 39) 40),(R (R Z3312 u124 124) u127 127),(R (R Z6818 u24 24) u88 88)⟩,⟨Z1254,(R u45 Z2332 45),Z3875,(R (R (R Z7411 u24 24) u80 80) u88 88)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z7703,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u93 Z1496 93),Z2764,(R (R Z5042 u12 12) u76 76)⟩,⟨(R u65 Z440 65),(R u100 Z1800 100),Z2999,Z6378⟩,⟨(R u20 Z991 20),Z2184,Z3465,(R (R Z6945 u64 64) u80 80)⟩,⟨Z1342,(R (R Z2458 u47 47) u64 64),(R (R Z4746 u12 12) u76 76),(R (R Z7489 u24 24) u88 88)⟩⟩,⟨⟨Z285,(R u93 Z1535 93),Z2785,(R (R Z5123 u14 14) u78 78)⟩,⟨Z554,(R u100 Z1868 100),(R u60 Z3060 60),(R (R Z6478 u24 24) u88 88)⟩,⟨(R u93 Z1083 93),Z2237,Z3619,(R (R Z7081 u64 64) u80 80)⟩,⟨Z1382,(R u49 Z2525 49),Z4874,Z7535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7639 u24 24) u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1412,(R u113 Z2602 113),(R (R Z4930 u12 12) u76 76)⟩,⟨Z334,(R (R Z1628 u24 24) u64 64),Z2868,Z5798⟩,⟨(R Z771 u80 80),(R Z1973 u104 104),Z3207,(R Z6779 u80 80)⟩,⟨Z1186,(R u109 Z2318 109),Z3762,(R (R Z7334 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7674 u24 24) u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1477 29),(R u113 Z2708 113),(R (R Z4991 u12 12) u76 76)⟩,⟨(R u40 Z366 40),(R u100 Z1750 100),Z2978,Z6134⟩,⟨(R (R Z932 u81 81) u84 84),(R u109 Z2110 109),Z3333,(R (R Z6823 u24 24) u88 88)⟩,⟨(R u93 Z1287 93),(R u109 Z2356 109),Z3880,(R (R (R Z7427 u24 24) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7720,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1500,Z2772,(R (R Z5062 u14 14) u78 78)⟩,⟨Z455,(R u100 Z1847 100),(R u63 Z3018 63),(R (R Z6450 u24 24) u88 88)⟩,⟨(R u20 Z998 20),Z2193,Z3528,(R (R Z6976 u24 24) u88 88)⟩,⟨Z1347,(R Z2484 u80 80),(R (R Z4757 u14 14) u78 78),(R (R Z7502 u24 24) u88 88)⟩⟩,⟨⟨(R Z294 u78 78),(R u29 Z1555 29),(R u63 Z2796 63),(R (R Z5142 u14 14) u78 78)⟩,⟨Z558,(R u109 Z1905 109),(R u60 Z3067 60),(R (R Z6488 u24 24) u88 88)⟩,⟨(R Z1117 u24 24),Z2242,Z3641,(R (R Z7109 u24 24) u88 88)⟩,⟨Z1390,(R u49 Z2532 49),(R (R (R (R Z4906 u12 12) u14 14) u76 76) u78 78),(R Z7566 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15628 ok15628)
