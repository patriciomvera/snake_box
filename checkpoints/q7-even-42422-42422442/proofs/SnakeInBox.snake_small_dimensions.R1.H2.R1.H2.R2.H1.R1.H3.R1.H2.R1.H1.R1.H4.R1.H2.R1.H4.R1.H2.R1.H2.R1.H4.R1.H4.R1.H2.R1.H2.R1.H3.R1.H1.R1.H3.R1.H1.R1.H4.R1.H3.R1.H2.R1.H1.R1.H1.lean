import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s34226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 6789077440436839301140) (lf 57349)) (node (lf 130303739076749) (lf 1080980471888609364) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1080987063388209206) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 1130531060959739942) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 900827138327379996) (lf 134150485868566) (lf 9597722763)) (node (lf 134702591025317) (lf 109961632350236) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917328870719638) (lf 9371900864724097204300) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662515) (lf 1130534362313244752) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704687637) (lf 1144021519413788718) (lf 1071971067906097200) (lf 5704687637)) (node (lf 4094009373) (lf 123156845821996) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 9372081019704308629600) (lf 1826911) (lf 1826911)) (node (lf 8121131113) (lf 7231952413996934955016) (lf 8121131113) (lf 8121131113))) (node (node (lf 1400995) (lf 1144019869408149568) (lf 134156391448686) (lf 1400995)) (node (lf 44535120453701) (lf 9298239972726016966702) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 1130512367651176462) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 7674728317161321299980) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3260771) (lf 7231952420594004721684) (lf 1597587)) (node (lf 91276186993368266130636814) (lf 1144031961552699459) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123709085556937) (lf 131954281152576) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007368015970476) (lf 127553751547952) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112710479093899) (lf 1134996726765027356) (lf 7305793448880598712356) (lf 112710479093899)) (node (lf 93694038668630720082395158) (lf 9298275991627431346204) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 696393) (lf 117661971955796) (lf 696393) (lf 696393)) (node (lf 139104933028083) (lf 1130538762373087342) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 450583) (lf 1008913530995081268) (lf 9076689898154307928120) (lf 450583)) (node (lf 17114325167) (lf 9371954890327439704108) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 1062934733338279944) (lf 843877) (lf 843877)) (node (lf 1040507) (lf 114358336749576) (lf 1040507) (lf 1040507))) (node (node (lf 30239724199943) (lf 1135017068199903304) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047094345) (lf 9371846808334429126708) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642343) (lf 137998641790996) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260711) (lf 129751768203276) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3277173) (lf 7305649325995941199894) (lf 11074117765)) (node (lf 35737416622125) (lf 1135043456478969976) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 116561655005256) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374758) (lf 1130534360702631992) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9597698182) (lf 963864889196724268) (lf 828753594659766310) (lf 9597698182)) (node (lf 8120705081) (lf 7822230229749414133804) (lf 8120705081) (lf 8120705081)) (node (lf 1810587) (lf 139654083887216) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513108) (lf 5460875831733246869512) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3825377289) (lf 1335350) (lf 127556503011396) (lf 3825377289)) (node (lf 1630403) (lf 1135002771930923054) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 85221546786828) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703836) (lf 8707502790911056789516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15637880997) (lf 1117004870861127756) (lf 15637880997) (lf 15637880997)) (node (lf 8560226109437932765320) (lf 8855446060660679245876) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 1130504671606538262) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 6125057700878335901710) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 9076626829067826954262) (lf 10134560903)) (node (lf 1089970077883973778) (lf 95667980976156) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002017000365523092) (lf 9150593976835685220424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510795824) (lf 16845930564) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1225023080049508360) (lf 918841538044854318) (lf 891813885987192880) (lf 1225023080049508360)) (node (lf 1564827) (lf 8855301941074556616748) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 9372062998708729348180) (lf 6241820749) (lf 6241820749)) (node (lf 140204444672215) (lf 81372987424776) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14832345229) (lf 918839888039215168) (lf 135253218738246) (lf 14832345229)) (node (lf 8412670172895966150788) (lf 131953073193006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1130538755796418572) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 6125057699778824273932) (lf 3326211) (lf 3326211))) (node (node (lf 15772016811) (lf 16107044931) (lf 15772016811) (lf 15772016811)) (node (lf 100344827885064449117683724) (lf 13690830902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15772246187) (lf 137999715532836) (lf 15772246187) (lf 15772246187)) (node (lf 3178821) (lf 7674674275065304383502) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 738671705970737172) (lf 1138821)) (node (lf 1062944631225090188) (lf 1135023665269669972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 1117024657037197366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823949) (lf 1130534359494672422) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 10469531676) (lf 9002758795676143108132) (lf 13624270987)) (node (lf 1098979476296319140) (lf 7896125283639350624284) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 9298122895628379537484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 16846028880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626117) (lf 900818892459933748) (lf 15570108464) (lf 99516339626117)) (node (lf 4362592311) (lf 139649520484396) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 1130480481410842632) (lf 8523604055) (lf 8523604055)) (node (lf 13872496543863466164280) (lf 7305793433487435923464) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10773348927599370608674) (lf 13423108168) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5436416071) (lf 12080037940) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 1062934733740933134) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 7674737324360576057356) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 107762072190996) (lf 2483101701)) (node (lf 131403384971431) (lf 1117015865977405536) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329734856) (lf 8855392024062220468288) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826572574827) (lf 130852286480432) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552835717) (lf 1144000075715338268) (lf 9076680879959936892964) (lf 112711552835717)) (node (lf 93696104730989123407757334) (lf 7379481350381815316524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 991329) (lf 139652204838996) (lf 991329) (lf 991329)) (node (lf 139104664576181) (lf 16375832692) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134634630) (lf 1116991674574110772) (lf 127555697705016) (lf 10134634630)) (node (lf 11806208975238779568176) (lf 810743594062610478) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 16845438984) (lf 1892581) (lf 1892581)) (node (lf 2089211) (lf 129751499767816) (lf 2089211) (lf 2089211))) (node (node (lf 10847144907794593103878) (lf 1144024264971190339) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614661) (lf 9371864822732938641460) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487820872) (lf 1130512368053829652) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391789) (lf 666610813397794830) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 7231871356900223533078) (lf 13221798021)) (node (lf 62126769446959) (lf 1144050653250650179) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433429) (lf 136352864600136) (lf 7852433429) (lf 7852433429)) (node (lf 1144046262788341934) (lf 891820488761327684) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95667109314694) (lf 1116987276527599660) (lf 7231952430489609371686) (lf 95667109314694)) (node (lf 16711688377) (lf 900814488306368556) (lf 16711688377) (lf 16711688377)) (node (lf 1826971) (lf 8265105231896812109908) (lf 1826971) (lf 1826971)) (node (lf 9298262528114529304756) (lf 6789041405042750504968) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1261038683465875464) (lf 117653516083254) (lf 134153572876356) (lf 1261038683465875464)) (node (lf 97926681115943860034904130) (lf 8855301942174068244526) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1130511268005314572) (lf 7315726437) (lf 7315726437)) (node (lf 115457101795695841518534718) (lf 666609713886167052) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127555698213028) (lf 1144026466477916236) (lf 127555698213028) (lf 127555698213028)) (node (lf 1663051) (lf 9150666023434607001652) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 1130512368188047382) (lf 15638241481) (lf 15638241481)) (node (lf 3359035) (lf 9076536752677232869390) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 8560181045397803286550) (lf 11208351879)) (node (lf 64325255864357) (lf 9150368772665060474908) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839052823) (lf 9372026963314640552008) (lf 5839052823) (lf 5839052823)) (node (lf 132507192074449) (lf 1130531063107223622) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1543675923) (lf 13087653934) (lf 1107986671322202160) (lf 1543675923)) (node (lf 2056371) (lf 7527172396562072010796) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 9371954913417183887446) (lf 6241755165) (lf 6241755165)) (node (lf 9372063017957968363734) (lf 8707538817509052563464) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 157236471513110) (lf 12885450816) (lf 129756331606096) (lf 157236471513110)) (node (lf 98531217821732469624815622) (lf 8265096203806836424750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 698140415144149006) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 7231871351402665394188) (lf 3514795) (lf 3514795))) (node (node (lf 26941055131661) (lf 16643981379) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 15033172022) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478797) (lf 1130533259848810532) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342661) (lf 8560172033800502018062) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 91269397528596) (lf 1138823)) (node (lf 26941189349391) (lf 1144030866671910996) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436448841) (lf 1144052852273938486) (lf 5436448841) (lf 5436448841)) (node (lf 132507057627309) (lf 101165472088112) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3020005387) (lf 954870333855924252) (lf 882795691481890852) (lf 3020005387)) (node (lf 31339772796967) (lf 117658213859356) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272585) (lf 9298167931624653324364) (lf 6510272585) (lf 6510272585)) (node (lf 68727597867093) (lf 1130538761970434152) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954848892909928580) (lf 918841538447507508) (lf 16375513136) (lf 954848892909928580)) (node (lf 4228309039) (lf 9371900847131911159852) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 738675560167014408) (lf 17114603743) (lf 17114603743)) (node (lf 136905641238713) (lf 107761266884616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12148121765) (lf 954873085252239432) (lf 12148121765) (lf 12148121765)) (node (lf 4899528713) (lf 7822284277342989189172) (lf 4899528713) (lf 4899528713)) (node (lf 16577847527) (lf 1130538755930636302) (lf 16577847527) (lf 16577847527)) (node (lf 3195173) (lf 9076689873965052117004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 8707908119275567382548) (lf 2483200005)) (node (lf 131403384938639) (lf 1144037459110920259) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080987069898653896) (lf 9150666030031676768320) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13503584176538450182190) (lf 138005219033136) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 918828891447050372) (lf 864785697394393132) (lf 9002902910864219226148) (lf 918828891447050372)) (node (lf 3825655861) (lf 8264925065921484406828) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 138552827412566) (lf 761931) (lf 761931)) (node (lf 139104933028021) (lf 5460866824533992112136) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14362534022) (lf 1144013272338382900) (lf 7674737355146901635140) (lf 14362534022)) (node (lf 1441187618913452080) (lf 9150395804158429397038) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876131) (lf 666609718919331852) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347548) (lf 5534662810227242549260) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1035923583015338118) (lf 954875282128011340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614601) (lf 131953475846196) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860044872) (lf 1130538756333289492) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3408175) (lf 6051207674188580175886) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 936831191234248726) (lf 4764803079)) (node (lf 7583703085) (lf 1144052856904466556) (lf 7583703085) (lf 7583703085)) (node (lf 134704470319253) (lf 8265096218100487585864) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129856946257) (lf 1062957274601717828) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3288457225) (lf 1144008871808360492) (lf 7674737338654227218470) (lf 3288457225)) (node (lf 499755) (lf 1008900880973873196) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 8855446078252865290324) (lf 2056395) (lf 2056395)) (node (lf 69827109511255) (lf 8707502788712033533960) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1286173) (lf 131954482479158) (lf 9076734941847163109446) (lf 1286173)) (node (lf 117111747322053) (lf 7822320302841473335342) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 1130517865075179532) (lf 7852630117) (lf 7852630117)) (node (lf 1148555360443547838) (lf 6051207673089068548108) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 127555698196616) (lf 14227767363) (lf 127555698196616) (lf 127555698196616)) (node (lf 1053954476615417994) (lf 963875879145439286) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16712016073) (lf 1071941933532561430) (lf 16712016073) (lf 16712016073)) (node (lf 3350935) (lf 828740400520232974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 878296495806578716) (lf 9076734915458884042774) (lf 13356032135)) (node (lf 93091568007182266614972436) (lf 98966515908636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804116164807) (lf 131955086458956) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085498367919587536) (lf 1130534361642156102) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 1008913530592428078) (lf 13153894448) (lf 12013723795)) (node (lf 1126004372394033306) (lf 112161729380396) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980386013) (lf 9298276023513268551766) (lf 16980386013) (lf 16980386013)) (node (lf 1144050661371723990) (lf 8707601867903835865096) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1835164) (lf 963875879145463872) (lf 9003074085033454960744) (lf 1835164)) (node (lf 127007083520135) (lf 9150548926545760272430) (lf 127007083520135) (lf 127007083520135)) (node (lf 9003074085041038983332) (lf 1130494775464869902) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408145) (lf 91268860657676) (lf 3408145) (lf 3408145))) (node (node (lf 59926403915789) (lf 16913031292) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 17046683702) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 137999849750566) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342663) (lf 9076689875064563744782) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1044916484390125588) (lf 1204363)) (node (lf 61027123601455) (lf 1117010363385823299) (lf 61027123601455) (lf 61027123601455)) (node (lf 6510223433) (lf 7822338327135587500096) (lf 6510223433) (lf 6510223433)) (node (lf 139104127393965) (lf 108862053597232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5167620109) (lf 1080971123422527516) (lf 1107975676205858852) (lf 5167620109)) (node (lf 30239992635415) (lf 138548935098396) (lf 30239992635415) (lf 30239992635415)) (node (lf 991319) (lf 9372026965513663807564) (lf 991319) (lf 991319)) (node (lf 68727329300533) (lf 1130537662727225452) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 954862087519248516) (lf 954862087988478004) (lf 8560172056890246201400) (lf 954862087519248516)) (node (lf 8523341871) (lf 9371909854331165917228) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 882790748243132424) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1121531563521933496) (lf 9002902895471056437256) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15369412773) (lf 1080973874818842696) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 7822320306140008218676) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1130485979774369812) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 8781587004781436207116) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 135249863294996) (lf 10000343173)) (node (lf 1071952929991475342) (lf 1135039058432458864) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 7822338331533634011208) (lf 16309215443) (lf 16309215443)) (node (lf 132507192058031) (lf 1130512370469748792) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171471) (lf 11544059948) (lf 127554355527716) (lf 1171471)) (node (lf 8120639543) (lf 7084360466799689891884) (lf 8120639543) (lf 8120639543)) (node (lf 1827037) (lf 138553498501216) (lf 1827037) (lf 1827037)) (node (lf 139104664461525) (lf 7231754255613330292744) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 188437) (lf 109962102112310) (lf 8560226106682844512324) (lf 188437)) (node (lf 581699) (lf 963865983540707374) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 738675560435449868) (lf 1892515) (lf 1892515)) (node (lf 114852565098911132447113276) (lf 7231763265011608305676) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12416508041) (lf 1080976068271767619) (lf 12416508041) (lf 12416508041)) (node (lf 128106595131529) (lf 9371900851529957670964) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145191) (lf 1130494776001740822) (lf 16175145191) (lf 16175145191)) (node (lf 3244337) (lf 7305586271203111387150) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 7231952421693516349462) (lf 2617434119)) (node (lf 3691421747) (lf 7895981168451274506268) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 9371900862525073948744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129722695761) (lf 1130537660042870852) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435924489) (lf 107214061092910) (lf 8707908129171172032550) (lf 5435924489)) (node (lf 417835) (lf 7527136367765052981292) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 9150666041026793046100) (lf 6510321749) (lf 6510321749)) (node (lf 113038991888536552793096246) (lf 666607514862911496) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1279072875734867980) (lf 138546787147830) (lf 9003074066341757288518) (lf 1279072875734867980)) (node (lf 8412670172896167502018) (lf 112161863598126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 1130533258238197772) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 7674521151578461880332) (lf 3187075) (lf 3187075))) (node (node (lf 11745468587) (lf 14362894422) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 963880277192015926) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 1130538756467507222) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 1044913185855242254) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13490004101) (lf 85766403702812) (lf 127553416003606) (lf 13490004101)) (node (lf 134702591025331) (lf 10469425180) (lf 134702591025331) (lf 134702591025331)) (node (lf 122609976533143) (lf 7896161338824648720460) (lf 122609976533143) (lf 122609976533143)) (node (lf 1990771) (lf 16845946950) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 1116999921649516590) (lf 1107994367903711280) (lf 1220629)) (node (lf 8389140541) (lf 9150503889449974857772) (lf 8389140541) (lf 8389140541)) (node (lf 14832803997) (lf 9298240000213807661152) (lf 14832803997) (lf 14832803997)) (node (lf 8121147509) (lf 828737101985349640) (lf 8121147509) (lf 8121147509))) (node (node (lf 303139) (lf 1116998268757762112) (lf 135255500439656) (lf 303139)) (node (lf 1035937878814244998) (lf 9150593962542034059310) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 1130504671069667342) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 9395634188) (lf 3375389) (lf 3375389))) (node (node (lf 90673421238059478307651596) (lf 963886879429279828) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 1080981565829988406) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016382146554406048989228) (lf 891803996086911014) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3490125) (lf 130851414065166) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 548871) (lf 3277145) (lf 7674521155976508391444) (lf 548871)) (node (lf 95119165653132) (lf 1117009266760155220) (lf 95119165653132) (lf 95119165653132)) (node (lf 8707854109071898132676) (lf 1117015860944044086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 1062940781927301158) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 918820090991370268) (lf 135249997512726) (lf 11476770955)) (node (lf 134702591025301) (lf 7822320292945868685340) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 8265105227498765598796) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880275) (lf 1130537660848177232) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 98966985687092) (lf 1107999865461932080) (lf 46732801187861)) (node (lf 8389107757) (lf 131952938975276) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 9372063014101892137072) (lf 6510338135) (lf 6510338135)) (node (lf 66528306077753) (lf 7674674271766769500168) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1466531) (lf 1144019866924638272) (lf 135256305746036) (lf 1466531)) (node (lf 4899528773) (lf 9372062977818008420398) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 936833944174329870) (lf 7986798663) (lf 7986798663)) (node (lf 3359007) (lf 8560172032700990390284) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 8560117993903508357140) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 1080987066810892384) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579145) (lf 136352327729216) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298226494919463764140) (lf 138004279394352) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835723) (lf 1134992876326379548) (lf 8560172045895129923620) (lf 112711552835723)) (node (lf 93696104730989123407855654) (lf 9372062967922403770396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 991317) (lf 131955623329876) (lf 991317) (lf 991317)) (node (lf 136905641320661) (lf 15973179502) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 712727) (lf 1080962877555081268) (lf 108863999754296) (lf 712727)) (node (lf 139650863194286) (lf 9150666019036560490540) (lf 139650863194286) (lf 139650863194286)) (node (lf 942181) (lf 1130533257969762312) (lf 942181) (lf 942181)) (node (lf 1007731) (lf 8707908112678497615880) (lf 1007731) (lf 1007731))) (node (node (lf 56628540203047) (lf 1135017065582231619) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416009) (lf 112162266251316) (lf 5436416009) (lf 5436416009)) (node (lf 62129454243913) (lf 828747553519894548) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309863) (lf 130851279847436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 9076536757075279380502) (lf 13221601413)) (node (lf 3288719405) (lf 1135043453861691459) (lf 3288719405) (lf 3288719405)) (node (lf 6241820741) (lf 117661166649416) (lf 6241820741) (lf 6241820741)) (node (lf 9372026984762366017710) (lf 1130538758749208632) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 95667109314694) (lf 1008900885470511148) (lf 891803990382477350) (lf 95667109314694)) (node (lf 12953526453) (lf 7896017206044386557996) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 138555109113976) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513076) (lf 5534662808028219293704) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 172041) (lf 548918) (lf 9003074065242245660740) (lf 172041)) (node (lf 1663171) (lf 1144009971319881774) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 137998104920076) (lf 1990819) (lf 1990819)) (node (lf 2089087) (lf 78074720927756) (lf 2089087) (lf 2089087))) (node (node (lf 15637717129) (lf 1135019267223158860) (lf 15637717129) (lf 15637717129)) (node (lf 1044945627757707400) (lf 9150593965840568942644) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145189) (lf 882790749182656534) (lf 16175145189) (lf 16175145189)) (node (lf 3408183) (lf 738668407435853838) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 101165136543766) (lf 11208302727)) (node (lf 1482805) (lf 7895990175650529263644) (lf 1482805) (lf 1482805)) (node (lf 1098999269653250196) (lf 9298167929425630068808) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13577312604388730732592) (lf 936857584546742342) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1225023082331226124) (lf 11677319203) (lf 936849882931986480) (lf 1225023082331226124)) (node (lf 2056383) (lf 9150449846254446313516) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 9372081013107238862932) (lf 8389369941) (lf 8389369941)) (node (lf 136905775440087) (lf 675614714117668872) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 990878240020267148) (lf 918839882200670272) (lf 8707908152260916215888) (lf 990878240020267148)) (node (lf 1630279) (lf 136351119769646) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 10403020812) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 7305649320498383061004) (lf 3350935) (lf 3350935))) (node (node (lf 8633859947400709554314) (lf 16107724912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 1008918473160097846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 882795697320525860) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195205) (lf 8781478919489890746382) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 7305649324896429572116) (lf 1204357)) (node (lf 129753983254668) (lf 1135023667417153620) (lf 129753983254668) (lf 129753983254668)) (node (lf 8707854107422429315212) (lf 1144046255204073526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 1130537658029604902) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624500363) (lf 13087506460) (lf 9076545771971115532324) (lf 13624500363)) (node (lf 1098979476296319124) (lf 9150503880653881835548) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510272597) (lf 9371909871923351961676) (lf 6510272597) (lf 6510272597)) (node (lf 2007157) (lf 1062977065811017832) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 900818886352986164) (lf 1071986461069115440) (lf 117108525670533)) (node (lf 4362592303) (lf 8265096202707324796972) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 698136016694919176) (lf 778327) (lf 778327)) (node (lf 136905775554793) (lf 7674728314962298044424) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10773348923200854310916) (lf 13422362691) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 1008905279020384308) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1071941932995690510) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 8560181039900245147660) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3260777) (lf 7674737328758622568468) (lf 4630585349)) (node (lf 131403384971407) (lf 1135030262339436640) (lf 131403384971407) (lf 131403384971407)) (node (lf 131955422757064) (lf 9371900858127027437632) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826572574767) (lf 138004682096688) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552966797) (lf 783720904101576748) (lf 107763145932836) (lf 112711552966797)) (node (lf 93696104730988573316399126) (lf 7527055302971760164908) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 991305) (lf 123159664394326) (lf 991305) (lf 991305)) (node (lf 134706483601589) (lf 16846323828) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117657878806662) (lf 1116999922052169780) (lf 129754720993336) (lf 117657878806662)) (node (lf 1441187619047702584) (lf 7379508373079091216430) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 698136016963354636) (lf 1925349) (lf 1925349)) (node (lf 2056435) (lf 134149546344456) (lf 2056435) (lf 2056435))) (node (node (lf 10847144912192639614982) (lf 1144024269602144328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147973) (lf 116560312827956) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044900) (lf 936833944576983060) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440941) (lf 7674512145478718750734) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3449251) (lf 91269531746326) (lf 1105927)) (node (lf 7583703087) (lf 1144050657881211000) (lf 7583703087) (lf 7583703087)) (node (lf 64327135043605) (lf 138551887888456) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144045712696983726) (lf 1130512371275055172) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1006739465) (lf 1116999921515298860) (lf 101166210285606) (lf 1006739465)) (node (lf 136352328261812) (lf 918828887084285996) (lf 136352328261812) (lf 136352328261812)) (node (lf 1728715) (lf 8855401042256591503444) (lf 1728715) (lf 1728715)) (node (lf 9298276040562678857908) (lf 7231763262812585050120) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286299) (lf 123156241842230) (lf 8560226107782356140102) (lf 1286299)) (node (lf 97926681079912863791333380) (lf 9150449847353957941294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 891797947766325260) (lf 7852597349) (lf 7852597349)) (node (lf 140204310388959) (lf 7305577262904345001996) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 127554490237064) (lf 1144026463994478659) (lf 127554490237064) (lf 127554490237064)) (node (lf 15772262603) (lf 9298276004821570879540) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803273) (lf 1130517865746268182) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391803) (lf 90169483231246) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 108861718052886) (lf 13355835527)) (node (lf 64324987297813) (lf 9371729701549977747484) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986667543) (lf 116561923440716) (lf 7986667543) (lf 7986667543)) (node (lf 132507057856721) (lf 1062958374113345606) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 954858789453594670) (lf 12348489776) (lf 10134659219)) (node (lf 1400987) (lf 109962706092076) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 9150666042126304673878) (lf 8389369885) (lf 8389369885)) (node (lf 1144050661371822310) (lf 82472499068936) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 157236471513102) (lf 13087801408) (lf 130855843250256) (lf 157236471513102)) (node (lf 12027736550504384708614) (lf 9150539919346505515054) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 1130485979371716622) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 7305658327697637818380) (lf 3547567) (lf 3547567))) (node (node (lf 26941055082509) (lf 16644595832) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 16107044918) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478765) (lf 1071946881670430756) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162439) (lf 107761669537806) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 828743699055116308) (lf 1204359)) (node (lf 61026184060971) (lf 1080981565829988419) (lf 61026184060971) (lf 61026184060971)) (node (lf 62128917192781) (lf 109964048269376) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 138001057775664) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1946263557) (lf 963856087936163868) (lf 891802890870849572) (lf 1946263557)) (node (lf 31339772698647) (lf 123155772080156) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120967255) (lf 9371954907919625748556) (lf 8120967255) (lf 8120967255)) (node (lf 68727597867061) (lf 15570526312) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954862087519248530) (lf 12080021539) (lf 16509747248) (lf 954862087519248530)) (node (lf 516151) (lf 8265105209906579554348) (lf 516151) (lf 516151)) (node (lf 17114587351) (lf 747682759421771784) (lf 17114587351) (lf 17114587351)) (node (lf 136905708437736) (lf 7674737322161552801800) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11611185285) (lf 963880282359513160) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 9150449850652492824628) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 10403037198) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 108861046964236) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3211631) (lf 127553281785876) (lf 4630683653)) (node (lf 131404458745999) (lf 1117024659922944112) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 9298239982621621616704) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735787) (lf 1269808) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828892453707914) (lf 900827139401121836) (lf 9076689887159191650340) (lf 918828892453707914)) (node (lf 66524279136309) (lf 8855220876281263800364) (lf 66524279136309) (lf 66524279136309)) (node (lf 778315) (lf 139652339056726) (lf 778315) (lf 778315)) (node (lf 136905641205973) (lf 5534653800828964536328) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117657878806662) (lf 1144013269854871604) (lf 8560181070686570725444) (lf 117657878806662)) (node (lf 12953575609) (lf 9297969756748374245422) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 1130484879725854732) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347516) (lf 6051171644292049518604) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416508069) (lf 954875276826345539) (lf 12416508069) (lf 12416508069)) (node (lf 128106595147913) (lf 136351522422836) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196226605860028488) (lf 9933119508) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457327) (lf 6124994650483552600078) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1098960780235505686) (lf 1543626759)) (node (lf 7583834161) (lf 774704901438930972) (lf 7583834161) (lf 7583834161)) (node (lf 134705007206597) (lf 8855392028460266979400) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856946225) (lf 1130533261996294212) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5435940873) (lf 1144021519279570988) (lf 108862791794726) (lf 5435940873)) (node (lf 1007677) (lf 1116987273641377836) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 9150593983432754987092) (lf 1663131) (lf 1663131)) (node (lf 69827109511223) (lf 9002650693891923230728) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1279055281468375052) (lf 136350381572150) (lf 114362497499206) (lf 1279055281468375052)) (node (lf 125907840344261) (lf 8265042160611307880494) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1044920335097200652) (lf 7315693637) (lf 7315693637)) (node (lf 1148555359906676926) (lf 675616913140924428) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1400875) (lf 14228676692) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1116998268757737526) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 1130534358420930582) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375425) (lf 882783596853985294) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 783715955829489692) (lf 114359276273686) (lf 1122313)) (node (lf 93091568025196665124454420) (lf 7822230220953321111580) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 136353133035596) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507124990160) (lf 1130537660177088582) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14161207443) (lf 1080959579020197934) (lf 936857579513495600) (lf 14161207443)) (node (lf 4362575925) (lf 7822338316140471222316) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 9372062999808240975958) (lf 15101304989) (lf 15101304989)) (node (lf 1144050111280365782) (lf 90169080578056) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15033958556) (lf 1080969474624847936) (lf 129757942218856) (lf 15033958556)) (node (lf 127008023044231) (lf 9298122879135705120814) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 85221681004558) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 828739301008605196) (lf 3457297) (lf 3457297))) (node (node (lf 90671650296583557193433100) (lf 17046986878) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886871693) (lf 1008922871206674486) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 1130504672680280102) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375437) (lf 108861181181966) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1062930883168043028) (lf 1335435)) (node (lf 61026184060943) (lf 1117010368419266646) (lf 61026184060943) (lf 61026184060943)) (node (lf 7583965257) (lf 116561118134336) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368016167116) (lf 138001997414448) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167751181) (lf 1116982328255512604) (lf 11006246948) (lf 5167751181)) (node (lf 65424633258023) (lf 139648446742556) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120967253) (lf 9298276018015710412876) (lf 8120967253) (lf 8120967253)) (node (lf 68727329169461) (lf 15838961772) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 954870335466537012) (lf 8707746009480191049784) (lf 1237015)) (node (lf 1040447) (lf 8855446056262632734764) (lf 1040447) (lf 1040447)) (node (lf 15101321425) (lf 891797947497889800) (lf 15101321425) (lf 15101321425)) (node (lf 136905708339384) (lf 108860778528776) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 125906229502117) (lf 1117002669690388552) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028805) (lf 7896107282434980642868) (lf 7047028805) (lf 7047028805)) (node (lf 15503777959) (lf 747682760227078164) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 9002947933666353479692) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 6125057705276382412822) (lf 11074084997)) (node (lf 1071961176664260750) (lf 1135039060579942512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 7896125307828606435400) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 1130517868027969592) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 122891) (lf 11543273516) (lf 129753378816036) (lf 122891)) (node (lf 4362543157) (lf 7379508371979579588652) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 139653010145376) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 7305541231908302716936) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825393673) (lf 112161125400630) (lf 8707800059272789360708) (lf 3825393673)) (node (lf 614467) (lf 1008901980485500974) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1130493675819008012) (lf 1990891) (lf 1990891)) (node (lf 139105000128748) (lf 7305550241306580729868) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 15637880999) (lf 1080976073842098252) (lf 15637880999) (lf 15637880999)) (node (lf 128107132035209) (lf 8265105214304626065460) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 85222217875478) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375413) (lf 7674521152677973508110) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 7305739397988488773654) (lf 4764917767)) (node (lf 12148170899) (lf 9150359765465805717532) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 8855401035659521736776) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129722695729) (lf 1130538759554515012) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5436219405) (lf 864786796906020910) (lf 127554489745446) (lf 5436219405)) (node (lf 11585104751533025017898) (lf 105564659515436) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321741) (lf 9298239993616737894484) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672243) (lf 7674512142180183867400) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10478164998020038557708) (lf 139648916504630) (lf 129755660517446) (lf 10478164998020038557708)) (node (lf 7822338331541218279556) (lf 116559910174766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 1071941932861472780) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 9002686724887965515788) (lf 3195139) (lf 3195139))) (node (node (lf 11611234443) (lf 15033172035) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 1008916274136809526) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 10403102742) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 1107963581577953294) (lf 3506497) (lf 3506497)))) (node (node (node (lf 109960357789828) (lf 864780749122306076) (lf 129752439291926) (lf 109960357789828)) (node (lf 99517816152213) (lf 1008892084880850972) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 8265096220299510841420) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986913395) (lf 1044949473161969744) (lf 7986913395) (lf 7986913395))) (node (node (lf 3556941843) (lf 1135002774548742190) (lf 13288128560) (lf 3556941843)) (node (lf 4094074925) (lf 9371864818334892130348) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 9372026976508780085344) (lf 16980353229) (lf 16980353229)) (node (lf 8121147497) (lf 891787497708060680) (lf 8121147497) (lf 8121147497))) (node (node (lf 319523) (lf 1116999922857476160) (lf 130857722298476) (lf 319523)) (node (lf 8486466154191170060422) (lf 9298167915131978907694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 882790748645785614) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 7674674273965792755724) (lf 3391773) (lf 3391773))) (node (node (lf 90673421238059478307602444) (lf 963886874261880899) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 1117010363385823286) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 1130512369261789222) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539277) (lf 134149948997646) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 9002686729286012026900) (lf 77978150488493595035746308)) (node (lf 129753983303844) (lf 1117009263874179139) (lf 129753983303844) (lf 129753983303844)) (node (lf 8117504253868195217548) (lf 1135030259721961526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 1130533259983028262) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 918841536836894748) (lf 747687701318516772) (lf 13624254603)) (node (lf 134702322458773) (lf 112160655638556) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 8855401037858544992332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880243) (lf 1130538760359821392) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626131) (lf 864790095440904244) (lf 13959299120) (lf 99516339626131)) (node (lf 8389107741) (lf 136350985551916) (lf 8389107741) (lf 8389107741)) (node (lf 8523620447) (lf 9372081032898448162936) (lf 8523620447) (lf 8523620447)) (node (lf 8121131065) (lf 8560117987306438590472) (lf 8121131065) (lf 8121131065))) (node (node (lf 1351717) (lf 918844280247222339) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 9372080992216517935150) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1044920335231418382) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 8707745985290935238668) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3342691) (lf 101165002326036) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 1080987068958376032) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353741) (lf 138551351017536) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007367613317292) (lf 129752774836272) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95118293049477) (lf 1135014318951071772) (lf 8707745998485074772004) (lf 95118293049477)) (node (lf 93696104730989123407855638) (lf 9372080982320913285148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967241) (lf 136353669906516) (lf 8120967241) (lf 8120967241)) (node (lf 136905641320629) (lf 16846274670) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5838921751) (lf 1080962874132160564) (lf 8560226100085774745656) (lf 5838921751)) (node (lf 1581121) (lf 9298239971626505338924) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1071941932593037320) (lf 942183) (lf 942183)) (node (lf 1007723) (lf 127552476479496) (lf 1007723) (lf 1007723))) (node (node (lf 10846928735012479320070) (lf 1135017070347386952) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 7822338320538517733428) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 882790749048438804) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326247) (lf 134149814779916) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3277175) (lf 90170020102166) (lf 11074183301)) (node (lf 62125695688749) (lf 1135043458626453624) (lf 62125695688749) (lf 62125695688749)) (node (lf 7852433477) (lf 123158724870216) (lf 7852433477) (lf 7852433477)) (node (lf 1080995317913796782) (lf 12349300792) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11678113930) (lf 1080958479508570156) (lf 1107976775717486630) (lf 11678113930)) (node (lf 136902151184565) (lf 8264952087519248678956) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827019) (lf 139654620758136) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618382004) (lf 6051171642093026263048) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 466965) (lf 116559171977270) (lf 129755526299716) (lf 466965)) (node (lf 1728707) (lf 105564793733166) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 828747552983023628) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544902398014) (lf 5534689831825006821388) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15637880969) (lf 1135019264605519939) (lf 15637880969) (lf 15637880969)) (node (lf 1044949476249747592) (lf 9298167918430513791028) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899593) (lf 1130511268676403222) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 7231862345302922264590) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 107762206408726) (lf 13355786375)) (node (lf 64324987412517) (lf 8264925057125391384604) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 9371954905720602493000) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 1130517868967493702) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1225023082331226120) (lf 11678277678) (lf 1044936275599491120) (lf 1225023082331226120)) (node (lf 1466539) (lf 9298023798844391161900) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 8855446079352376918102) (lf 6241820701) (lf 6241820701)) (node (lf 140204310421719) (lf 6789077433839769534472) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 157234323701774) (lf 918841539252813888) (lf 127557308317776) (lf 157234323701774)) (node (lf 12027736550504451858498) (lf 138550143057966) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443613413) (lf 16845471756) (lf 16443613413) (lf 16443613413)) (node (lf 3449251) (lf 8707601870102859120652) (lf 3449251) (lf 3449251))) (node (node (lf 1417261) (lf 16643981347) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 14227767350) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 891802896575283236) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 101164599672846) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 9002749779680795328532) (lf 1335429)) (node (lf 1433647) (lf 1144030864524427348) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1135043453861691446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091597) (lf 1130538757541249062) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7453250302387237781643) (lf 954852741669879836) (lf 91270471270436) (lf 7453250302387237781643)) (node (lf 1098977826827436180) (lf 9371864809538799108124) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120885333) (lf 8855446073854818779212) (lf 8120885333) (lf 8120885333)) (node (lf 66528306159669) (lf 1130533264412213352) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 117110136348821) (lf 918833290969448500) (lf 15838576688) (lf 117110136348821)) (node (lf 532543) (lf 8855392013067104190508) (lf 532543) (lf 532543)) (node (lf 1040479) (lf 698139315229851656) (lf 1040479) (lf 1040479)) (node (lf 136905775554745) (lf 8560172030501967134728) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10773348927598900822020) (lf 13423370312) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453641) (lf 1116991671687888948) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1130534357884059662) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 8707754992490189996044) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 108861583835156) (lf 2483134469)) (node (lf 105015105872015) (lf 1144037459110920227) (lf 105015105872015) (lf 105015105872015)) (node (lf 131956429430988) (lf 9150548936441364922432) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826438324271) (lf 138005084799024) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 774704907278172292) (lf 810742501865848876) (lf 8560181053094384680996) (lf 774704907278172292)) (node (lf 1515577) (lf 95669054717996) (lf 1515577) (lf 1515577)) (node (lf 12691900407449786155080) (lf 131955757547606) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 139104933028069) (lf 16846340214) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14362534034) (lf 1135006073083625524) (lf 130854232637496) (lf 14362534034)) (node (lf 1441187619047702576) (lf 98967723868206) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 1130481581190922252) (lf 1990885) (lf 1990885)) (node (lf 2056427) (lf 135249057988616) (lf 2056427) (lf 2056427))) (node (node (lf 11745419399) (lf 13690830915) (lf 11745419399) (lf 11745419399)) (node (lf 110514274869385) (lf 117659824472116) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 1044920335634071572) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457325) (lf 8781316789903305113614) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 828744798566744086) (lf 1006706695)) (node (lf 4362477613) (lf 1144052854756982908) (lf 4362477613) (lf 4362477613)) (node (lf 134704470319301) (lf 139651399532616) (lf 134704470319301) (lf 134704470319301)) (node (lf 1974385) (lf 936856485035114564) (lf 1974385) (lf 1974385))) (node (node (lf 3288457229) (lf 1135001675037114412) (lf 9076680881059448520742) (lf 3288457229)) (node (lf 516157) (lf 11543167020) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 9150548947436481200212) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 7305550239107557474312) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 123158389325878) (lf 8707800060372300988486) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 9371810776238875213870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1130512367516958732) (lf 7047258181) (lf 7047258181)) (node (lf 1148555360443678942) (lf 7674512144379207122956) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1044936279761125512) (lf 1144026468625399884) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13758980235) (lf 9372062981116543303732) (lf 13758980235) (lf 13758980235)) (node (lf 16712081641) (lf 1130531059885998102) (lf 16712081641) (lf 16712081641)) (node (lf 3506491) (lf 747675606690611214) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 10939293750) (lf 8560226081394077073430) (lf 11208417415)) (node (lf 93091568025198314593337380) (lf 7379508363183486566428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 117661435084876) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919587536) (lf 1130533262130511942) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 954870335063883822) (lf 891820483057057840) (lf 12013707411)) (node (lf 2056363) (lf 7822320301741961707564) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 9298239994716249522262) (lf 15101305045) (lf 15101305045)) (node (lf 1144050661371822294) (lf 7231862342004387381256) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 15101075613) (lf 954868679756505152) (lf 134154378182736) (lf 15101075613)) (node (lf 127008023060679) (lf 8265105211006091182126) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 738675560569667598) (lf 16443547813) (lf 16443547813)) (node (lf 3383707) (lf 7674593209172499939340) (lf 3383707) (lf 3383707))) (node (node (lf 59926672416805) (lf 16912769148) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 16643981366) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722662989) (lf 16845668388) (lf 62129722662989) (lf 62129722662989)) (node (lf 3211591) (lf 7674737325460087685134) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 891794094777827348) (lf 1335431)) (node (lf 26941189316623) (lf 1080981571400237142) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223437) (lf 8265042170506912530496) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590573) (lf 107762541953072) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3020005381) (lf 1080953531236483100) (lf 1044925280483147812) (lf 3020005381)) (node (lf 65424767508519) (lf 131951865233436) (lf 65424767508519) (lf 65424767508519)) (node (lf 794711) (lf 9150666036628746534988) (lf 794711) (lf 794711)) (node (lf 66528306044981) (lf 16846225512) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 954862087049461892) (lf 12080930868) (lf 7305793459875714990136) (lf 954862087049461892)) (node (lf 8523341879) (lf 8855401020266358947884) (lf 8523341879) (lf 8523341879)) (node (lf 139653010940118) (lf 85221278351368) (lf 139653010940118) (lf 139653010940118)) (node (lf 1121531563521933496) (lf 8560181037701221892104) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15369347237) (lf 963880277192015939) (lf 15369347237) (lf 15369347237)) (node (lf 5436416069) (lf 7527172400960118521908) (lf 5436416069) (lf 5436416069)) (node (lf 16040911015) (lf 16845488142) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 8560226075896518934540) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3244399) (lf 130851816718356) (lf 4630814725)) (node (lf 855780147877691534) (lf 1117024657037197379) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 9372062987713613070400) (lf 16309199059) (lf 16309199059)) (node (lf 132507192090799) (lf 2056240) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7527046286980775231620) (lf 918828892922937388) (lf 108862657576996) (lf 7527046286980775231620)) (node (lf 4362543159) (lf 9150368781461153497132) (lf 4362543159) (lf 4362543159)) (node (lf 1007711) (lf 131956428636256) (lf 1007711) (lf 1007711)) (node (lf 136905641205941) (lf 630578717843881992) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1543675913) (lf 1144021519816441908) (lf 8707755023276515573828) (lf 1543675913)) (node (lf 12953567416) (lf 900815587817996334) (lf 12953567416) (lf 12953567416)) (node (lf 1990887) (lf 698140415009931276) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675216444) (lf 639588116121894924) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11208532105) (lf 954875284275494988) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035269) (lf 138550545711156) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 16845537300) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506479) (lf 675618012652552206) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 1107967979624464406) (lf 2617368583)) (node (lf 11216124835161333678124) (lf 7527046286976412385308) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 121510330671253) (lf 9150539933640156676168) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913489) (lf 1071964473856475204) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219407) (lf 810743601377476654) (lf 8707800042780114944038) (lf 5436219407)) (node (lf 516147) (lf 1144008871808253996) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 9298167936022699835476) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440148023) (lf 78074452492296) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1279072873654419468) (lf 136352529055798) (lf 9076843028238220197958) (lf 1279072873654419468)) (node (lf 112713432342661) (lf 9150485876150976970798) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 1130531059214909452) (lf 7315693605) (lf 7315693605)) (node (lf 9408965512754617893054) (lf 6789077436038792790028) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3154485291) (lf 14362632278) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 1144019866924613686) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1130537656955863062) (lf 7449976939) (lf 7449976939)) (node (lf 3408193) (lf 891790796242944014) (lf 3408193) (lf 3408193)))) (node (node (node (lf 598025) (lf 810737553593761820) (lf 8707908120375079010326) (lf 598025)) (node (lf 101716973740197) (lf 9371756723147742019612) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164759) (lf 138552156323916) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507124957392) (lf 1130538759688732742) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14161436819) (lf 1080971124630487086) (lf 1044943972181000240) (lf 14161436819)) (node (lf 4362575917) (lf 7896125292435443646508) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 9372081014206750490710) (lf 14832804045) (lf 14832804045)) (node (lf 2039929) (lf 8707610875103090622472) (lf 2039929) (lf 2039929))) (node (node (lf 1835200) (lf 1080971125838446656) (lf 130857453863016) (lf 1835200)) (node (lf 1035945575462789314) (lf 9371909855430677545006) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 137998239137806) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 891789696731316236) (lf 3490065) (lf 3490065))) (node (node (lf 90673421238059478307651620) (lf 17046683715) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301381) (lf 1080980466318344246) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792429645) (lf 882796796832153638) (lf 68726792429645) (lf 68726792429645)) (node (lf 3391821) (lf 114358739402766) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 1071938082557001748) (lf 1597579)) (node (lf 25841409253391) (lf 1135024764781297750) (lf 25841409253391) (lf 25841409253391)) (node (lf 7584096337) (lf 117660629778496) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368016167084) (lf 114359611818032) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42334217805837) (lf 1116978477548462108) (lf 7305739405685070168100) (lf 42334217805837)) (node (lf 65424633258007) (lf 8855392004271011168284) (lf 65424633258007) (lf 65424633258007)) (node (lf 794709) (lf 9372062994310682837068) (lf 794709) (lf 794709)) (node (lf 112434676557187077582389332) (lf 16846258284) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 188435) (lf 963869287243235380) (lf 107764488110136) (lf 188435)) (node (lf 12953575599) (lf 9150593961442522431532) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 936833943771676680) (lf 15101305041) (lf 15101305041)) (node (lf 136905574121656) (lf 8560226073697495678984) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 8412526040113556504708) (lf 1117002666804314179) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899512329) (lf 8265042163909842763828) (lf 4899512329) (lf 4899512329)) (node (lf 9076870068535266164902) (lf 1130494775867523092) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 114358605185036) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 738672805482364950) (lf 13221568645)) (node (lf 1071961176664227982) (lf 1144046255204073539) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 8855355999663247949896) (lf 16309182611) (lf 16309182611)) (node (lf 140203773485231) (lf 1130531062167699512) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 385039) (lf 13087637548) (lf 130852890460196) (lf 385039)) (node (lf 66524816023605) (lf 7527082324569524437036) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810635) (lf 136355548954736) (lf 1810635) (lf 1810635)) (node (lf 139104664330421) (lf 7674476113383164837896) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 188425) (lf 112155286855734) (lf 8781587035567761784900) (lf 188425)) (node (lf 680003) (lf 1080959575597170734) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 747682759690207244) (lf 1925315) (lf 1925315)) (node (lf 139105000128732) (lf 7674485122781442850828) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 15637733513) (lf 1117004868713644108) (lf 15637733513) (lf 15637733513)) (node (lf 1044949476249747652) (lf 8855401024664405458996) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16712016103) (lf 137998776008726) (lf 16712016103) (lf 16712016103)) (node (lf 3391797) (lf 9076473702282449567758) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 7674674279463350894614) (lf 4765048839)) (node (lf 16308936883) (lf 9371720694350722990108) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 9150548940839411433544) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129722499121) (lf 13154607172) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5436219401) (lf 900827139535339566) (lf 130853024677926) (lf 5436219401)) (node (lf 1564851) (lf 7822284272944942678060) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 9372026969911710318676) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538391) (lf 8707529810309797806088) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10537312397) (lf 139651063988278) (lf 130855172161606) (lf 10537312397)) (node (lf 8412634141899923931268) (lf 117659421818926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 1130534357749841932) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 9076473701182937939980) (lf 3219847) (lf 3219847))) (node (node (lf 15772000427) (lf 15033983072) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 1135017065582231606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 16845553686) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 9529851918) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 878307490923020316) (lf 130851950936086) (lf 1138699)) (node (lf 134702322573461) (lf 105563585773596) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 9150539935839179931724) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 1130533262801600592) (lf 16577896691) (lf 16577896691))) (node (node (lf 3557007381) (lf 1135014320159031342) (lf 1044949469739221040) (lf 3557007381)) (node (lf 4094074909) (lf 116559775957036) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 9298276029010826690656) (lf 14832738461) (lf 14832738461)) (node (lf 66528440295481) (lf 936823494652854280) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351843) (lf 1135012670153392192) (lf 134156257230956) (lf 1351843)) (node (lf 1035945575395639430) (lf 9371954891426951331886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 1130511268139532302) (lf 7986864231) (lf 7986864231)) (node (lf 3473693) (lf 101164465455116) (lf 3473693) (lf 3473693))) (node (node (lf 130303739125925) (lf 1008922877850550356) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 1135024762163740726) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 936839992360697894) (lf 132507057873101) (lf 132507057873101)) (node (lf 3178833) (lf 6124994653782087483412) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 1106053) (lf 3391835) (lf 82473304375316) (lf 1106053)) (node (lf 129753983303820) (lf 1117009268907638868) (lf 129753983303820) (lf 129753983303820)) (node (lf 8707800064226900869260) (lf 1144037459110920246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091621) (lf 1071947981182058534) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 10940022812) (lf 7305658340891777351716) (lf 11476787339)) (node (lf 828761849185206420) (lf 7822338307344378200092) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1108007568553853078) (lf 9150548943038434689100) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16309182643) (lf 13959913552) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 864790088998453300) (lf 1108013059601662000) (lf 117108525670547)) (node (lf 1564735) (lf 138550008840236) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 698134917183275016) (lf 794719) (lf 794719)) (node (lf 8121032761) (lf 101164197019656) (lf 8121032761) (lf 8121032761))) (node (node (lf 55528894341157) (lf 918844288233209928) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 864790088797044788) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1130531059349127182) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 107761535320076) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3178857) (lf 9002893894868871446548) (lf 872488965)) (node (lf 91277957943850287122137102) (lf 1117015863829921888) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132506252353737) (lf 139650862661696) (lf 132506252353737) (lf 132506252353737)) (node (lf 1957999) (lf 138004547862576) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 1144003926019784732) (lf 9002893903664964468772) (lf 112710479093893)) (node (lf 93696104703966975552176150) (lf 7084333445201925619756) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794697) (lf 138552693194836) (lf 794697) (lf 794697)) (node (lf 139104664576213) (lf 1130538762775740532) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838921751) (lf 1080971125033140276) (lf 114361557975096) (lf 5838921751)) (node (lf 11806208975238779568176) (lf 9372062976718496792620) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 10402988040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072827) (lf 9003074032256896827400) (lf 2072827) (lf 2072827))) (node (node (lf 10847144912193109418018) (lf 1144024267454660680) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047028745) (lf 8265060178308352278580) (lf 7047028745) (lf 7047028745)) (node (lf 66528037642313) (lf 891797948303196180) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375405) (lf 6051198666989325418510) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3342711) (lf 747680004737122326) (lf 13221666949)) (node (lf 4362477615) (lf 1144050655733727352) (lf 4362477615) (lf 4362477615)) (node (lf 5704818709) (lf 131954818023496) (lf 5704818709) (lf 5704818709)) (node (lf 1144046262788374702) (lf 16845832248) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 11678113926) (lf 1080971124496269356) (lf 11140464678) (lf 11678113926)) (node (lf 16711622837) (lf 864785690750533676) (lf 16711622837) (lf 16711622837)) (node (lf 2056415) (lf 139654889193596) (lf 2056415) (lf 2056415)) (node (lf 9150688575524852891828) (lf 639585917098639368) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 466953) (lf 116553870237750) (lf 130855037943876) (lf 466953)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 882790748511567884) (lf 1876069) (lf 1876069)) (node (lf 14093884496544365527102) (lf 6051198665889813790732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101166211170440) (lf 1135019269370642508) (lf 101166211170440) (lf 101166211170440)) (node (lf 1044949476249731208) (lf 9371954894725486215220) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712016101) (lf 891797948437413910) (lf 16712016101) (lf 16712016101)) (node (lf 3506487) (lf 9002749776382260445198) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 7674737329858134196246) (lf 10134610055)) (node (lf 31339638464533) (lf 8855220867485170778140) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667591) (lf 9298239987019668127816) (lf 7986667591) (lf 7986667591)) (node (lf 132507192107217) (lf 1044943975603830854) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1225023082331209736) (lf 11677491246) (lf 1098979471933243440) (lf 1225023082331209736)) (node (lf 1466523) (lf 9371810775139363586092) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 9150593984532266614870) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323415) (lf 7674521149379438624776) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 157236471185422) (lf 12886237248) (lf 8781713142954398154832) (lf 157236471185422)) (node (lf 12027736542807803314182) (lf 139649654702126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 698139315632504846) (lf 15906676933) (lf 15906676933)) (node (lf 3482023) (lf 90169349013516) (lf 3482023) (lf 3482023))) (node (node (lf 26941055131685) (lf 16644333688) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 14362001462) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930667) (lf 1062939682415673380) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293509) (lf 7305793436785970806798) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 90169885884436) (lf 1597573)) (node (lf 26941189349415) (lf 1144030862041055299) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1144050653250650166) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 16845684774) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 954848888547205148) (lf 828752495148138532) (lf 1155085)) (node (lf 1098979476296204436) (lf 116558702215196) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 712789) (lf 9150593979034708475980) (lf 712789) (lf 712789)) (node (lf 64329148440629) (lf 1130534363923857512) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 810733704834072708) (lf 918833285130903604) (lf 15972810800) (lf 810733704834072708)) (node (lf 8523358271) (lf 9150539918246993887276) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 698140414741495816) (lf 15101321431) (lf 15101321431)) (node (lf 136905775456441) (lf 8707745983091911983112) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88255274414894044026257412) (lf 954873077803057219) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047028807) (lf 105565196386356) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 1130537656418992142) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 9002902897670079692812) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 114359142055956) (lf 4630618117)) (node (lf 131404458746023) (lf 1144037461594194016) (lf 131404458746023) (lf 131404458746023)) (node (lf 131956429430984) (lf 9371909865326282195008) (lf 131956429430984) (lf 131956429430984)) (node (lf 13503521126143666995246) (lf 135250333057072) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918820095354028164) (lf 94568939175980) (lf 8707755005684329529380) (lf 918820095354028164)) (node (lf 35737953558581) (lf 7895990184446622285868) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 136353804124246) (lf 778333) (lf 778333)) (node (lf 139104933028053) (lf 5239505895649074839560) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117657878806662) (lf 1135014320561684532) (lf 134152767569976) (lf 117657878806662)) (node (lf 1441187619047669808) (lf 8264952088618760306734) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 698139315498287116) (lf 1876163) (lf 1876163)) (node (lf 2072701) (lf 5460875833932270125068) (lf 2072701) (lf 2072701))) (node (node (lf 15503581351) (lf 13691805772) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035271) (lf 123157382692916) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004680) (lf 1071941933398343700) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359023) (lf 81373390077966) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 891795194289455126) (lf 2617319431)) (node (lf 62126769446957) (lf 1144052852273938499) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 7896161336625625464904) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 1044942876092203076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435940877) (lf 1144008874291871788) (lf 107763280150566) (lf 5435940877)) (node (lf 499763) (lf 963864884029079596) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 9371909876321398472788) (lf 1728667) (lf 1728667)) (node (lf 69827109511283) (lf 7674485120582419595272) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1269899) (lf 131952334995510) (lf 9002947965552190685254) (lf 1269899)) (node (lf 97926681115943859833552900) (lf 109962840309806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 936833944040112140) (lf 7047258149) (lf 7047258149)) (node (lf 1148555360443678910) (lf 81373255860236) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 127555698213000) (lf 14228414548) (lf 127555698213000) (lf 127555698213000)) (node (lf 15772246155) (lf 12885426230) (lf 15772246155) (lf 15772246155)) (node (lf 16175145161) (lf 1130533258909286422) (lf 16175145161) (lf 16175145161)) (node (lf 3522875) (lf 91268994875406) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 774708756574732316) (lf 9002947939163911618582) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 7527082315773431414812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038389123694614) (lf 123158993305676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507124990184) (lf 1071965573368102982) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161191059) (lf 1008901984982138926) (lf 1044942872669356080) (lf 14161191059)) (node (lf 2056347) (lf 9371846803936382615596) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 9372026971011221946454) (lf 15101305037) (lf 15101305037)) (node (lf 1117028513516142806) (lf 7305649318299359805448) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1573020) (lf 963875884313002048) (lf 135253889826896) (lf 1573020)) (node (lf 118210990497927) (lf 8855401021365870575662) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 747682759824424974) (lf 15369543845) (lf 15369543845)) (node (lf 3375377) (lf 8707610877302113878028) (lf 3375377) (lf 3375377))) (node (node (lf 59926672416781) (lf 16912449603) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 16912449590) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 91269867372582) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 8560181040999756775438) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 936830091722620948) (lf 1597575)) (node (lf 61026184060967) (lf 1117010366271782998) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965261) (lf 112163071557696) (lf 7583965261) (lf 7583965261)) (node (lf 130307497500845) (lf 138001863180336) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3020136461) (lf 1080949679992627228) (lf 1098968476816900132) (lf 3020136461)) (node (lf 65424767508503) (lf 136349911810076) (lf 65424767508503) (lf 65424767508503)) (node (lf 712777) (lf 9298239989218691383372) (lf 712777) (lf 712777)) (node (lf 66528305913909) (lf 1130534364192292972) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7822230220957683957892) (lf 12080144436) (lf 7674728341350577111096) (lf 7822230220957683957892)) (node (lf 516143) (lf 9150548925446248644652) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 137997836484616) (lf 1843297) (lf 1843297)) (node (lf 136905708437688) (lf 8707754990291166740488) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12148056197) (lf 1080973869248479299) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874309) (lf 109963242962996) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 698140415546802196) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 8707800028486463782924) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 134150351650836) (lf 9463472261)) (node (lf 1071961176664260774) (lf 1117024662070427760) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 112163608428616) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735783) (lf 1130511270958104632) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828892453707908) (lf 918841537910636588) (lf 114360215797796) (lf 918828892453707908)) (node (lf 66524816023607) (lf 9371729710346070769708) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765696389844770111562) (lf 136354475212896) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905641074869) (lf 6789032397843495747592) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3825393685) (lf 105564055535670) (lf 108864805060676) (lf 3825393685)) (node (lf 565315) (lf 11677384750) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1130485979237498892) (lf 1892547) (lf 1892547)) (node (lf 14020088513050138345532) (lf 6789041407241773760524) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15637733541) (lf 963882476215304259) (lf 15637733541) (lf 15637733541)) (node (lf 114912455598217) (lf 8265096207105371308084) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 747682760361295894) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178801) (lf 6789077437138304417806) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 10066722838) (lf 4764852231)) (node (lf 1466419) (lf 94568469331996) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 9298113886230101524552) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913457) (lf 1130534361507938372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288440841) (lf 95668450803758) (lf 114360350015526) (lf 3288440841)) (node (lf 516139) (lf 7379562415175108132908) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 9371954912317672259668) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 5534689829625983565832) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1279072875734867988) (lf 138549404860470) (lf 127556637229126) (lf 1279072875734867988)) (node (lf 125908377247941) (lf 9371846805035894243374) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 1062934733606715404) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 7305586270103599759372) (lf 3162371) (lf 3162371))) (node (node (lf 7181017131) (lf 14362001475) (lf 7181017131) (lf 7181017131)) (node (lf 44535388872717) (lf 13422362678) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1107970730551590934) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 936826793187737614) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13490004103) (lf 89620667088924) (lf 9076843001849941131286) (lf 13490004103)) (node (lf 101716973740181) (lf 918820090991263772) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068487) (lf 139651667968076) (lf 135804653068487) (lf 135804653068487)) (node (lf 132506990739664) (lf 13288824902) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 7748434236364146507923) (lf 1116988376039227438) (lf 1062958370958917680) (lf 7748434236364146507923)) (node (lf 4362575901) (lf 8265060173910305767468) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 9150666047623862812768) (lf 16980353237) (lf 16980353237)) (node (lf 66528440393833) (lf 91268592222216) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1335331) (lf 1116998271643877440) (lf 134155988795496) (lf 1335331)) (node (lf 963880284776317062) (lf 8855446057362144362542) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 828747553117241358) (lf 7986815079) (lf 7986815079)) (node (lf 3424537) (lf 936825693676109836) (lf 3424537) (lf 3424537))) (node (node (lf 90673421184014633310388236) (lf 17047249022) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323589) (lf 1008923970718318646) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 1130511269750145062) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457357) (lf 127552879132686) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335443) (lf 3228003) (lf 9932505108) (lf 1335443)) (node (lf 61026049777679) (lf 1135024762163740739) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078755400) (lf 123158187999296) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8855504637150434525356) (lf 138002668585008) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95118293049483) (lf 1116999920441557020) (lf 101166076067876) (lf 95118293049483)) (node (lf 65424633159703) (lf 9150593952646429409308) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120868937) (lf 9372081008709192351820) (lf 8120868937) (lf 8120868937)) (node (lf 112434528969722038816768052) (lf 1130537662861443182) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 188423) (lf 1008905283517022260) (lf 8707755016679445807160) (lf 188423)) (node (lf 17114341567) (lf 9298167914032467279916) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 1044920334828765192) (lf 123709958095056) (lf 123709958095056)) (node (lf 1024123) (lf 8707800026287440527368) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 1117002671837872200) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 9298059832039456702516) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 85222083657748) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 127552744914956) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 6789140491931134230550) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 1144046259834699888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 9371864833728054919240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203773452463) (lf 1130533261190987832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95667109314694) (lf 954857689941966892) (lf 134151425392676) (lf 95667109314694)) (node (lf 8120639541) (lf 98967589650476) (lf 8120639541) (lf 8120639541)) (node (lf 2056413) (lf 138554572243056) (lf 2056413) (lf 2056413)) (node (lf 134705544077493) (lf 76974940848136) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 466967) (lf 442403) (lf 114362363281476) (lf 466967)) (node (lf 1614019) (lf 1116988373153005614) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1130494775330652172) (lf 1925283) (lf 1925283)) (node (lf 139105000063196) (lf 8559928838321111941132) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12416491657) (lf 1117004865827602499) (lf 12416491657) (lf 12416491657)) (node (lf 936859236700815496) (lf 9150548929844295155764) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905372803301) (lf 828747553654112278) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424565) (lf 82472901722126) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 8560117995003019984918) (lf 9597689991)) (node (lf 16308920467) (lf 7379481341585722294300) (lf 16308920467) (lf 16308920467)) (node (lf 1098995421161226388) (lf 9298122893429356281928) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 62129454063665) (lf 13154345028) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1225005487863463944) (lf 918829992434565166) (lf 882806686598234160) (lf 1225005487863463944)) (node (lf 1564843) (lf 7896071249239915102252) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 9298276022413756923988) (lf 6510321693) (lf 6510321693)) (node (lf 140204444672231) (lf 9076464691784659927048) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14832345237) (lf 900825483422752832) (lf 134153707094086) (lf 14832345237)) (node (lf 8412670170696942895236) (lf 123156980039726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1130537656284774412) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 82472767504396) (lf 3293443) (lf 3293443))) (node (node (lf 11745452171) (lf 16107462768) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 1144024264971190326) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 90170355744804) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 7231952417295469838350) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 900805692213452828) (lf 9076897045045469675542) (lf 1006739467)) (node (lf 101716973625493) (lf 8855301932278463594524) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 9298113888429124780108) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662547) (lf 1071971070926241872) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704491029) (lf 1144009973803499566) (lf 1062963868517138480) (lf 5704491029)) (node (lf 8389107765) (lf 117659287601196) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 9372063005305799114848) (lf 16980353181) (lf 16980353181)) (node (lf 8121147449) (lf 9127198728) (lf 8121147449) (lf 8121147449))) (node (node (lf 1368227) (lf 1135012667535679552) (lf 135255768875116) (lf 1368227)) (node (lf 1646665) (lf 9150666020136072118318) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 891797947900542990) (lf 7449927751) (lf 7449927751)) (node (lf 3490077) (lf 7305793435686459179020) (lf 3490077) (lf 3490077))) (node (node (lf 130303739125901) (lf 1080980466318344259) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 1144031961552699446) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 1130517866820010022) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408215) (lf 675621311187435540) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p34226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xce42c1846706d14c063f187eca5ff1bb4377859107cd4bf640787a2a5f7131420152f98a76190a97bc5490b5d4bd62c886f30a76192a979d2ed0b5d4bc62d792ef86ce4bb69418826a5d7085c0d452e9866e155c222834c890f1bac31e8544890b12142618486a42701c490952e78866120a972c67d0ad61512971c44706991f7619f87dca5c300fc0ae92a2a5bf0a7c96b52dd806e1bc296bc17b25ad4b6e005800702514b66003812aa5af15ec02c81aaa5ab19f438686ee86eb0d041ba52d380d60de2968c6e102594b3e390850506361d14365d18f02d104c61da85610ba504b6098801302591b16075810e8c4b1b2c29686c48c4318942958620a59b1084277840ca5971c7c273809b0e7e17dc0fc92c990b21eb641e87aca58f15e42d752c583aa0892961c56f03394b0622784d4a57f020405652bd8cfa1b0a95dc67d0ad61b0a95cc09b1f2d4ade20e841718dd219e112872110cd43462bc857b21a1062e0bc802d03e2062a95ac0eb02294ace086828aa563020405f46f1810202c2376c6ed0a6a1bc20d8c17f0b3206c2957c31d24054ab619f84ed09de0d82955c86b0f9f0b6c3ef87cea5530a94953c8650f8b212c3e252a58a6a1b22951c081015d4a860a7814b015d494e04080c0a1cb494c872529f8302076c011529d852a06aa94dc20d0c894a6600a8544a52f161c1b3c33906cd4a5619c805d06d14a4e3ca8841906e2102948c17f0b2a1512937c05f24dd1ee642187b8a51f16b40d4928d8c8e209a3dbc84d0f6d4a2e94187fca513076411a52878a8a1cac34184d4831f05e4016854f031d21260bc91e5031d1d963b28848a50b0be4399434b866e0d2a941c84d0fd54a060bc818a8e671c7c399527f80c201ea93ec2350c8949ee38f82ff0e6549e62c485d2a4e71cac9395277866e15341cb834aa4eb469c32252738cfe1352938c54d073616ba937c1d9010e02fa936c6bd0e7902de0758110816702cc00480b6a4d71054071526989ea0d442025267862604840b452658b96108c33b5263863e498639486db0ea12a2e1858a8aa4bf1ae435385448e7f0c0c2fb873689631ca418f85110ea21644278873f0bae04621f3c51124b90f861f084b107cd20e627385ef10714976394831f0ea5496e2248156a4b313ec39f41198e4e1cf439f867d0aca1512089c1130016046292bc04706b51d7600c801301811d6e002875d0eb549562ee83d086fb01bc1be51078a321d1c42f88108eef212c3bb437d868211f42cb837ca1cb439437f9106a4a71c1c37d90e88eab0c843aa52518ac20d62927c6570aea16c2229c54f03151136226845309a9148e36c85230b5d49360958019018148960ba84f302dd000e00180012449492e27a8408a4930d041d7858d06f5491e023811495170be41964a5b909a209a0b1c14b02c50cc61988a8b0136296a922c0eb025d1d563948754a4870cfc0be80490045490621984d4a47f0eac915523d8ace0ff41b0523b9b1a362c26a52398f2220a291bc3a9244148d62b7804906b91f9e40787e6a46704a4918c019017d1e464278790a45f19f4377522d875e48ae2c69220a45303b4178522781d61e66022828502291d8e3b18798811b053c04652258a9a16bc8ef834c900720dc40151e7811203023c1d1e70f050dde1a08376a44747fc1e1522186820de2909c3412425487e8ee8d72a417482c3c1521d8c4e08ea3b6c76d0f051cc638f8730a437030490cc0190251485e2eb8640a42b1ca40d885950b321d52909c59b06f148460bf81b0a41f03c4094520d81d604a2905c8611021482608581070045481e0a88170a40b14ec361520383b208ea900c4f508b547fe1a0837ca3fb47a428c51fb8682166c1be51f982fe166c0d851f789de108420251f58c4e19828f9c43308c120be421882ea3e319f436051ef89de10128f6c4f123d71c9c39f47e3909e1f8a3d4c8550f511db63b688110a3147a64298812a3cf218442848018eca20028f2c7e7101e1e5a8f1c5d1078d478616485d10e351d3e394874ea3bf1f8c4278828a3bb053c06051db8d260bfc39a51d98bae187242bc7bf1096215a8ebc7650f8a0a928eac1d9046d474e2c585d2a3a3076430b81950409473e29486eaa39b14d429d8640a39714a42958640a393462c42d51c7811e17948e1483b8b221baa3b3c767107546a618091a8a3770bf48dd51c58302060c17851c383b2081a8e0c79b109a1f828dfc7270c321d0240dc71f103546f603380c0a3771c7c27586930e6946e68d0832aa36f1d9c3b980e28ef71f543bac8550ef51da63b48774a36b064410151b384de1f543dec8550f7946c61a1834509a946be129832ca35b03e4345845ca3570d042c9806f06f146a627585f10e6d469e0ec82f0a34b13ac0ab51a38e3e0af434983290e66468642987d4903713ac39a47dd8ad60d7a324c78f0c8f21343cd40c78c8e14cc32440c5818a0044063476b8ed61f723acc7591036149a433c74710ce1ece41e87b2a33f01cc0e747af90c21eba8cec43308b920e633087371072214e42a8852a337017c0605199865a465e0b591958fa6464e4308782a32305ac8c7c8690f1720643c5485f90c2217a8c6c85f10c21f4a8c5c7690efd462604b815901c62be63bd88550ee10cc604b809915f10cbe19882cd065d461e26f82f702ad461615a8309065d) (ReplayFast.packedGroup 6 0x3ec62bd86fb0e023ec42a68fc10b5a20a441387e30c8e1f7c8044fc18cbe426a7d8d0a9270e429a7d3c37f1f4e3f2c2d89085210e197c02b8579274916c62d8909a9f4f01dc1bf83ad207a3ec47e08fc50af64db49228fa6a07b40f4848c0d5210940f62d8903d212116c69ae865f0c8e16c281ec57b24e24db4413864720134d7481e924520114ebe9b790aa8e07152c38185aea6d700bc9b553ad8aae0d329d5c12506d116ce9cc90450b664e760918c42a15b00f484ec56106b916ce85b85b32742071485645b3a16e4e642d9939d027e42722d9c5b3275300f49d3c06500f54e961b392ed0a41410e2339042a07740ec02a9041266e40f297ec29325f94e8e9808368a147116c2658404a14311a423590b28b67428403292cb214516c641385218b6614842d847dd88ae1f729d0c06506ed4e7e03292caa13b0e2484e539d871241029cdc3cd01194e66030927f001604aa9cbd1df26dd4e56946936ea1470e841ca90a2a727464c0b453918af20d9a9aec05526b94e062bd81a8a6df15342d652fda52e4bf4984536b87ae49da9b2c71d0cfa1c6a972d2e5252d4d862a587030b654d462b3835ca68315e49b65337a52e161c10a92e4a5e747343745279a39649e2972c7f10f4a06a2850c39507124282856c3a1071242b2971c59b06f54b2e2c6837aa4b7137c92d528fa3624d92243c591090d49b62cc86eaa46716449b748398e3e20e28c4c3012311486e01f9380a42b15ec94751db8a924d428d4c57b26d5211e2bf884690c30c0c965485580ce48ca426c0672435212e0bf9214908b0cfc979483d80da491241bc38f26c12096329933690470cfc972482180ba4d02229c17908a51cfe38f873e90331c9c93644b189620f9a39cc71f0e7106260bc8188831b05e40c64349866e0d221a7c337069d06960bd81a486d30ce41b441a982f606a20d3c17b034d1d2639087488e8b1c843a248178e3e46a2407c71f23b51cd638f873486d70ce41b547378e3e1cda3a3c7210e8d1f7e1cd92e28f1b1f7c3c647818fbe1e023e6c8190f991fe640c88168fa320643fc47618fa21d823afc80f0ebd1fbe40787ee8fef20f43fb4773907a1dca3dfc84b0f7d1f2e42a87ca8eaf21543ab47f590aa1fd2402c86110091f0643087c0903f20dc4224005909a0012293c8250a4d20364118526901720842934809903e149a25bc80d096d201e40484b6900b201425b47cd901612da3e5c807096d0b6e3e682da8eaf1f2c16d40058eae00123afc75f00091d863b08004a71f164c1ba534580ae4d12984c05d26114ca61c89328a5a70d0496952c382fa4b0a0c5c55503154a5e02e9296a4ab0d0c92a52598e4e496292bc33f24ad48f619f923ca4a30cfc92840f7829a03da344c72b0d11078e0c081e28e9b1ca43a647518e521d423a9c7290ea50f461a183d0833b05f40ce435b867e0d6a1b0c33f06c1178e39685e28e7b1c9c39e473b8e4e1cea1bdc34106f509860c18260887f0d1421f47418e4e1d0240dc30510350d7619f835c86b30cfc1ac484f8b2e213a8fcc07123f148d619f9234a37f13ec8df52f387f20d721b2c57906724bcc1b2538d886611fa9c5c64d0c814db61cd936ca71319f437953878b2e4b529c2c3ad24414e0e0329220a5c700cc971538182ba4dfe087801901594df6032937b8b26488252dc5d70c351fae2bc87eb14b64b1a997c567265d1dfe3bf82db10321f3298ac26302291e963e887a48fd70ce43f5931506d14de601c927ea6ef017c03d53758012030a947c17b042e195c9475373a51a16b29b8c5910bae15129b7c33f0cfa4b9431e86f2a6db00cc93891df25c54dae37e929d251a16ba926c06124994da697685aca6471c3499152e3866e1534971535f86724d7a9b3c59925a94d9693984d501e610fa960c4552581148e2bb8522a67b05ec10f81a8869b0cdc1a641ab82f606aa981c17b0af64cf2423c17b268a087c981482d80da06c2291c82d108e148a9b1c15d021d4d862a58701258d4d7e2348368a5d705ec975535d8af64c1a9adc06b23fd4d662a685750cae16b2991c67d0ad64c8a9abc5d909a94d560ff82f0a6a701c48fd53518cb616b2238c47708e1213e1a0806f08fa0dea40ec62f0a4e20cc427881ca69f13d422e51078a0a441a9a6c15110870c940b74835908620d299bc1ef0aa60f6c99b534b86fe01ea9a4c03d00f51f2643087c905b54c762c6931ca60f05ec9835347815604429a2c57f06cd4d0e29d8644a6830a4c9845327807201ea1bcc3410b1a0ecc1bc44638db24c9c3d2445f88be12ec231533980ba4ce21afc33f06bd1ede29586448f371edc3cd533f806e01ea99ec29303554cbe19f8043265d4cee161816e84ef09dc17853398b064bf494ec17b25394cde2ea85f8a66b0a0c089533382ba05ba998c5370a72008a97ed2fd0fdd4cbe200835c87ff0ffc1f884d4a63b158498e447188e21352996c15d007e02ba995c6db0a894ca60288582a64f1f444235325909e2074293532388ae0a0c363532182ba044294ec58525394c7e2eb861ea63b0eac2e9531b866e00ac1a653198bae191298bc6650b12191298ac465025d4c4e3329216a6231dd43c2530f83c20bc2986c02b25d14c2e0bd8585053e06aa984c17b0b0e06aa983c21503514c1610680c8a6071fbc97e81a8816f057401f80b68b07)) (q (ReplayFast.packedGroup 6 0x16b441487e3069a11040a081111a5d535e0f68d38a9ab00ec0228d071a5e05040d98d4482cf048c0b3481989ee2062304c09d02b117f62fe86090a89534e2b3856508b1534627f873d23d61a84a6254cf8e5a177426a54cd8a0a1c8426f87caa99710cc22d54c9850a5282a63c33f0686100aa62c6070bf61512a61c6a90d761512a60c5350a521b1aa5fc3c7077e16348ff54bd8c1a102aa5dc4df2961507618a941ca973058c3ee8406a96f16dc1b683bca96b15ac3ee835f2967029c0b141fb8996131424141f783f60b440fb54b18602025c0ac54af885e101aa56d1391e3a0e1c8a5531f8cce4c7aa55c4f929531abc39e54578e3e515a885c2450c56442aa53d3ef09a9529627f91eaa9370bd4120949aa94714ec36454a18ada0672a4fc321293b1b8411ec5130ea108e611e82df0471526e0ea81f8a933183420154978c765242a2bd4570e6d52563b584b6a9271444a48c3210ea50ca6194918da31a1d12a47c43b01ed523604d8fa0a91712ec2415489863614343a354878ece198aa42c51324b94fee39e91eb0aca4fec30f52f98a6a4be2a41c4e70e6d520639086d304b24aac3a2547f80da4832a3ec68528114a9e9538748a43b02e490e547ba8f208923e1c7570f860a82a3cc78b0f6951de0cf81c8a8eb15b42b48740a83b1414a0e547383aa09140fc54718bee51be27387388e7f139c39f47ab85ea51a43ea832905ae0b540fc826f0f7e1eaaa34c7a90f7a51a2a36c2d903ce09b2a35c5cd03a151a60fc82d904dd2036358873c8ebf1d7c40654678c1617fc2a25465861e41fe284907ea8c70c3c3a2546190ba509aa2fc2ff0d361cd2a2ec19104b60a1aa2dc62b0e8d51662b3835ea8af1f3442d54558a1a507aa29d1a10e6d514622e944f89961022a26c4f10e791f463e883dca897067c151544985fe215c39a5447854a51163e28786a88713c4a1e54418ad60d72a1fc43701ed460e4298734a0ff1b443a24c5783220a225eec43309012e7e5cf943f23061b443698bd8973f2f745cf8c5f18ae1b4c093869720fd20e620b8838a87f1a443498b98a87b183c8f5543b85061892a1cc06f241950de18d91910e8950d62cb8374a8671b4c36b8ceaa86303f40ab485790ae09baa17c2e5040950b616f8204a857138c3488734a85312cc1f154278d22206aa12c31d0475508e36b8744a8430494152541f862a5076369874484cb09943e4541ba8360f7a0adc2fb09c20274081815aa8371fdc3be54198b2e4e0a3e8c7d110b5505e1e884d4a82b48d41059413808e4d42a08c06f06ed49ae04d80bd048605ac935940f8ee61e22a06c55b00594e7e1d9939ea817161c0d4540981da09829fcd3f9033948c637a8520a3f701a48fd413380ce48c4099540780ce04aaa02c23101914a5e20b9296a80714443a8540180d64dea9d6c44b27594ffe3dd826ea7fb15ec3839270a7f714ec36353f98156044a9a1c53526854a5e1a59301252d4f9e2b793e6826319a409850098ab640229fbc2f127eb1a0413053f38a9e00b29f8c56f00920d829f7c08524a94fb60f182f0a7d714ec29586c6a7d3153c2ba8657277a00b29f3c04906bd4f961d48844a7c715d432a9368a7c315841da88448fbb011c3ee4845808621129efc3e30fee201a975c58125d54afe0ae92bea47f01c491f53d984d24f629eec06f24554f6e2ad834aa79f16349e753d98ab206329ebc3cb0bc54f561bf93b0a7a7019c05f53d180ce494a9e7c3af25a54dd69ba807aa79b0e047d353cb80aa19249835369a6d20d9a9e4c34b23be16b2016c02d03d64a029e3c059052606aa9e2c035070a063491c92c6a78712e424153c18a5248829dfd307251a49c29dec791105216b29ddc061077201ea9dcc0350a9e4ee41a687e10fc6191c41481a9048a16b29dcc39b27614ede0ae8170a76b017c99f53b3807601ea9d8c55b250247941a653af85be081a1bcc06506f14e96032922aa72f1e440c653958032045298ac3b100f5402601a834d031a110498a440d8af64022203c407097a1032972c58700ba085c972535f8b0e01743239305035147ee11885952421410e2349042a1674e5c9b550a18de610f434280f6a12b4a0c1b34fcb80b64d7a2d9c6a10a8916c67e585b1037a16ca2edc1ff0bb642827e0c7cb102516ce8fd8057216e16c42d9837f01aa4254859857906ce4a0c4138fc10a4147ee85b91fb01aa424a9c3c1e10a894cde23586d8a607115c1b052f18af2153497852f38a66186a8fdc5b100c647ea850c08303c541068509040a1671c1c0dc908ea14f12a485350b18b224bca854c6b708b1429e24a8ceaa133116408a509787aa49da848c4ef0a3d422e28b8170a11304845f3508789e21d02842c51702e940f60309244a077164c8ff500b80b24c0a7e4c28308b13f1e40287788b6316cc1bf85b1076642347e5909b1f4e42d22d8c5b121713ec6276845a9f4f015499b45b19f9642dc2d981c91f4e16c47d890910b660dfc37d8701077a3f1c84d935d0f461fbc94b90b1264604e48054fb186fe0eb4846857b0df61c047e08fb126ba191c41393ae9f6342649c390968b630dfc7e585b121193e9e7e590b70b6607247d38fb106fe04b481d4fc780aa42cc99b90989f6301dc1bf83ad207a3ec437d87011f924e1c7e3503d8df61c048459387211140269ae865f2729) (ReplayFast.packedGroup 6 0x184267806509020b841758063046a024c09c8d6682f705340a582c3021d024e10a8121167101fe064804b05d6052c26482e1099e35041738d7301963454030806300ca36ec6f782351c3212040bd858708d20ce403f80bd06d6298c3f6811d01261d6a173c05f00ce345409e8dba8193353c6d782e7019221c403c84d305d6052c17084c1099e05bc0b8842723ee0cd40df8d2105920b0c101845b15510b9e6d793b30aaa0b9c1e980c91b5e353c4388e33019a22d46e18da7006a156ca64940c916b155471980cd019236bc6a7887123ba35ec1cd83831b0a48b46bf455585ce03246d78d4f10e238cc6a38d390aaa351c01a855b07a60d2c3f487632502094403d8d470296133c01c8d2f240205c4223842518a515561cd83831aa648b46a542e79a9e03241758daf29aa00ec10182e7263e38cc0a6814b05c205bc19a81c5037208dc09488b51172297c2aa4aa9a7f6188252fc0c91b5e353c4388e4f0992133c733859709064e822aac14b166a297c5548121012e34d2173c0c91b5e353c43894d5007200ec006800f1c660bac0a6814b09920b8426082e7099e14b42948565051a11842aa8667298a1d4ca6c922102de0cd40dc82c923ba08dc45c81290dd62d545ab8485173d5366064855d0a52399e6a780c91b5e21c49108e4e8aab03242b282eb1b5e535401d820309821552727ce4f0736399a727ce49071e393a733c3831ccd535e29785310045535603d8dae90e3159c01e83b710e153268f2834aa80b0eb4a0053178bae4c5a6a7cd4f1c664774a0280d51a5550166a780db1c6539ae17582e11cd5353e6a78e33019a47746c153bda3ba48ea998c6a10d114c161ce83a31c994816350873c9f93050c6cd4e6b846e22d2728c14b02e13896902861c9bf319240d44deb8052009c69c4de7808a53226d7cdaf1a4d370e8ee8d6c9b5f477471980d101ae34aa6d6c05d2429369e8ee8d7a9b13011c3624d5b80a20da26abc1471a4d35162eb92909a7b0cfc1a083c29a4305340a584c1099e04447e4810e9a23159c4384aab8aee1bec2d74a558a9a153c70a80491bbd21c61fb835c8f3f05340a793308aab1cf431040c99c663a6c43882eb040e134c26084cf01922aac6b18d21007a00e4205845b1a7a29543cf8d1107760ec472785551c9129560f783db15e6295406691dd1acd34f626784c1007a00e422d84d30816358c0f78d4507b62bcc52a8d3d26f6369a52ac14b01fe29526a2c4cf098200f401c845b03de1e7c6a28e6b15d212845794d45a6f639242aa8e4f1a4b19a421545558aaa196c2bc838f1a4934f626984c1068e0e0c2058ae89a4b4ef40c54d219556358c8ee80cd1a15344606d8e4c9557035c6b148e19afe50146fc4831829e50123dcc8310fce0d2a3cfc79f009200f4688479f9a3200ec6f140c985d60b8406491dd0475065e96d8dc28193065c066814f0192364a0cbc7b905d6081c43881970f3e23840128d391a0e1554940878f0c8e2aac69e804f25d52aae3298d390aaa0094940879110522aac6a981bb1a1b051c6a24aab8aea0e9c2d647b985d6081c43881970f3e23845558d390aaa194c012814b25021e4c3dc88b51a56086c4218254955713042698871007a102c1758207032e1e7c470814f1556062c3c9882f104a033405f8d7a955700f40a78de307b62aac10d80bf1ad91e7e4708deb0aaa356c0c587970fce1e7c01e80d71a491e7e6ad802509a6052c260840b1caa0f6c52a834f01ae349401c80ff1b5d065e43882eb040e134c0a6814b0982053c921804508161e7c72a8d5b1b5e0f6c0f78a55032e03f455e479f8982134c0a7814d2486102c43882eb040e011401d814f029a490c01281970f3e343406b8d189a1b07bc0a583db0aa620945558a55157a20c410b87e706960d3c0818d9b1a1a06dc1cf8dac8f3f194c2ea803b1a0e1e7ca6a8d3c8f3f085c2c0804f03521e7c41a862e91c32384a6b8d5691c307ac0f78de6917322e410d82151c0d22e626984c90982133c6b78217247522d60a780c890e30bac10384d3029a13040a788711c4a350445c8ddf03e222d4728840a916b377c0f8814d029e22d41ec83db1c3a385419f802302fe14c46c4835c9173350471282eb040e134c0a6814b0982053c0be92430046102c70a83db116e025c44248719a420bac1038871029a053c45c81ed03de34e40be802303de053c0a681ed1a72490c26084d3081634f417582e123ba08d46959305042a17dc47053059a7a0bac17084c1046a34ac10a91eb11f922e6175820711713a2e186832a916b05340a788b5116e008a735ce6b07b20f546a34e6b9a9e0f6c72648b9829a053c45e88b89ca30cfc45cc8b90045380e8ee82349a430bac103814d029e355c690802302fa379c0f588b89b130ed41db81ca9a430bac10388711c06355c0a7833f06823944735802f0b0e01746908de703d6156c9408d890f1d34869828e8b0386035c6904d898c8e4c1c6c453059c060d04735805d0b0e0cfc7288385260a1fbc1b3530580ba161c0a787a326ba36260d493051b1121c60a6814f02fe008c74d84c109a60cfc20594d910e1536e9de8452a9b31304269833f081607b445b8d63067e0f6c72e487186820cfc0a594d903de22dc04c8870a9b305340a58d471a9634e42a981b3036a06dc6a28d071aa600ac1cf865b0af2))) (q (q (ReplayFast.packedGroup 6 0x23866ef8e15006a2382423c05d108d297e2c3805d0c8e4a6c0d444d389a63a6c0a5814f015a080452f44d389a6132426084cf1c0e395473f8e6f279a48ea52fcd0d1a7229543c7864725d6297c06a8d6e9a73393406a8d7a9a1b42dc06a8d6c94ab00d42ad9280832f052c0a780ad004f1844057402580fe00941bf8e9b265e4c1474d81971a3500960cb80251ace01fa012c025004e39da026c2eb05c249f2013c07f004e494c52a8e32804f38cc0358a54804b009469c8027009a37ac0e08d0c809b3a6c0cb8d39005200ac6a5804d1bc5352e74d819708a7052c0a784529a73065c74d807f1a3634e403f8e331a9629546b4c06924a5352e17582e1046e031452a4d3980fe38cc74d80250aba175c3328d390c3618741fd82011a963a6c1fd85890cca175c322820d1ad208c452ac0dd14a935a674d83fb07a6014406e8dfd1b6e502c8e093da9a97037485b4d399d3601fc0cb814b029e02bc30c80ac9a43005c94c4d07802a005c2ae85d70cca16242a285d30c821324170926091c33a6c0a5814f015e02b41e981e50402377c2ad88318696479494041979c6600940cb8d9b037620c40a08007019200fc470483181a235da0cbc197000e032474d80250aba20c40038e6b01a235ba3f6c4c905c21d4a0cbc197000e032474d80250aba1fb468388318bae19942c488310bae003400784c11a961902683c19f000e39ac0688d7f25ca362a3f6c0070192010c1bf87ed1a0e0e1c1cc8e629a0f39241c68e4c8fdb19ac1fd842a832f001c064802500e63a6c3f6819f032e00fc0a180dd1b5520c630d80a90c391fb60a18025000e03243f6803f028e06ec6d147ed800e032401f8fc8832f163400380c9008215740a684c9099e19ac1d792490ba6071c38781290905009601283a7032d0096012819780fe38840cb800701a2494c6c241979d36037468d8e7a809b10049504025809a009403f87ed1062341c69c8341032d341e03f80250fda0d046838197973e010c01f81969a0f01fc012804d0fda20c474d814d029e35a49218d07216e39fc70e8dfd0a9e34826b4d1dd1c2a03446bd4d078ace4f92418ce9b1b6e001c95047ed809a009403f8e9b0fda001c0358d1b1a0d1fb6418804d004a1fb469ccd691a72477452a4d399d360bac1708d389ad33a6c17582e11c3a34e67018d388fdb20c42a6804d00fe01cc3f68e1d1ace01040e54d679a363a6a3f6d1dd01a235bc3f68d21809e4852418c02500fe20c403882eb05c2477411d91f890630d045cf803f00e220c40a188e09a0f387452ac0d11b0523866cf80d11acd1fb626984c90982133c9de41979b4a04d40cb404d809a001c06e80d3243d0136026807f0fda3a6c0a5814f01ba02b46e891e51bad1fb6950807e809b01fc74d80dd1b4d009603f8d0714aa0134012802b01ba371c74d404d9d36052c0a7804d01ba02bc68d80ad0fda079410087e91a4242da3f6c3d31a8e36da229c2010159013674d8007007e114c6f783d3009a1f8c6a380dd1b6d114e020803f000e0794026879108a603446e1404d809a05343f680d111c215e41b4846523ba04ac6b381351ad123868ee8d7e809b053c028804f009a23826f7c14b01653796080818c94ab295470c4dd787a60fec2008e1d24ee38526e8ce9b03ca08042298dde9b4f052c0a78da694ab014474d814b029e369c74d814b029e29540578d1b015a0f4c2008e1d03ca080470a92771bbe1fa4690c76308a529562bc814b0082377c6e880431c2a29542bc83d3069642543f04d0780fe01cc74d8d071c3238a40288d21004a375a690ce290296053c0578d1b015a100470e83c10c2234826ebc5791d36052c0208a551bbe4f8c70e83fb1ba302cc0f28453212a1e3a683ce9b09a6132426084cf01a203746838dd1247639fc6cd8d1a9ba315e474d814b0cae37446db92a101660094021804103ca378c2a794da9ba315e402892ef26b1341e74d814b1cde398c1fd8d1b1a0e02cc01280411c9207946f293592472114a6e3d2a11b6f0fec2008e4c9b4f009401580291c2a377c20082010169366e00391dc9ae708340d44d4f8c8e4a0c9d593089a97046426482e10ea1351e2a6834a9a230ea46884d41875234aa69cc5d70b26199c3224d35a3fa1cda695c3f72469348632a8c469a370fec9504d1989920bac170823f099e12046b48db71b8e37446eb8467043e2d7268ac14d029e535a689c4c90236133c24482e105d608d46b98e191bde38a4717821f08da2d72687c5910c89342e01c81109a0f010c1fc92a098a70bac0a5814f015e02cc0208204973f05340a7817f00e2008a5aac037015d2aa6286816a94c715242d64a5f9c3a39fc9758dfc917313ac1828736916b4654195475b829605ba2aac78110ba1cda173c50d28aa463c93340938dc211fa03fc07f01260b9c06680d11a0d0b9e04980c905ce341c6958067027a34d2173c09300fe0324025814b05c2036c06b8d1d1a1601ac03480671a36344c687858702de0cd423485550fe21e9417345559a26161c17582e106d20dfc1c78383018a347c68c82370ac219a42c482c90ba50b9e0d4817b841a0312049c07f01920184032805f02f6024c6a580cd1afd05ee69a80cd1ad1024e0a5816f05c211a419a80c9029605bc031800702f6024c09c8d9a81270324003814b02de13240bd807f00be) (ReplayFast.packedGroup 6 0xf6439b554d86120ad4195553b81f254eaa28c4f528a14a4e949869eaa972dec9d68c0484b7096c0758286aa930be439a55478d6239aaaa2c11b02d1550e315947aaa8352d4558553f8fa60cbaa9ecf7901963f72a9dc08f02a554e61688326aa6f164437955358322082aa99c63f0ea954c62f98c90aa5f023c04d816309fa3242a96c1912a171844105549ba9360bd43d4950a9907105c641552b818a3f42a94c0c51fb9549e05e8fdc8533464c05e8299096a05aaa7ad4f51aed54968d88118aa47183492c55218c220812a8fc2f71aed37e602c8df8aa3b174438e5455a8aa2b42a8dc18329c54876a44921d1551546639b9517a392360aa8ac2dd050d544e39681dd05e11ebe0cd86b505110a668c987af05321f22a2ad455163952d628694b4a9b7536c07255118f66089aa87c0bd16ed543605594deaa171f5419651998a1646628dbd1b70f1154262e681910391541e18b816aaa0b1e1427188530e6d540e0a6825b234d53fe275830529fe055aa80c10929654f1605e8317278953fe8e4881aa5631eb43be46f1a562001c37854fd86a2532aa53c1610156529aa7dc6c1051553e60828109004553de8ca8164a9eb1dec19654f3861a0b0445a8db6a9e3175c10254ef85ca09ec10154ed89ea46c23dbc5290f6d4d1e30d803f268d53ae17282eb270d508e1e19423078953a61728288a9cf048c5fb4a2589c61cda344c25d0d11288e5118a250a8953962f88af6a9c7096c01154e189ea0d449b884588533088414c81648aab0c0c27585552605537e27e8162a9bb50c4003803d23fe0f12a6dc7690fb54e1e8e2938705e1536606294711fb9535e03583c2a70309349c054d58322072aa64c5cb0ce9480e1909202a97b097417854b9867e0d041de54b5817a05aaa58c52d0a521bbaa41cff70e023fea425c06d109551c605e8b5ea8db4654193545f80860d82a2dc6830a8950de1fd842ca8630f1c1de806523fd50be0678f78a8530d44201542386a610b2a06c6490311021e04381e284eb081413a82f0a81704340b153fb8c7e1512545c24715154fe621a8458a53717dc94d53d783ba4f5a977c0f90d164bba9f1c76b06554f6e40d80f90d16117a9e6c5cf0ce14f16285816aa77f464c186816aa77b1dd46bb53b18156081a9d6c0bd275704840b253a5830a07229c0c2f90e7e218442e82d70ed60cb29b9c1270a1605a29b8c4cb08054cae08680ab02c54c1e2f79482a60b0434977530389d652c2978d27d0cdd4bbe1a8845ea5c7205c27591c929614b0e13d8208a537026c0fc52998322074294bc19b25030764102527d8c6a18e42a2526b89fa52e2930c31724d5492620d9296a48700fc9fc521f8af64efa883c721220d0aa61c282a894c715ec531521585f651b28fec55b278942ce1cb90b2881b0e5c20651e5870a4bc26fac56b1be9477618c945a9bbf13e46ef4d078a96341a470c55911c1059e2858166a38313eca5e51a38a1a50da8c6c2fd2861462601a93b0a15b015498350958602182270cc50d1c31384618a8e109b070c146c15009806a4f6a7e4c05d28153e9e271945e9cff00cc9d64e6f860651c26a5c2f923450ff62b483fc84fb09f46a54d198ad634625cfc341173d39ae27f873c9ccf0ee48564e6380e24b8a024c04925853956393814b0e82184c30084d508721512727c31f24ba4dc43a84e4d8636464c42f850d1c3205a4366811b09053926190863f035e4752717c4db08261462304c4e90c1138a691a932f0405388602f81ca9c3b042c0b14e1986361d1270ac4e301fe0c140ab4e118a12508a703c509061e1b448c68dc29c0713bc212851e9bfb0bd412683269beb0d6427e94b49bdf1394a584deb8a1a464c42f8169052e1d126bbc4e91aed378e09e90509bbf04346ebc6b708b937466e385450e5609748d34dc7835e18e48ea4dc385820cba6ddc16b281e03926dbc50b024605a26d5c2512311369e28387210a32441c408862723264abc05c816a9b4b0b946cfc1910409362ea178c569b0b0be4a154d8389d605626bfc41701c51dc6274809901c61dbc3b891930fea50a40b54d7b8c3249626bbc09902b135be190863b0e9d35b636f932a9acf0b64184832705230a4411043fd808208040ce42d587de0ff426a42a98af200ac2a682a9258e128c24c93a306990aa60158829104e1f8c941834d091e356a153c2a905aa0a9a403c32101890b4e16988069a9703b49fa4d39809e4e0268dc7e30f22402268cc0472605344e1dc93a49a1b164c3204d078aee1bdc2d748e184d60632418c00724411e7e9b981a889a71c042d744538c821b84a1a404d8a9a0e6c90a4025804a349c26980c924a6134c0648d671d36114c026837f25421004470814f029602b40f283d31a3634e40cb8d0c89a701dc026c07f1ace3a6c0a584c9099e053c68d80ad08a64cbc0f2804d0f3e012c032806300be018424085b11062393c2c4858b09a6344c68c4831829e052c05681e525420f4c74d845311c2065c6a5404d9d36359c9978d07009a01ea0cbc55b106101366b392a11d36053c0a580ad0c0a079422981971a36012c032806300be393c02684d311c1341e6b38e9b029e052c05681e5265e346c0de81c5270635b40258d0700be01842698dbb027e38426b6d33f0191359e00380370191352e7248df51f4e35ea418c0351061)) (q (ReplayFast.packedGroup 6 0x550e17a832c8d530c5c35455418ba201eaa97c17d03060a22a3dc6b723af13e48eb53b790a21cda959c3172acd0a6e05e94b523461e143c487570f660a6c1104227844e2df2935c8510e69463e143856d0515037e0ba957f01bd16e6313925c81bf4edc8c785b92b72037c0b88e6b0d622064add831703aa1aa493584a319ad49ae3da95b08d5302f467f957528f252d22dcc171231e037c73586a90d624edca918b0103aa090c18b94a5017a1da43c287890f521ecc110819f017a090c2f2926b2b0a25344a585b917c549ae2f28a29144e323c2dcd4c5013616e49d281f6a31f037c0b88e6b0d6220645b484a316f1037eabf80de85b71bdc15240df81be4edc0f982db16f6340467c8c9184860754631c317017a324216dc0df05b64edc63181f285b74edc0b880df03e60c0c16d8b7d16ee14342f8918f0669475e086919ca31f0b749598b3b16d2541493342dbaafe0b6a63dcb6d091e2da216dd3b701be07cc3458c7b05b53246aa194b498f702f418b81d504861da43c487b3044a318c680862b19f1318e18b8769017a0754121871f060655b409082912b050b6e5bd8b7d16ee0c0c2f8873310a2464c113d551167507ceadd8ab081bf55fc06f41098f160b6a06fc1f30bca042406f8c63066a0b741838289030a089c0ea87690f0a1ea40fa83031971089e113959a98c7042406f8243066a5714113c5cd0e3907ce0b880df0212089c0f981d5062e02f419a82dd25661da43c2878910a61dcc3d982250c4e19bc33985cd0b9e103c072807518c631446308303285507ce06f81f284b71e1c3bb8148844f090c0f9c33516fa0c1cae2850d1676173438a92670cde1b343c5862710d21d22084d3b71601037eabf817116be4edc0f985e5044e075412183170d1602f406f808f0136502c3b487850f12214c3d98221033e31ec27e81631bce04240e481c70b9e096c03d805f2af931ee63d8c9109c60c0c39c40df817a07541218317231e3404a5a87850f121ea43b987b303ee037c1108185033e55528c7c30303f21e9c3d6919310b205ac25787389cdf07240e880632421089e5af8317276e2c84aa0878510a62c7c0f985e50d16463c35b95a1161507ceabf8b5f017a07cc11381d523ae05c418b808f276e49ac3b487890f660884112819f0c4e19cc2078e6f0ee654bc0728de72aa939be05e831703aa1da43c487b30442067c34583031cde0a6427e876f02c6379c0e3807301c949ae05e81d5062e173433787690c4e51ea113d1d716be0c5c9db8b21231e4edcaa0878b10d21e243d980bd0a1a2b442e6866f0c4e1d2411380c5052a3f428ebd5cf16bd1da6a5a8cba83e72d7cabf833505ba1da418b926b180a552c6808cfd03e604843c386d305720b3c8eb526ba76e0c5c8c7830303e74edc34595d3062e463c0ea824302e202f414c876f0f4e038c0f9840f030a19dc14385cf02ba49aaae9c317231e07541218e6f180a33f405e82b91ee61bc47e84e6f9cde57466498be305ce323a3b4c317276e573cae881d50b9a19dc337840f0c4e51c43b455d1862e2c8405e94b50f121dcc071840f2b6d573e9db824316015736a0780deab9721a4ae4c78b1b6d4ac695881f883470c3c19641a1834606843af55c780ce04a2ae2c31f2b35570e2e5871cab834684196557599fe33dc18c862b04494b2627a8402a53703fcaba4e6f860639bc964929aab7f165c37555bd86220c646034299a3260a64a5a8c06aacf559c68055bb96421ed458d55b98496090c58d557f863e0cd2a2acd012afe33f28c7cb212a82463ca2a55b78b9a19da148c7850f121d5c3d98290ab171e04ac555b581b23b22ad9c7790632464ca5a55b189463342ad7c60f294956b63bd832a8ed3038c3b4822495f32be407355a989ca56a2ad5c3131b7556a607f8156ab4f017c0318234a76f05d4161833503220b0c9db55a58c1e50b6a168334a6ab1c9c27f8e6b294a0a0c13c935502c5568ea528170ab3356645be4771882e1dc20aac09902a956862718730ab3f0c146bb559d8c4e52228d2c6d322251d9618291a48e1321943b282b90e11566e5be8b3b2b330b9c5bc468988721b7435286888d970c6c28686cb2911565e1c28f12aabb0c6caae559585860cd2ac9c41707c555ae047956aab233bfc80f813520ad563e8c99550aa330c142759518ab1b04e4770558b90ba1ce2ac0ce351a5203446ca553daa7a3bfa013c02704053cd609095809dfb3b1c79a80d91fad3ad67638eb5019e3bf2ac4c6c10511096e12d958780c204a2a95d4712a55561609082b92b073f4442a904cab030ae47db557f8da6468aabecfd1027e3ed2abdcfcd1fa23f5497e8fb4a65713e499555799b26349c0658d62aaef162c3755575860a4694a30c78128c155ce0909062aadb55b459d55718f1621a470c556f8a160c6c70881270d9555b66008c070f6b0c5caaf47698ed21ed2ab5d18b1b054be62c892f90dd5544605e94b50c5654443c45569863a0cd2aaec1d9046a475405c86272aba2aa20cdc19b1b15559eaaf8cf8a76f0b7416f8287276e46d2ab2c37f0b5d558e0e881c900c606c2ab0c32502e9557e31594b52abb463ca4452498ab600d4924555b888a447294bc60b252d55660528202aaaf0484152555580e601d40e585cf18c5554e25584a119a5502e27c940aaaa31434933554f89ce) (q (ReplayFast.packedGroup 6 0x32da04acbc1180233dcafd825906361b4c090944681231a34a5285e51cd61a2cab695bd01be0a6c5908bc7145a28c467d8b7d2c72094417d81d504b202f49d682990f0a1e243d387bb0eae1ecca3981f504de1c8c3928221012a02440c380fb03410a6eab6829b0f6a5662558c31b2b9641fa346ce6b2c6a52a4ade868b01be1a345908bc719f62df46038cd704a20bec0ea82590562040414c93fe8d1b56f4345829b0d1a32445858b3b15622da411382fb02020ac43c292a78f7a09ba585cc63296a0b440ea878516162b443de810123470ac41374cfd80124e52648c2d904b2318c59d429b81be2f04600825905351a3606f8ac519222cba14dc72101be2c6c5bb950f17820bec0ea831702122aa2136c5bd0e3507ce0f98c1e842706f438d41f382e2037c0f982131a024acc5e28c0516f6143412c831d2c6a5574a2a8cfd033e02e43698121255e189c953421381be084c18e9635066a0a6c3e782ad03b21a3467f8c070d260964090962b04d91a3617f81d92aba48740d9885104064c1c05595d084275814ab682130d1a0b24acd824b017a04847ee885520ad1a3615890eb04962d7a109d6052ada096417f95bd0e3e33ec5bb950f1552468c3c2878b0da61d5c4348cf729120b2410982b121d507ce06f81f3163e34049598bc516f60bec18e9635180a512c67e41f381be07ccb1a868d0f9f2f1c354cbc305ce2e2a346d5850536094406f85f1221a3894888869319fe5614181831d2cae2fa214dd5dd19ed07ceade956d16be581412c81f30e3e1a34181829b0be20754b0f82c90d521f3c3499622ac3f5814158961eac0b037cb028b2eac3f07cc2f8912b2c8a587c65d5645a3b2175cb22429b99f62ddc18d81d5053655b2ac1c0bd049604841589582ad07096409082b10f0a1e1c3ab87c50542083cac155e9a396296aa72d5e90bde5392af4d5e916355a060d982028153064c054565dacba0bc2b3fc3cb1a1d59f60ca81c8acf7080c2eb85690c3559e600d8015017d595637092e684db0bfc3dd885104da595493d567785620a9266ac69719a959d634086c2a9db53b44fe560b860a582ab39c03f021d02a60548202ace30c7cb19566f8d0e10ec1305621863a5882af5c31b2bd559b610195a103954a9e18a92a7055559aeb328eff1ef2036488253898e364e2438e5665acca036c06e8ebeacd33fd488280d11e415506aa081c6accf4414b32cf9d01ae3c82b31cf21205e04d483956618e56097c178565f8a7214fc320565d8a820084130565b8032002c0575659803202ba90ed19310be4872b2bd44b196d59562f28185250135fe1258d7eaca70bccb2056518f6a3232631c24b18c553d617b94f4ac9f173c337564d85fe4c1ab25c4e523923e9ab24c17d02fe0722b23c1950d9152a627b94a8a5f32f0c5e38b8b0da62cbc5e0824b0c564be2b22c5290c85590e1588c04a553049495452f9a21e4be48895641861e0af4195563f8fa6217c83f544b8da6512aaf8c0cb0291470619f83432be24702adcc4fb2b7158f6211963b8b9e19dab13c1c92c4e073aa25c315056609642868e192346520443280b903a61f14a258234ac73301c1598cfeac6f19f43755635863a58ce1648334ab73184c34ac6ad0e8116ce27d92590e7a180430985b28d1b0944adc8b768a4f1a3434a8526ac6316342a2562f8d5e1d023bfc67d29821baa304c2590efe1822aded5bd16760c545be562d8ba2073ab15c3130f82464c1508165033e02e411a537f807e4dfab14c3091bf9079e0f387c8ac4f00eca5051bba376584aa3bc18528ed4aa618a86d725523842b12c2b1057e300ab11c85d0e6538962b28e24ac4307648e388630f0a4872b0fc62b225958762b1820aac371b3438d5619aba6132c93451bb8f0221748dd56178d661a8c9fd56158abe1b22b09c4eb23195846359871c89cb0bf4272810302ad583e184832aa38f0c14275877510a6471a90ec31b2439583601c810eac17567c8e49306a6e70c4c9b951c79b06471c39b56098d2644ba093c1270a160a94a2281688f7f1efc3c356078abe1b0ab02c0df178e1ed45e056038d661512ac5c4eb060a562c6c156018036003405755ff868a0cfc22c55fd808200fc14355fbaaa233eaafccf7b1e06032c7f053fb8c7a4feaafbd25300d6017c1e055f5800e044295bd2b7196957ce0088007016157c600e800f015957be286831b02d137ae18d8dea95530c6c554555389ea102c2658460a0130dfc8044c51aaa631442518c60abdb4b6c93f55eb86564654aa855e98bee3232af3c36d078957960ef80a12735578604795e081bf037c0ba55e38aca188aa43d4870f11578607c816281bf0b0c06f55df8c4e02e411c55dd98020b9c67d55dba81e0592aecc53b0a661bbaaebc7770f0d575621995d386a24802ae7c5650c395716a48874f0a26166437755bb80da08e206fc0df02e956c6a2282a0a323522418d850d232135a611d8d69046d568602f9252ab0b2b4459082e7163955f62b4861caaeb06bc11c530f8e5a4c3aab3c4332aab13d41a88458853b217cace87210626464c42f8aa9053a02e43e481d30475037eab480de853b0c542868e19053a05a2a2ad455180952f639594bc9dfb13d49204eb59d6a3bf406580d31eed33262518cc8aa0313f4a8040df81be0b0c0ba54218daa5082aa5c43b09a9) (ReplayFast.packedGroup 6 0x2c6c60086d519c928b6048831f05321d442898c8c85331f3c048831f02e20cd416182ad2ce2052c3948299196a09441518b011c92076490182f10e961a14377833502960bc411a9455036610ec5e28b0085471b3418f87290eba324c178822b03b249745688ac50a2609640938b12853302443e79671063e0cd416186cd196e0ab4062947125aa0a641258b2f16f61a4c7fd429996ee30045e08299041e0c449d68259288a0a8a14ccb7719f230045e083110e3e0bfc14c47cf82ea512c048831f0f9e1d442898a2c980b0484a734a2d825a32dc5f4812120aa1b5465547cf82e2024418f83350586512c3e78a2d05860c7c0a58729017251c49578e4903b21d2c17882350d0a324c0d986ef08762f16a538202945b024418f817102961ca4a9481d905e2324c00c801301da0304a8692b7085a3f5a3e7c17101220c7c19a82c30e52052c8e2944b0f9e13fc73594a50cfa1594727874b0a2633ec9b3858b178a51c45164bc5847208dc0ef80c1000e017ca5081ca945b04b40628be902423ed23e7c091063e0cd4161944b196e1f3c3128a2d22211f3ea258091063e0cd41618cb7175e1f3c888869319711f3ea25817101220c7c19a82c30f9e536460280b92bca1ca40a591c50cfa2f1495d92bd1c4a581c29784332402057490494af00ee0dbca114c05a896024418f8335058632dca6c87cf28b651bc096911120ae04845c58693180951be220817109fa0244394814b063e471428986e508664974a76848706ae1162a2dd44b02e2024418f8335058613f40a587290cfa2f14b038cd50a2610cc92e84d5079a3f748fd8e219c420302139c31304e54b565e292bd0a261b9c295864524b9393e39491b11c9d33562b686c2978b19f4361852925a928b65168cd5178928b63498a2c8e0b3f943828ffaa8ab0b0c1304cd7acf2335c2a2537580be4dd2a25c0912ce205d2a23c56903394ffe2348fd4a74b01240ce856908053236062812d28e23efc0908be896372f046008ce504b20ac409347cf8f9e188464692b7085a33e458d85f721fd4e560c99558a5f313e422d52b38cb244123e7c6210f9e10b495b90fea54f04dc81752879d7a050c7a6522f806e4a8a8cfc009000e030270ed1b128b6135267dc4b90a2648bc39e4771862e02f43b84cd79a42007405f4cd18c2a1ab439d40f181e2324e342826099230964093c313024d31ee27b91ea983f13dc22c4bf38aca1b225dbc1212c552e9e0a495d702c92d4e27c80a51c392be604c8af91aed2c7e036920e961702f46dd4a31863252d2516c691176d288e18a850d0242096e12d8168929b087c863426f85e609ba478c0450405215e14f81688f9f5394a988b1e8123558404847bb85f21cda0c2c85703091e9e3c280f9254d1da636e843908fd1ce636e86e328cd1c96af9933e8e47083c15040958b2e4a1a048c091012a05d2354c03b24fd0aae20880e68537554436982738f0e03ee3e28186812b05c404a80df0f9e03ec138c3130636301a07dc09517d232ecaa887870f8a03ec0c3422783aa0bec3ab41f38c224ec204ac0df2c6a0b242e6809509fe39aca52860f053617341fe868c812b0b24b1a95bd01be02545e38d0116fa301c38f82ff017a5a0c9d640958592173404a871c830f09641589556812b061c16485cd2c6a56f40f982270f0a1e1c3c587bd10a61f1443493650129061617f8738812b037cb1a82c90b9a1a2c2f286110a1a0254b2486c909f21a340c283fd02c603e438d86cd0e9209c44908b2f178a2e2c5d39467017a048427386e30b2e166439c812d17760b3c1558497042e0314abd42718d5209cc13882ff2c851aa61678259180a51bc5f1468daac61c6a0f9d5bd03e5061eb1a95bd01be061c5908bc71a022df4603830303aa1c7c14cd3ad04b204220c3c2c92c6a56f42e680df0a1a089c3c58869030e1c5436687490c4e19bc14c9563033a001c01d81b1039d0a6629485691cdd061eb1a82c90b9a56f4113878b10d2143406f80950532061c311853b0a661b2473784f907fa0b466f38162830f173416482d10cea189c0c342d189fa0b242e6963507f60a6e0b1871b1bce558a113d5bd296a089a14cd6352b7a58d416485cd03e719bc313850d28e22aa43c58869030f586c3a440958a5215b4737409183e6307c0b894a50bca39ac34584ff0e4e037c0488d7b0c06061c04a81f58aca052c18e81d9238a5974178868104fa15140b181af07fa475411a85892cd9025606f95bd2ada4be412c9625012a33ec67f8b7d1926092c0908769082e1e243c387670f8a0a9437d8662812b5894ab682592b7a037c04a95992ca202f463194b505a21e143c487bd0ee609bcaf08d7e830f05c404894a50c0635ec73585650d1613fc06f9635059252a490295bd030e07d45e38b7d2b06301a0fad5bd0592037c0fa8921123e2cbc5c58ba70a8a143412580bd2a22105c2de819f233e56aa0fac2c92b7a32442868299049618ac63194b52a2207d416887850f16067c3de88690e920a544a6894b17e6151408085bd274a09ca14cc8ef11e22da463d85450dc647842508b5283eb0b24a95418797823004afd8a2319a2096415881210f0a1e1c2de81010f7a1f141389477054102463468091063a0cd41568cbb01be061c35441a181f209ba0c3cbe904b20c6c09095510f0e1f1415280fb8da6))))) (q (q (q (ReplayFast.packedGroup 6 0x114e1fa833f06fe1a742e3870f0e16162c395872d1d563a242a2838902fa05fca978e791bda383c42782691bba0a4c48143f5867e17341bf85c70b164f8422a93cf107a0fd4171872b05da1cb46ca84530a8a497c752817d02fe0fdc1048ded1c1e08fc74e81f1043e22aa1fac45506fe213c34e83f5027e376a1fac37f08aa0fd422a837f0b1620c241ed3e10d3a0dfc22a884f027e3d7a1fac4770b8e1c2c2c5835f06ba0fd41f492c1225d11de23b943488ab4f841bf869d0b8e1c2c41e8455007a070c43893bb1f4a3e4c7b38f791f423dc4134855903da06243c78647104249fc7af53bb88aa00f41bf869d2ab604fc9dd555ba4fe01ec02f80cd027e3efa9ddd27f20ad11562e3869d06fe3b84023835f06ba113c22a83e9028e34a4693813f09aa3bac28d847b25a2145241ec37f037a3b84023835f06ba113c22a83e9028e34a4693813f09aa3bac23d883ca52b4a541c883a322a54a5679083891e353b860a381451dc120964129153072a44da8ecc39d226d46f609f8eeaa2570e0c1c88f10a13f1e6c12a482586c60e24b1247e99a2643ea34ec82506fe1a7438787e9008e00f48128f070722448c427813520c51fa61bf909f1e0e0e44891884f0fd1427e1bf8d13038606f4891909f21d6432c1c48587224e21c49f0912b1efa062c3c78647215a4ddc7f248258e1e1a744128f071a26448c1dc803d037a432c02e8587237a418c7e587f10f4a01ec02f81a921d608547f251bd8d3a1c3c4128f07007a4eea897d19d06e9209634e870f21d6035c7be93e101ba449a34ec70f0d3a3c1c87580d701a23df47f28081027a46f483147e9827a418a3f2cf070286409234ec70f0d3a43aa3b1c58725291a7638796050e1644bc88e85572ab6171c2c586f5104a44ac0e1909f006a4ba43f087e50fd2191c42087630ba217340de91892196079434e912d25ca4bac8918059109e587a34ec6470bae476452f872f22461a74a008525215a3f92412c70f104a1c2c387955b223a58148c481ed104b070c84f47b987b600bc3dc8824ac0b1c3c88e858b06fe5812b12d13f0706454ab11d11d027e4192b0fd08120c6411401a93d8ac0f0194916555baab644bab02c383073a3c1c9c19122ac0713b422c55fba1a60e0c86755f5899612f422c55e58a1e2f72af0c4ed08b25776261851e987b106420a8c3cabaf13d422c484990920d3aae8d0b722da09a489355cb802657d2ae0d5c1028e0e7488e55c19e223c1c1c1813f1e36213c77555bd85be0cd285dd12b217609a48be52fb89de4bec28f55aba16a0e0c855559b89e6058aaccc4ed23394d5ea69861b0e5a4d5a988c765262205a2ac4d18d262236da954c259255156161279542ab070be412785f128a6550aabdc3210e9d55b62c68374a5570c6c83f51dd8e42075495591dc82ab13a40aa5509858e5422154c05105514c1635b930491c300c4470551b85d600942f282068fd701743f54da78636369a72ac4ff1ca94ee62bd93b8a8af0be4a2b546985f651a2a40c315290134d626e8d34a9f353e4a8d828caabb0534b30419b8abe066aaacc2e309a9555e6668810aa7f0c3c1858309168554c62548495162d54ae1818734914b137426f88a4aa230c040ac550f8eea3852a83c56b06c153ee036859ca393472439f54ed861a36daa73c0bd2a0d3af675a80d1019a035475e54e586460bc2a71d32d050d3abe06e80db1d5d536e00880070159393e7278518a9b30c6c8834ffb88023feaa5ac4cb097a1172573c24315cd52be123824d156d528e16e8288a8ef006400580b0a8e703bc088545f82fa517aa38c4ff0e8151be1879106a8bf0604102545b89ba136450541a385f2068aa25c81f0db151162f28024a84715346d652d58ac20d7a616c6d30dae30b295dc31d23f127e675b8ef901b63c0a249c4db09b226d2245c48b0926126c4fc448b9406122c50b52b789fa100a8c7c17d231d19c62f28670a4bf0d740068544a417093412388aaa4074dcc4b751b9861a0cb28cbc4a9092a129c62e518f82fe071a809c56706b13fee2b3945e95d30f6c5744e4fa41605a267dc30d232d33e68c9953e98ab12a424e84a718a933de26e84db19352d1e1218b46999b464c9334cb582964714a7182f0980305f40c18c00991b0be4ae095489803150c2989588978b361417c91b897831464905816a96f7137426d84d918fd2dde8c794fa96db1254254849d19992c6e77c814320252c4ea6d832e843b0c5c10e4a2d8d46580a3bdd0950ef6550a42bc5410a5e1b1a3e7c4f72c5d1ec62b2861e8e9713dc92f873c843b464c3e087c902ca087415042238c56143412c83150e42091411381d510c61e1411142a388663932111c7b10e92215c11141a18d16068214cc5652946186a0fac259044d02460ba87cf02e20244394831f066a59c415682c3053213fc73594a505461d443a785130bae2c4c128824b0e9607d4580474b96762db451686d516f10a8e0b882991cd652942b284ff0f9e024418f833505860ab4394814b238a1b3433e8cb51c9e0944125874b0a264d9c51682a3047128b65978b3b19222db214cc7cf01220c7c0b88335058659c40a5872905321d443a78513025a30145168b1304a232dc65c908316361a4c8408b7716023efc0ec80d1046a06e47754b778eba08ac9fb4b1b97161b545dd4b1399ee) (ReplayFast.packedGroup 6 0x4d7402e8d808dfb213437e81b5037e38ec00186470076211c9ae8d91052a35e2423cd7101aa37fc1d8927e8dfb0b8c0da81bf000238ec00186470e5a0bb439486fd046a211c6de935d042e1c0c6c64dbd8e5a1ca46b8821b0e063822423c1a7166a35c41d880d51bfd1bf61a082e3036a06fc71d80030fd220a43f186470e5a0bb4395817d0dfa069c42a82370b265004a028545076237dc2b48dff212e3812381c5930c951bf610688548007191c6f88e130af6402c6de870310521f8c4238e31052a4a749848e1b1c2638c437e80031c2e0eb45eb4003800200ec9b6800325d236842208e2d050a4ad2423c6471c261c0c41487e3201636f4941872d09a20bbc26384bf02fa211c70d83410b2e213c04a83d5076215a42b68e171c3e389c1a48e2c908f384c8058dbd0e523f243b1820d08ca4bd47158847249a35d2381c17d0e0538ee0df81b5038605f44138e3b1c4637c470987039d4238c42bd87031c5a1cb49fe87071c2e148497b88231c4e16444388e2b0caa387a750c57b0dfa14842d792f70a9a389c70b83d510e2387c99c8e678caa386c2c98e2a9c7f493411a4e3b838606d40df88270fd23a5271bc5910c950f56396872b02fa0cfc2b785448693154422283d506913556106864a8fd300ec39684d10e560bbc26384bf02fa1fa41a08d550ade02542a285730b2638ec8ed87070a42493c32f8e971a223a026aac72d0e5235546f98e370af64d649b78e410c9a34326aac3410e5a134439582ef098e12fc0be8d55012a15142b985931c7e395c72d86fd249d38fe2a693590b5e1bf47504d558ad215b46aa857b1c0a382c32d93609aab476c3818e988fd31cb43948d551c7e3d84799820d1c8e1fa46fb8e6726de16449c547e99cf23f243d187ef0ec61194730805d0e5215349b787e92352193437a90b11d593cce7b087291e8238dc799936e9ec315e42bd8dfa9e831cb43948f410b22190c326936f1cc13d0675687290dfa1484799c64d018d399e6fd8df71c1a1bf43f44e3f8e5a1cac0be833f0ade15142b985911c7e37cc70691db0dfa381429088710cbe37fa71fce3b23b61c1c290865f1c7e4ce473688711cc938fe8bf88711d0938ee7218aab0df61524290865f1c7535566aa8e391ce21c1c9274d559d4a493c9728d549c7738fc4388e3a9aab1c1c6f94d53a506191c9ae8e09268a37ea689c54d0a9639623cad3e708424fc20bdc587215a192452a4051884a19a40598f9f00a21094059817b1d7d0aa602e879482f710940598667084e19349be82a902f6017c9a48d131aaa3e347b78f850af215346a94d558166344c2a48f931ee215e46a9c5ad104e017c9af800900f5344e02f93491aa505ee154842726fa10940598f790cce05ec6894d53871e0e6c7bf417ba6fa05ea689c4250166109c3268d530a9e399c6898d551e81399e7b78d5583da2baa6a9c425084e19346a98f6f1e823d9468992350a9a3e126a9c64d0a92354c7b58f3b1a2701546894d538a92109c32685791aa63ccc01d85ad104e4a0c93f8fcb1e61354e2a4864d00ae3dc4689c2150f290aa6213937d084a02cc7bc8667036a05ec7b380b315d607b47d0417b871e3e4a028c42501663de468984250cce109c326817b0722354c059805105522bac1218d551ede3da40f692351ec135563ca85491f41354e212866901663e7a0bdc425016619a4213817b1cce164c9bd83750022001c2879255074e35546a9839d1f060d6c1ae92c11d0f15acacc4e67874e3e2a0bdcd13084a02cc3348667084e19340bd4d358ff61e0484a417b81a205ec7c694011e8105ee068817b28023d0a0bdc0d11ed63e2c79d804f0a9205ec3ca4d13884a02cc21392131f2610943338669016619347cf8fa1072615e4028854926d121261629568907b104c2f78d348fd315341c292c684f709eca04479f8af616ba3cac57b0f3d087618682f304b20c9c10e87d28aaf107405e85568e170c0c2f88d348aaf141c26e8bc08a4b13c4406447b856e583a22ac31f0ea10b562ad884883131a741bf818905aa11540de95fb109e04fc825445583120dfc38795c088a744ac8ec8f1a85ab1c3c34e818905aa0dfcae0813f028a41949bc902885ab1c2c34e85cd03120dfc1ce838305aa213c4128f1b22be070c2ab84452b5600d49ec87970fce0d3c1fac3d308550b560c4870f06fe0b541fa81c32b810b5638581890e1e0b541c1839d22be45b4b038f2a87eb1a741c183f5027e41aa1fac6f50d3a062438782d5088a155c1ce83f5006a09a49ec813f0f1e1e54839864710824f3c34f8fbf20ae149485643f586fe162c9c18ef285ab0dfc2078825109e0e54b11418987ea062416a838908a64a540de90d288a7344c1d1923f1ded0b5686b81bd247e4a520c4c3f506fe1a7422a9295007a062409f927f20e506261fa8455252a399c2e3837f007a0d7c27a84410386114c2e6869d0e161bd41c4915f0fd242d4134855903121e3c3ca864710821a7c29293c720d620f423d82d5233920f61c4915f107a0514816483d86fe42d4134855903124a5401e835f088220f20c4c189005a07b47c9932f22b520f63c787950c8e210434f8525278e40f483542d586fe4a5401e835f089e42d441e92c105aa0fc48ad820b0cba07b4581483d9d0e0e2473b44558d3a0fd41bf884f027e41cc1d18d131dd5)) (q (ReplayFast.packedGroup 6 0x354c0278647104e01241c9809501ae298c41b8d5f03560ff474c40958ade1cac39381328093013c32388270f3a1f8c6a9857b167a1cac393804909a615bc04a813385021b2422b81431b6902561ea856f067e1cb426882ef098e12fc0be86a90a9604cc7168e73074a197c04a85210df63a9a024c04909a709fc68984d30dfa00ac1cf84a306991bf63808e5889a70e9c3cf427f8e561c9c140856d0d92110473082418a9a0e7c98d4049881e1cac393804902660a0466a82410dea09fc1d38520809315ec395872700920a0466a82410dea09fc2d540498af6134c02486fd0752386a269cd411a5639cc1bf84d28dfb01241bf83a914c639b2024c56f05da12fc26693e7108a117410380488d531aa41d285ad0cbe399a354c72d09a20bbc26384bf1c3e399474180950b263a1474086f70cae16aa027cd53074e013a13fc64d0e061aa473c41338a92152c74c8e831a8239ca027cd53167a04cc0278e61005609fa027c04f1aa604cc71a92eb26ba34e41068d2d1a9234dc74f8d8f069239cc42a86fd1ba935260278d53026638d406b882725d64d7469c820d1cae35f46a480811a9a4b7c6e2806706924d7c7254d4d9cae1cb43948e371cb534de6a981331c6a34b441487e3261934b6689857b0b5a092c69c427f8a9a1cac39382810ada1b2466a84410dea0d348ef879e826704cc71a42418ade1cac39382810d92115c0a18da08267013c975827f02660374740413384fe354c1ea8b3d0e561c9c2c880d71a9e04cc5318d07035634b41fe8d510482357a696c72b0e4e39f474c82418cbe48c466a41ab8ade1cb4393828103223a646af84010c4504ce6a98b3d0af6013c0d5935d04fe0f542c88d4d1a7208346a792df01ae1ca441392830ec6119436a86d7018e04cc163819105862c9c1208c3482672cf40e08d37026635546964d379a6e35561fe86769a9f03747424d4d87aa164c06e8e6484ff013c9758d5326ba0f5469c820d0af609fc41380d71aaa164c2c88d4f1b0239d46a692df01024f4c6e44d4f87aa354c2bd935d009e4bac13f882701ae35542c892830ec611942bd8fcb02864ca46ec8db11a9e36426aad2830ade36346ae93e5010239c49af8fcb00ce374a13fc04f25d60f542b7833f1aa62cf40e080010e5a134439582ef098e12fc393817d14c609fc2c880951d2e39c41fb8623106e535474f870d19a909fe531804f25d60f546aa859304fd35561ea859d1a823a5a531c65b14c509fe1ea8d39041a1ca42ce80c70c9a199c5318e9c809309fc0244d53967a070474a4d4f80ce49126a3c72b0e521baa69fc75d280d34363688eac96871cb439583412c612cf67238147000234a2423c1471c8d1bf62bd804f1a9e209a354c72d0e523432248c5490c9e16aa001cb3f16721b445a14001836a06fc000837f0dfa000c354941909211fa602a921e89230b8c1bf803b05da1cac2638729099a12043f486f30ade0d742c88237108e0e3c70d8dfb1b9239c41498657042e0e8459e8b391cca10942488b3a908f0e3c71c46a980061bf400081bf036a070c35484c7099a12241bf87e9071e4f9c71c8dfb1b9239d4423829308d604dc5fd8da908ae1c62423c6fb0e0e390a3f4c38f0736392a381c6571d491bf60e18e948d530004032837f27650d2639687290e05000e000837f0d5100060e1800100060d2473440038002070c71d8647037e38f40da8e011c46000c6e692830e5201742c38fc90ec64bac856820d1aa6119497a8e8e869300040e18e3b0c8e06fc71e81b51c02388c0018dcd0e561ca41a48d8700aa42b494e8573108e3a421a4c1c3036a06fc0008e231c76191c71e8e01000621346e640038e5a1ca402c93c705264bac2b981a51aaa3a3a000ce3b0c8e06fc0da872d0e52000c3f488290fc6000437e857b26ba34fc39584c70e5213346e08d6b00be351c6ec83491b92120402e86f325d616446e943498e5a134417784c7097e05f41a08597012a0f542b4856d1b8a373c6ea83491b960ec49694d47898e133436682952672120c0d38dc9042e40ec6e94d3f80b24f1c96f81a925d63904721820d1c6d1bf600081b51b7206fc09f8df2800306d40df8e3b00061fa441487e3000215cc2bd86fd1ec100060da81bf1c76000c323872b0e5200046a3935d035208346a98d3f2506191c97581a9041a4d74268872b098e12fc39484cd1ae21bcc2c88855247535c6232836910aa36026a9c1bf1aa621546bc4d539c76191c94e88551b21351e00081b5037e38ec00192831a8e37ec1b484651aa636f439682ed05c61ca42c88e3f0c95354e6a9924d1ae136f60da8dfb1c764a0c2c18e0c9a8f06d40df8df31c76000c3f488290fc600ec37e8d47028a36726a3c061207a0db403d46fd836a0d0401d872d0e5612fc266817d07aa15146fb856d0332382c73f8d9d01d64262000c72b0e521bf40008d3f8b2e211e23e86f280031bf400081b5037e38ec00187e910521f8c3238d3f00ba211c42a82ed05c608dc2c883d51c9615341a684410fbe4ba46d492271ce534fe0da81bf0dfa000471d80030fd220a43f182ed05c636f411b859107aa37dc6a3859107aa37dc6fd80571ae20184396872b0e5205f492980c10c8234fc00e927d07b615a47024dbd9bf6015c0628d708dfb06d40df8e3b0006191c37e884d108e37ec02b8d70908f) (q (ReplayFast.packedGroup 6 0xd147548eab09a92d5627e80ab081525d620a8518849337c46aa82488a070d0c19f9498849309245aa8df10776140c1248df10842005c4ba8daf0e4e35f24bac727001e4a846be424988a60d0419f8249077e2632412c2f529e5092619f850309e20d0c1248405003a003c4128619015a05b45aa81bd1a9e14dc00b853d0c82030411c808f0bca25ac45e88e9049a54fca4d424988a6263428184f10a3e3524287853d0a6e353c3208b5506820cfc1df8dcd02da17440de823912ea27dc4b589eb13b223a41248e0692eb28fc50a897511ea28dc1238e0698c7278c4fb8c6311d13736007801d015e0d0419f83bf16aa14f42978dcd0c3e05bc6eac1c5038656f41014dcda3da140a6a7c4f11133144428f45039b9a353c22985031132144428f84ef0a7a14bc30d89f1001e0074057888b135e17bc04c84171f2d2266394853d0a5e35f44c689f10842186c4d785ef1d35140e6e68d4f08a628ec28188989a9f052c2798d4e939b273439f88d29b9b114c4c689e308a62d546e68341067e0efc29e85370c8206f400b801d018208e44fb87b511d1373629e852f1b9a37cc30d4dcd9baa35f474d8df31b9937566ea8df3884226326eac9af13c627c42f78e9c96ab2d5419f83411be20ef428e8dd50842114c29e85370a5e003c00e8df31afa353c39382ed0002190430d8205016237dc6e5cdcf1b9537de0008de91d1a3a5c6ac93e91c4d37ce0a5888a96ab0cfc1a08df1077a0f0c2108017003a05445aa8df30e4e03246be4df3867e0d046f883bd08420f0c00e815116aa024c4e380991ac635946be4df188a626326ecc50f08fd37561a0833f084e0ef26e9c0bd11e9240605e89009b9728ec6e589c69b9f373c4dd85f7118d373e2f785f1116d37364f189af1b9717bc4f84dc98a1e12026e2d0f7212607c47ba4dc1863a4a226dec4f11b73143c28f4db183da29526d4c1ed02f5352600b801d0181114e6a484529b4307b432988c69b0f0084007833f068a361c08a4d9187220e9c1ce91329b1f144c26a4d8d87060e3c7864c1f8d5e307a6c3c45909f2043a16ac03505a924be5058697125d307e19f8345183d114e19f834108a535f61a183451af9360628383131c9d34de2e6866e904b13bca6340938126481c69b83411b0220941c18e769b0334dc1a083831cf120961a08343067e0d144128d7d8a3a35e628d84d49a6f0d0419f8d37081e20926b8c3871e4135ae1cf95969abb0e541c18f129a930dfc4904d39a3924252696c253065d26d66a9959e9243005c007807a8aaf0c5c2ab491189d61f4445c40938126140c6a489fd2c962482281c5031a72003c0a8801d131a34b40578d49122226d46ae8099084e3e726aed60b140135561a0833f084e173c1de4d51821e117a6a4c0931aa22772049c91109d6024c6a489af0a060cfc409877510a635543b28d83103622e407c808f0d161794aa989d29a93140c6a488130eea214c6c183db1171352648884eb012714646b08501012528a625985188a0728a44888d3709d60cfc2818d491aba204c6b589dc9aa70264a0d4d499aa635242818a29122234dc18284eb13fa26d40498d4d0a31354e6a485031452244469b898d09d60d146a9881b10b6462c3fc876501f2574c4fe8d6b812614626a9cd490d16274c27a95fe9a93140c51489111a6e13acb25892101261464a8788128a07244427584b90a02140c28c88130eea38541a1833f0a02244427584b90a0614644098853117217943ba8d83011e102c6ae80991369140e4888d37067e0d14490964b13fa354caff409386820d14281850513b2024c4fb4a2993d6244469b84a9145134de6a4851d1a6d352619f913e945328a4275872f0a5e150419f892101be592c40786c313fa216c22f918b01f21d92696c4211a9124464c6840f067e0d041de85cf1a5a103c19f8341077a0efc0a8872f0a5e008400785411ae207140e1891101be2484361810f2c96117c4fe4911881e0544397852f0042003c2a08d5102221b041478d491ad626d4b2589109ae3103c19f83410ba20ef26a4c4ef1a9135aeb0589e29243037c4904a1b8952125450d4d2d881e0cfc1a083bd093a274c6968d5f0b96358625489ea9abf26bc20989e29abb1dd442993db0ec935563ba88530eca112c40d4d51867e0d142768d511aa7116c34580f929fd354619f83452c05353e3948511236135369de88129a930d0c19f94c7080a17946a0c08f2a3134e6222844729fd34de19f8e5d1cc2146c8d84d2d86860cfc1a284f508b24b24202868b0bca023cac54d13884652e2683c7110d85335629485330c3d325614a8217034d2cf622d944108b9298e288842e908f00d41a647038b2e208a37ec3ad27411aa670d84671c6117e620a8c94869308341a4404fa5d2477c02744d380ae4e421eac5cb29710bbe205842c84ff1cac394926c835731343158c468093175432785f88003000469480490366211a099c72b0e52166437940498092383a04ac72b0e5256fa024c001009234a2027c70124e101266a98b3d009e1e743f1809504fe354c0278647104e01241c980951c6a298c06b857b0e5a1c9c68985ad0c9a06ac6838d5f02663a620d5cd53009e191c4138049072615ec2d6864d258e1bd471a8a630f46035c3f7876308ca1ca4376872d0e4e45fc6b08133840255f204ace35167a) (ReplayFast.packedGroup 6 0x215a281c4530e4e1ca412489dd081e21f44ae842d06860cfc393853d0a5e21f430e84bf0816023c1e987290492140c20789dd068a34f471d807312ca0574283845b11da136428c8811102a217c3b980e701c2374c48088bd0ca652224b2cd4905da0b8c154823a92bb22cc4d2895d135521f6229898d0a061c9c29e852f1a26188c43e8e9c8a071c9c26382e3097e14bc2a08503066a0b0c683495d8a0a1c2c4cc48bd80020aa41a0833f1c4e39b474b8de91ca63a3432b857f006a156c1c293c8913f07c445b487d93e226bc2fb88bc90af14f4393852f0c4612fc4b58dcb1cf9140e4c88d5485530aa4166c24913b90aa631382a912f635c444f885728de189c154897b1ae2140c44f885712ca21f428291070a320b346a6489f8a060aa44ae84db138e227c4b2495d8c4e25ec6b894d88a07140c505831d12ba35c474485171ca225ec28282a912aa189c70d899f138e55a428c8e39234e273244fc5171416267c6b8897b05522554313889f092651ba44fc4a9183e227a1eac3d51ac135c6154888498c7105420c8986943704540b14a11a27e35c48a9439392420e4a4bdca0b12aa27da4aec2a91416199c4bd840f12aa189ca6c850712ba555c28c497b938e529442b489f938225ec44f8a4a926b294449a8fa71421227e26d946e8a07282c4aa853d0a6e192a154c50307a6282c4aa864d0a7a14dc1a0833f113e318c721913f22a6459450d85790a9a38fc85b93c900563c840da864b21ae08341544e43913e282c63185030846282c33394a512aa189c28389211c96137472189a49c971464408885f1c8652244d54e4386820cfc71e489f9416227c4454e3d80ea3c4471e8f1a9c7f153401a93c88a07282c1a1833f081e140c71f92b71115024e24d83d50125390605e82431f6938fe50586110bca103c281895513ee27c4ace886310a6137439b8303117924be18695849237246c4974e3d870a3c9270fc53d0a5e387c30f4e3b801e0d0c19f801d015a102a6e7c53d0a5e187c4f88dcf22d138e6010854128a9297e52f878f1b6138de30d92809c630c2c1964e2d84ea0cd2715c2510cc1286e1a0833f227e454c1c2916493d7126c4f54a0b8a7a14dc50d8640939b2044409885f10a652244e68a5094030004176820491db280447685571415388e12484a913b9387e27d861c9c37215ca6c4e0d8492277422989ab1332261c18d8413220d286e12489dd11a6286c289824913ba234c1a08021002e0d1450d81290901361e18682f7235d35ae12980e4942b53b48ca8e8a92d70d0c19f840f0806357a469ca1512d60c7ca4e88d293c710744f14c3d883a30f21c9c341067e35aca56838507263c2a6b5c341067e44c46b5914a98c70d0c19f86690cca4ada51fc7f7102928561929084913f35ec8e04093913e024c522488b9116024c4f8495592aa42124ecc5cf00f52556b38957f058614bc2a0851712a21b0c010801702e204a44aa8d871bf5271e26e84db138d25561a0834516da144c2404951933e05c2493c14b09fa46c247ac5cf1a25234e24a89d891970b1419a4885882a26ba42bc4df09b62212168c31d066a0b0c1688951146e249c18982b3053628542898a3e85a3005c01081290952232c4aa812104a2415a122c9dd10ae09147118d7b0a5e003c168424590ae35ec297800f048a0b46aa3819d0592386a122c99f10ae35ec4ee88f51b9a09143da88d30a26286a122c99f10ae35ec4ee88f5048a075400b853724220074a52853d03c617946e6814b0e4e00842a08e1f05a20984178831f18c50b467358dcd0a0213fc7068317017a0b44a07816a85a30c5c20e80bd1b76038c039808f05a2073247ac017003a02fc29e81e31b9a14040a587270042254447a88c7062602f40b587851c56551c70681291e6a28da715c95100421504130892705e2096418f82270e4228fa585c3171615388e25488f89c3f167c2808317083a02f4a43816a9c1b39ac0a5872704f2375619982f090af267ca528e6b09fe052c393853d0a5e00842a0861f1baa058c2ed82011c1a215c13082f10666386e00b85372422003caa08e6e90af0cfc1a2845b10ad3836a5284ff02c608040a58dff06664d526ffd515066937564cf94a50a7a14bc30f8341067e05746ff8e0d085a37541de4e0d86820cfc21683be9bff267c00b801d017e003c218807b08a623744cc824b1d69267e73594a50c1e13fc6ff81631bce548c4ee8537133e55a470685cf1cdd385e0b58e13817a23a2706cdcd0a02277422988b3130e498446e499f9cd6529430784ff1bfe058ca91814b0e4e0084007833305060454a54852f08a614f41a0833f003a09f417881e3133e173c1de83c3263e35240dc8238933f12a44cf4e0b8c1a5292704c10f08c1381e307873a8a0713ec2814e0585760caa5aac343067e18445aa4e01a3423a2a6f8c30f1be137fe007801d2a4656bc0584dfb867e0d1497c4df785f253ca6f9c4fb101937c6179963f2c810ace12c82b30daa049a6e6c727029613fc8d8491b8d221a4c48d4dafa27e0f6c7ce4d7d85f255324fec5cb0ced22064408987013a22ca4c8c99123621cf419f8e5d02960d1422c84451123282c049889093230cfc73080011bda00d41a08e79068a114c124845925d211143f0899113fa4a0c2548495140e1d8c707951d0ba206e41e14d558686)))) (q (q (ReplayFast.packedGroup 6 0xf54756848908da2ce204ac0951c1e484c007817f000237b47238e3505c60cd439682ed0e56131c39484cd1cf20624099847f0b3249b42a281bd0dea1c742b2856b1d2a3a741028e6103da47f456482af15ad04ce73c81891c8e04cc75686ff08ce084c62e4189801e05fc396872b071e0e0c74a8e610b1e15842a240959c8e069c6ee80951cf2208497e879d0f2211ea04ac00f1bba391c149872d0e560d1404a8597069206242e389390a890d260cf800103910d160cf8001098e133424192cb0391069e0cf80011c8e38d41718335034e1e8440f8345109e3ab437f8585052a0724007872d0e564b2c2c684650db219ec755855f0a8a254c49b85cd04a6253a1a2ce471c6a069c3d187ef0f3a1e440cf82e305da39e41a483451d4a08dc23d9345018a365223dc0011bda0e241c783831d123a5473093e110e235940c58e9c87ab00043958729166a558c0c495768693391c26384cd08fe40f40a28db4868b01742c383438b221cac394883b0de611941b4838f03123a520d3c1a71cf2161c7e490ad041a21546ca41a7909e3ab42c28295192a069c1a48ea48683398474e80011bda0bb426884bf1aca082420581f115d10cfe15d8a1485df10cc22c42cd82c6116c22e80430ad60fc41ae42a995164654518400b80164b62124c49d162109160bc855b006a1d7a061c24d2a85024e17b847a801f003c166402184a6198a007c517001e05d200ec2f31c09005e288874c801f09244ee8e23001e030c00b88d31af6291426e82ee802f003c1548017003a024c124817104922774010824505de137419f40c38492277471180211abe0d041a19635085a030a1a1c021001e09244ee8a371496270418d955f09b6369c47c43418492277471188d31382136c177433f94a228ec3da88fc848b092412242ef8042003c12489dd0552005c00e89e30182141c95785191022464c70b831706262362168cfdd129a443a0afc31d23a9024e06092ae804300844458021012609244ee8955001e2d54283815f1022464c00782a9002e007406092af13ee28c4474415f910a1462049c00f049227744e38b55114900b62828974804309244a8400f849205c40498249133e154c04984ff23d600b41fd8093001e0d1401084ff02c60454aa38249133e0b42049c2ef0126057c1a2802d0a6e008400b800f09fa108c03d833f07f619ac0b1811510920b1490881ce867f024c154866f012617340af42ef8a7a14bc311809302be092401682a910ae10a20afc24913ba0d144f589d2812709241a0853d0a5e18741a2802d0686150419f809305860cd416e8b7702ba057c17740938a5e1504360853d0c3a0aa4007819d0126460488890bf1b4245f21a0c24913ba14f4297861d068a516c016840f07aa0aa41a08343067e234c33684fd124e102c280842f10fa0c740ae8d490a322044409885f10a635a411c82e5059217441e18493036a1b341438e19126921f6124834513ba1274476466d8492154e216802c868b154c33684f9001e0074058940b049200b4216853d0a5e188c1548541067e0d1421484590d86215e2e5866e8e9f0c6c6db466d8aa600b4124899f0859154e33694a90aa60b42336c55309f214f42978343067e1874205815d1bf5154e0168017001e108c03d8249133e13e42978541067e0d1422c845b1bce154c08686c28aa70b24a35450389ba54aa249c3410042005c09484850a290b461688dcc88a7172c38d43db863247721c9c31f0e9d024e48d8a4512561a6c503402d872600b412489dd06860cfc229840524d20f6c27e84fb01262242229c39310fa00b4007801d015a0d0c19f92b70a7a14bc30e8453068600b419f92b70a7a14bc30e83d5124e0b4612489dd05a20912229c2492c6a09121edc343067e101470f84068727263412489dd083224841a0833f142100b612489dd07b6318c19f839308a644ec1a0914d0a060f6c01681bd092500b61c98453067e44ec2a990b70ab60aa48b38341229a435402e866d21fe085c975879d0f2200b47cb92dd047223a2336c33f0726114c89d8341229a0f6c24945538726114c1a0914d067e44ec28183db0386124e78f83870925114e1ed82490a7a14bc311861f133e114c007801d016a22047ce45038a7a14bc2a985030c3d154e1c983db06820cfc8a6913b22c60e14249c9871166003c00e80b125710e4e1ed82a90bca124c33683930aa5124e2f282a90ce60f6c12489dd0a6e14bc6e585d32952234cb1a84931c1a114c0d588dc8aa722cc4c385f313310f6e29e852f0682003c19f801d06fe215c43e861f117a0f0444f90b7036a02c445b83db118e44e47ca855321f90f6e1548f99220207bc1ed48c78a92003c00e80b10682193c4dd88c701363e247bb8dad1ed922de1548341067e45348b3913b22c64354a1190fe913f14f4297887d0c3e215c44f88f487b70aa419f913d001e007445b83db01623e6247ac87d10ae373a45ec87d10ae373c42b887d067e0d041df81c3216e14f4297861f113f003c19f801d294a45a405a8daf113e3e72061c01d002e030c7098ff48f7307ac8c445538aa61ee243ec5cf0a05215e124888513b9140e154867487ab09244ee84530a06215c43e83d50a7a1c9c297862318c622cc4d289870bee39f243ec24913ba140c42b845311ea263242bc4bf0e4e14f4297861d298e) (ReplayFast.packedGroup 6 0x266e4cd89ec938f0aec17995eb12ad266e186899b1f4d270609090049377040448a488789da147a14ac0ff020221d2137c295130e52ac735891509e2003400f811502da058c44389cf12ce1a2c1374989867e2752137c2bb02020bcc18389bb131209ba4ddc7bd0faa0c9c12989de931309644a04887801a006ca21952301610a5648a800d003e043ca548887131203f439381810306269c4dd8d2f02de0bc41998295128926ee04b8099117e35ec4d84989934e13c4250848f23da2754287851f131214fc298818102fa108421382030c3d26be210851e9357109c28f49a7801a006c0568d7b2c0126962e696489343410c820499fa40624da14ac295003e00540949572933721744ccc76b003926462899654852b007c00a81290529263615882b512090a5600f800d131a043c4c8817f0302060c0a2899905e20c1c15882b5120a0c7418f88d51262048428695511ffa1e2c14a88691ffe085c3a449999b3a0a4c6cc4991801a005400f814b131a043c0948991024236fc0a28d969323007c00a8129001a052c4c6810f10ee240c07e8da3027e365a4c6c00d003e060c0be8289050e1adc088498782961c9c8e249099336242434989a092f71f4c257939292d72324456869311992596283850d1975257667d832e92ab24b415d897c92a3226c04b88c8929b0964b3b45e3855e324225ec5fb097a1d4c25c91ea897b0b7c8f584bd0bc524e637388bc926b16349ad492b9d6a3af47578ecf01ae3cf2493c09b01322972490c23b0b0608d248dcd911aba363478449018022001c05748b5916a05a247ec619276123e67ff8469202921ae18682f710c621a443587750f161dac0ac8aa9019a0cb247ad4690f0923b6442875091d31b9c372846c91bb141ca7348d985f2514c196468185e21a0439e44558a221152469c45d1b121162463ca3f07b922f6289874c8f6313fca528e6b11161ec245bc77510a61d948d68734916714442788751110a1d4a452d5ad2b5107f60fe82f0852f0a5c14990c4913f415414a904691230e2c20f928b2721222e9028cd123d6180c23648858b2247ac2eb8118910301ac1bb487d8bae164c23648578b961c4a41bc5cd0ce9208617c942b234235f23f8c50f27191fae0218ffb06c215ac3a0479f8bb202141e8400f801e497a3b1c00f29f11d7e0078cb48e97003c3a54739801e28b237fc00f0e7116ce00785b28dd3003c9fd46d9801e585a336c00f270d17f600794ea8b5f003c6e8458f801e35b22c1c00f1a89154e00794668a8b003c72a4541801e49f229ec00f25e114de00794d08a5f003ca6244c7801e17f225fc00f298512c60079208890f003c2434493801e4a7a248c00f252111ee00784b08233003c08c446d801e1512011c00f0045110e910853307a10f5628986e10e990d960329384869300fc95f4345807a0d6a1a1c0eb26c50d0639687270aba186a13fc2b52bd506a600081a91bc2350c0f88e26842701ec01c8162835709ac69941a9800206ac0d48de8835707b40f58d58835307bc69d413399662d743158cac825f06ac5a74095835204bc74a81331cf202541c881c51a5106a60978e95012a084c0078095026639e40978e9503520d14396872b0e5209fc75285891c6a0d042a28343134d0d1638784671d590d0e232872b0e521ba4686899a868316240008ded0e5a15842ae85c31cc2297c74e427f826639e49728e34835304bc74a81331cf202540d48ea504fe1fc43d281bb1c1e01749758e3484ff1d8c109c1bb1c1d06a60978e95026639e404a85890e5a1ca40dd81c51c1e34a471a858700ba1d8c3f887a50352083406e86430cd23a22097c1331cf200046f6854f071e04bc75684670df60d92097c2131d4a04cc73c8095025e09fc70781331cf2084c752838f000237b42a78dad1c6904be1c78579000237b42a786f50e1a16bc7558829104e1e4494188e11f964d146da8ddd1b2a03ac03387eb025e383c23281b91ab634a2109c1331cf20e3c2bc80950e561ca41098e0f0b2a0d0493681b90e1a1bcc6948eab08ca356c97688368683003c395872d026639e41098e0f252216540bf838f0b3e025415684c70e4e1334756847f08ce1bec62f8c5d0e261ad43458a2d0ad62e6c6278e610886111ca24825917b1084e1c780011bda153c02e82131d5a2aac9768582842701740008ded071e15e42a785911a8e1bd43cf882725060d0a0c4c065267d04ce0c48ead098e13340998e6104263774241846b1cc6383c14f8bd907360e7474a939f1a51084e09981891d5a084c9ee8e94842700046f68e610ab600d404a872b0e4e15dc37d839b009e4db49388eab1b6a20a414180eb0fc6346c423803f08822fcc1a041a7807a49fa099c189034e166c2c683451d5a3a5437d8e0f098e13346ee848308d60a7c5fd813902661c4a0d3c1891d5a00046f684c7099a069c74a854f04262aac4138647068a377424192df1cc6383a1a2c06f068a34a40a1920d1b690d1603793488427062475681a71d2a1bec2bb8095074e0e846948e8900ca4dec43892d31d4a3a746ca84910372209c7078647043e01540d441a78e5a1cac2b08d21244106262cb8189270634a20c4c84f027a3772099c7dd1b6902567238095028e34a204ace4705da131c17184cd1c6a025402f806300ca01846ca82351c1e39e46ee82150526)) (q (ReplayFast.packedGroup 6 0x14e4375800d002a007c35e8129022205b403d85cf07660244242848a817f003c0c1817d05860a2414380bf01f61af44a284a312a503ee07c868b0a62150c4ab86c1021a266a05fc1a9001e060c0be88af05860a2418e88d7063e256c29f85390a6202fc3588643129e277430e910a817f0b244d2400f801e06a418f831d119e256c00a801f0252048447f8015003602d605f8e40801f003c0d4831d01f6245400f81a9002a04a418e801b017e0c7c18385390a861bac05a88af12a6240c12180bd057e0ccc7e840b582fe02f40ad8243016a22b20adcfcd1fb60a7c7da40fb91560c7446b88d50e42005400f8129024203ec3c295ee81f70c7446b82b104b20bec18387bd0eae4854199904c816b0a6c464400f83520c7418f8307016a003c4668a4d125a255c11188fa801f03ec0d4831d063e0c1c38f8507001e24c4467895b11fe0bfc0ea82590eae1e14933400f83520c74007811791aa0c7446b8015003e04a409082b10666418a007c0fb0a0e003c37a81a9060e05dc00a801f022e1d14a44867b0afa189c316815b0d3204a40f3886d10161254a2541e782fe079c863829f20ad079e0bf82170242412a0d5c62705a2086c10b8fce82b706a418e817f002a006c45680bf04860b4208bc8690f1628c207dc00f019606a418e831f060e230c517894b11de088c48f40b58d16003c735800d003606a439e84fb016a135c00f94a9022e0c7418f8307035603ec498895b11fe27244538a0d05f609640ea815b013a040c3bc8d310f9103ee00f800d022e079c481890d10ea027407d951083cf0bec39081e7111a23ac4a289b103aa18220f3c2fb0e4205f40f388d7127621dc0ea815b013a040c3bc82651e8d079e17d872102fa0964111887311be1394081809d0ef23d1c0f38f48835706a418f88cf115a22bc45f886f09ca03eeac78778801f1a2c0d4831f060e003ca2681ab119e22b446488af11861b4ca0e80fb10c906ae00781a9063e0c7418381ab1252291c4a988f704471c8412c82270f0a28c20d5c68b289a0c7418f81ab0e7a13dc111850507b6126c48c43db85f61a5c47585551289088e4988697141906ae517894b11de228448f400f83520c7418f896b13aa003c2f2831f060627c40d5869312621434a0f886310a61cdc45c84dd10ea05b44dd41ab92aa24a2007c543063e14e4375831d001e248c0d5830313e217c48bf89d91252291c47b82590a1a0f6a0d5ca4d125a255c11188fa801f0c7c18e8403060e06ac484800f13aa27b44f589ba93e3254c349890293db14fc29c84250c9619ca4f5c955094a24a2007c4030356273c345853f0a7214c42a1800f05de27b42a185390dd626f42fb917f13b2291c4a986d7142d100e4e784f509da13e44dd8403149a2904496895711f6141417d85548807150c29c86eb137a17dc39f917f10b627648c59095113506ae4e7868b13d6108c1a881ab080e132c230815d080527ae2a185390dd6275438f8303137a139c2fb917f13b224a44a988f704b207544f549d98d2624c43698902937b26f448649d5949a2904496895711f6228617d850d0aab0754a4041ab884650a20d4c9d9035606a4b1995950e4e15544dd88a112ab1a4c4f348a1895224a22aad5950a62150c4ec87272c661b0c75541ab93b21c9c4f641a993e256544ec9633001a006c4aa816d015a06a42f288a10a62150c39386c30356155443a41ab82fa275404b958b035634ea4eac72713aa3aaa450c727125a228404b80fd1a6527c6aca85310a86276439396330d8625ac75549eb8f924eda4f1c6d312ad277e1619648937b1a4c4de49dd92ae17c44a749d98302060c06482f0939f273c520892d0d2e2822201c00d003e13d41a88403099638224e7c9cf12321a4449449d591421a4c44d49d3872e4f224e7c6930d36280a4e6c9d92c91032600680150036052c05680c8938306040c1945f288a0bc2491c92314661a4c51c49bb944e247c3498a2a8c331864a2f4027801a06040be801b004e517a151c7d30a1e0a8a4cfc0fd1119263630d945e918b093412988c4931313b4219919d0e1a120a4b7c2af065d2556006801f02da043a4a6c0bd11e5032e06589158592178e0bf800d002a05f4aa0964884df109ca644127a002050c77240cb84de2454093850f0bc6246448284ed0195178e4b382bb05e6049c287891504de14c400a801f0a8648942f186c90a3e253450686e102521c4c9168484929b57ac4a245e3824e143c912826f12ce032e0b7894d0a3e10cc0a5850f0a7e14e4298817f030200540be801b0bc6255422d815d0182488421083b10c360f4410484d50e520b8cb2f823f2416345c6a180cb1ae9255629c8015084e48824a6c50f002a007c48ec12917b9178e29c8015246d0cfeae9815d24d1083e179833e824f09bc2f18127120a2474a7691930fa624146be8902824f25544b78123024e260418d95ef0f0e1f1449b812b8dae2532093c95512de048c13785e305fe1c7c00f80150256144449b899f131a096418987850f0e049c3ab87c50d9a0a843a883212cf2236c05e820f1f69255613785e305fe26222f1c92d12aa25f450e82f3061a53b48c987d3064e091c12988fb1472255c2f186cd0dae35bc526499ba9fe21da48ac9bb001a007c22081150a62150c13786c9122a266c4be869b002a007c09489c1126d) (q (ReplayFast.packedGroup 6 0x22b245fc4ed13551c2e20e870a915f09643ab48ad830205f410448ab832a4a021d5c6750bae19da074c1cf00760722029c3ab0fb90016074805300090a0614083fc8f33115c3cc41318b1204c2453c4c5098649a4a9d95d2914b171cb084085810a0fb492a48a188424b222a4c30d2b0a25ecac141fd800207f20c4c3b1031101262a480488f3f13b46dc42ef89da0bba1a1c03f0685134e1c584d28bfb0b7c2fe43f387e61e7a44fc60527ad226e1d8937c85230c4414848958e4e54922d7d2970b5d22360a594a690ef0b3c6b348758642571214dc313053521ce15c9420833715740cd41878626061a2fec2ed0bf921be28988e90ea121b6289831f10cb23b492e4847861a030a407c31f2939178e21b845a861707640f940c9816a032418580ad0bc51a660d58ff9042a43722f1d45f030205f41018699015621942f28025101e05fc00a801f02da04a4b3c884710da256c49d894b0632178a436c31110da05fc52689c31456178e26d85e290db1794090831110e6137428381690f0a214c436886f121921ce0bf8a2f017a1b2c10b8fb290df0bfc39b484791f6237c46b884711de139c436c4151b012196a2f818102fa080c34c80ab0bca0094407886d10ca06040be8203015605fc00d932d2cf2167c199800f1c1e08546ca486d830605f400d82c529c5219646b88ff05ce23da407c18103061ca418f82f08d331a6447d8027049628e234cc18102fa080c047945f0bca5464439802704962252185c0b528be032405a896706160c1c34c817d0bca05fc00680150c1e184412388fb11be0be4273873710ba1dac19582ad139a071a185c30b0d33091c43688f28c871c9c178430b8bca183c308830b048e237a185c0250302060c1788729012a0c2c12388fb05f2139c2e787372c92217415693e28bc710540d5910687b7023c055951910f5032605a817f030200540be80c91b82494c10140c992ce02d406480ad10860ab416082bb0bc6060c0be89291802043414340c98a7e14c4056884328be06040be82030156186c06485e502fe0f6c17c82f3149a255c49682e72a122902316c32105e10f6e0bf8e8b07b61f544e48a4d10a6139c3dd43db87b63a2a30ccaa90436522210fc2c70195003e4e0800e819305fc0c080c8822f02f447240ad8e4e21944e080ad10ca14fc29c817f002a007c0be801b0d320ccc18e95a50c5a1864b3c8643265a167c09481170356087c83e81372069045e18e8116815b02b434c831f101d21b6129824b11b521960078698901f261c0b8475f8a0e4982358c2fd1aed1a660ba80ad8d62510c34c80ac8d631ac44c386990ebe0c844f9894105ce279a3afc01f002a04a4b3c875f17d604844a68fbe8ebf1d7c29f853904a6191400f8015025259e40bf9057101e211a10fc17f219644b47f29063043e211e09088d69043091c4ae480f848e0b423edc28305951d7e358816d12cd1c2617389368d8313c428f46b1934e18b4421896686170c3c18588fe8d53199c11c46998a4a032a316c18102fa080c007460991ba02f48db40c9864203222cfc18302fa0a1a05fc68b017d1556a45851e8937293470c89e31481122e2888e0288071444a4b43db8fa6464c42f8176852f0be415e8e01101d0a5682b829f222509de283926684cb0bdc45241779552577ca4440c98c7608da05fc0f92b3102d605f800f015a0b1c0658174815b02fc156800f02ee02d4056828304ca05bc08680c9115e22fc4108e6b11990326007816f021a0ab413280c9030209344a083092c521f4c8c982950e5209dc19084a3275a23aa14ac5390a861bac8d284a314190a2604b815284cb03e4464895305ea0934b1483090fa61f543eb91930eea1ddc132815d12a6005400f812902423d4caf8816484cb25440a9889a8353109433b40ad82ee003c0d480ad02e9088e1df81c50779079e29c853102fe003400a817d03cd02b600780ad2b3605ba0f3c07b0ba6072a056c00f0a7e14e4298817f001a00542a1818302fa006c05680b1051a0304360898724b2548c1fd8d4f0646190411c41a9801e05d427680b5017e0ab429c853102fe003400a817d03ce01ec0e585d30352143c219845b1c060d720d4c0c90a7200542a186ef03520dec12682230d5247141838dfd2b921f6a111ca170956264a0f3c17709da003c006801b0446130c0f389af0161088e0bb800f001a006cae980b103cf502c0b741a99192126446040b582ee003c49b88b112ee00340c08015003e006c0b7812902420b9c4c087290ebe0c8405a88da82ef02fc00782ca82b70a544cf8918817f003c4b385e3017e0b044f340bf8bc6056c8c79649001e05fc006801502fa01ec0d485cf07720ecc1dd8a33017e05da0d4d18f2c92003c0bf800d002a05f403d85cf07720ecc05f90df21c2423c860855b0b0e017425184992746211a0bbd0df21c2423c860924921c5056e8c7800d002a4d2a07dc4ff02c502fe462897304a222c2007c915017e003c0d4831d063e14e400a801f0a861bac07d88cf11fe090c094817f0586056a07dc00f058603ea0adc15b02ee227c8264177853e0a5c860415ba1d20a5c82a40fb82fa06a40078183050e03e4144868b017e0c1c298854313be167c07d86c1021a14340ad8a4129fe226a0adc6d30e121d1207dd18f001e277c0be81a903060a1c1448543063e) (ReplayFast.packedGroup 6 0x210c20b830d041e0cdc19c8525295639ac35094a51bea15942f291370a7e138400b83d52869138619b833b1266283c27083dd13321fea46dc20f13151f4619b833b0fa121b619b833b10d9235610788c3931612844e848c18a4a24ca3e8c2f909ce17bc3e893069127143c279851e8e130d44384868b29c257d42f28d4124d10f963fb83e485471a2c39b85e529c1083e10788930546009c4b44893841e0a8c6a78427112602f447388b1864214ba449c30d13c2094c4628942910b0cdc19d951f09d2354a151c2a313e921e60a8816e85470a8c43c8421135921e643c820f09e2147c287848f13ad21e610784f10a3e131426182a3135a27446bd88192ba6486c93442a3841e13c415184270a3e143c4eb850d06361c8409188b309d2138444489d12956200624c89e885470f4c44289e10a1a1c8410782a312d247b42f283070daf05b44444307867a0cec274809927bd0a8e18d826584a653d4444826509c22744a5589e90932370c15189d684cb143418d8721116604844a1420f841e10844d6820f084e103c4f783370676139c4f089430bde0f743fd876b0f02567c444816d1afa25a2107c265041e27bc18384ed0a3e14444fa43078dae275c38f833d0676142c091848f111e13ac40288b30ef20c4c18346d78e3e13cc0b6851f0a0214445078a211306138c091830d1165083e132820f0246275a107c50d063627bc38f88b309d6222428695ef0f0e200413289ef0e3e0c6c45984eb09ce135c28f84c3098a21e444986d70f1621a483f816d067e083c4b1489391260cfc4db46d7867a0ce436b846e841f083c4df88b1121d21e64f7871f0a1a0c6c45984e313a10996287851f09e6135c3cf826513a2128c4f4426593de1c7c19e833b04ca21ec40284b70ef21e34933830790f238544a34265901e52741838969111227444a182b504c922ce19e833b096e1e340b448b1a60a24f2456c2f91d1522561608bc48b67094c2d9488b89de26ba442c9ad082e278243ec4e70bde515a43dc50d13e921be27584e7110521b62f7891090cb1a2cab34823817a2d823d8c15d11e204523b1c68b2a551d2e0c89562805b139c016473986760cf43e5470989ea53fc40d80f910b655ac85147038c02007a37fc5cb08460f1a088c2b1056a2e4a01fc03f2cb20442352c5bd032208140cd8d8b03ba1a9400f46f989b600b227dc31f09f60032374c46b08ce416a36cc1451db116ce2f788d48b5f416c23390608b5716ac07e8101150516ae53680ff1731069610a80550349163e135858e8b3f19ec37c93368b1f4a4c0c645538aca176400f45458a9e16aa006c00d10c9150e006886c8a830034437453f801a21f229ec00d11d114e600688848a6f00344454531801a1ec2297c00d1165131e0068702897f00345a144b1801a1d8a24dc00d1c39121e006874a88f7003439c446d801a1bfa230c00d0b650f6e00686e8851b003436c421f801a22520f3c00d0b5d068e006858e832f00342a94183801a15120c0c00d0a8105fe006853c82fb003429b415b801a14ba08cc00d098d045e00684be8197003425840c9801a48ca05ac00d090d02b60068822804f003423d4023801a046200fc00d08d9006e0068022802b0164985400d801a05c40be8181016a080c0ae800d0192005400f81751c6a407c09488c120ae0ccc09b90ea801b02b4006400f8a1e47fa006c0b5001e00340b68026801b14c42a1800d01961b0c064801b12ee25f4482887b057e0b2c873401b801a032c00780b5108622b4a2f85e51162045c00d8a4c822f032408b91a10345045e3dd928509ce26f200dc9c71259003600780c9016a05fc0c0818302fa542410285e50c22045c156815b051a1a2c006801b065e1f4c3ea885f10a64a1424d401b858625dc3848980801b02d4007817d0302081430891b50036003445880ae82b702d4007817d0302081430891b500364cb208bc181016a46d400d932d0b3d003e10f80b503ca14e4298817f001a007c2a1817d032e079c08b81c70396174c1bf815b0d86003a0adc17f02fa045c0e380b5032e079c42183da822f02d40cb81e71086045c0ad83db85860f6a0f3c53f0a6202ac4c6415b8a62150c10f86c3032e079c1bf8117016a0794006801f001f006c0578843021e0f4c27783db0666517c0078401099a11840ad4197816a06040be8202822f087c05a85390a6205fc0c0817d0392174c1dc8203043e14e4298817f02fa07242e9837f016a14fc0c08117032e186c10241978a62150c36180b503ca003400f83d3015635440ad4117843e14e4298817f02fa07242e9837f019202d40f2853f0302150c102859f0c3605741e9884307b655a466b81171f86065c7e9421f816a14fc2988181003e060c0be80cb043e315c102859f236a1adc9a348b18a2202d40c0817d09e6080c458851e90cf0c6443348b182fe00340c0801502fa006c213842500f602c40e5866b040921ee4bb869312090f6e056887b118625cc056897d10f606040be88b12c1646d410289610bca0f6a461c97d0196230c482415b8a62150c361800d003e043c0be815b139e40340cb902691af499c8ca918491ab139c46c48cf8a1e380a466c5070e15068e19781a3057624c2464c693217d22c6421887b116225cc971897c918b461409094f6918746ec4bb48c182964712456c0ab0c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e4a7e89cb23d6083c19c85e507ca104c51e4337867e083c40c893305fa13dc19c84df066e0cf419d81570ef2201472f8db308ae1cf2351c20f02161104397886c82e715ac1ac410b867e0544085817307bb083c19c83dd0d451b0e19c849513ad083e19c84a913d20c6c19c833f09be0cf419d87210a0a129c24e94cd102614643e6885b10c61d1c10786c3131e265ca5486511172268a361c20f10ee0cf419d8339067e533443185050e8e137c390849d10de1e048c68813092a14643e6885b0ff6194445c86c30fe652a450f46c3867e0ce426f886f0f02463424e8877094e1b0c4e886b7122d1fee5098925137227fc35b9566841f21dc19e833b06720cfca6688630a0a1d1c31387450d9a137c39084a71026146420787cd10b619343fd868b103653241074877867a0cec19c833f299a204c37c47fb86720cfc26f84a710de1e048c687fb0e2e1c4c16285cb12151fee19c8505067e137c19e833b299a204c28c886f0f0221dc3fd849509524634253897112f2241c4af86b72ace10544b1487786720cfc19e833b299a21bc3c087d505ee0c3c1958145230d0f9619f833909be0cdc19d85e50c1e0f922e0c5c10ced21be19f833909be0cf419d87210a0a12da1f2c8d1013a42541f2877c90db283ca548a4e90031b8c36e801e8fa30cfc19e833b0fa11fb639487ed043f087c26a85d923d51ffe31984bc867f0ce4444833f093a27423fdc49d12d914c61ea94a50b2614c23f9c49d092a27ea298c3d508c205f42eb8530814f14f42a088bd0642164c32240a18142029c00d46b38abe1574a38433f8d660cfca5589ee88270cdc19d84db0826231c71747cfabea1012359c4a913d11a8e24e84a914090f7624e8495141e203c4fd433f867e042c0ba84a913ea27a424a880f13ad05ae28384dd05f20c3428c832d01aa05aa19fc49513ae129c24e84a90a0a137438f833d06760cfc7e08518867f2744219840f07ba27a44c58415135a1b0c1a8833f0d461acca5b87ce8fd713e48ce47cb87e6529236bc4ff08661af4086845c8d8726b44e895671315138650f880f12fd11be31b83d4854b21dc15243dd883a278219cc10b13b50b4e27f87eb01f6011c68c83610ace51c2107c997130a548c4d1410b910a042c4b4820f02da27d401389ef05a6275c22a86cd0a161c7c19e83390676048c23787ff0f9613ac444420f85a6042c10783dd12be125c4b843dd8dae0f74169820f0d861384400898e8d870b4c10788e913391386a5484e109d627ba270c72105a60cf419d850d0f961e1418d8db713ad0f7624c82d3041e265437a88e88613023ca964307817a35fa169c10b12d205b4361887b060e0c2444484e910de13a419b833d067602641ef87fb0fee1e046bb82d307ba143452743dd804e220a183c87b0d86083c1ee886d09c2268c01391ed13521794390850d060d13862748337067a0cec04c83df0ff61fdc3c08d7705a6138428684ab1486009c52444e1867a0cec274833701320f7c3fb87fb0f0235dc16986b1101e14344608a4e87bb21ec361820f10fe13841ee88a30956128444e94a9111d0f7619b833d06761c7c27383dd0fe6201428688a90956203c44e487b8d86083c43d4883a3da179444187210a1a0c1c4444883866e0cec4548a3d09d2510c1ee8d3511a10c26107830910f710444c54309804e0f4c18489ef111221be19b833b13691f3e1e5801e8d87143c107816d0d86424410788c30a3a143c107809508661f3c07c920107f20fa403f84d48f9f236c255816d0a1e27a4219833d0676203ca5487cf149e22a438f887b0fa31d942758fc68f9f39344f787790eca2222361c985110612ac25089bf1366203c21994a91396271418487210a1a0c6c72688b30ef204e43b244e18bca17bc8f688a2861321bc45184e9138902fe42987750eca02fc40d410b841e262c255810a84cb143c973410b84ca083c4c5810b135a380c287849713ad09964f089e91286083c132898b00ea125c27089f50612275c090949d06421f4447344e184a60dde28688d684cb106c4c5410b841e0f4c132810b0f9e10ac2798898859b0dd41bb8529000e0d72085c26509c2144439483d3041e1f3c0a584f30a3e235421984d5112e042c31b925500220064475410b8e52052c27985110866135400b893907aa1b94166810d0216041c361852b07a20044475c12924421202361c6c311770d7417748979cd6529435c85fb0cce14f400b47cf841e1f3a43ec06f2441138610784e113162006250849713f51f3e4c5887d111113864eb84e113de1c7c273830d0a16048c45944e1a9522002132c9f51176225c27088d509da09941e9820f0a3e1e7c40c84c3142624946f88a350d5e1f3caf0941308b922ee46a84e12886083c4c584111175225e475820f04ca265c27088d510fa225ca558a35041e12ac4cb48eb881e138446a820f288622ee4c5887d1176026c4448819066e52aca5285e513d20f843fd876b2ca6245a270c325041e05bc4c588d513ea27bc255849713d20be4270947b04fe2522270c71f122e143415d84e091d3125c2558a1891cb165c96948df86b60d6400393c0910b083c250898a90fb104444244e1867a0cec273949511590996270830d0a1a21f413289ee90fb0cf419d887c8fa302f4aed8d6a89c3105c3e889ef11b6138425589e889c3) (ReplayFast.packedGroup 6 0x764190872905e2095c20182f90bbe0c3419587d30e6a094c5db8bea8e6b1cd42f2830d11b22026257827b91ae2f9a104c3210a221ca40ec83252806524436d83db0c2e05bc0a580ab2a1a0bc413d8208851b04cc016810b051a223c3e98d7d17cd1fee1298cef0f9b09fc5f5428d88060a3418682f9065a1f544298cad260e31b2146c2531959042e1468132800b042c002424582160912293c10b0a4d1d8608587608eb3042c40446ef82164c92338c10b101518fe08587588bbf0b0415a8bfa896f109c44c428d96ba2a2c44187d282671f343fd8133005a0a342018877084a2a442ef863f112e4c0c25b8b188c7f00b443b8133051a10942ef84031522212444b84eb231a4c0c56145df8c2255a40ec867703820812146c877005a04cc548863f0ce2122c37784250c2219cc33b8589018a192c2ef8205038604b414647d1a9b64cfa31fc425091618fc377c78d110a1e143ba930315fd18fe30895b6851b1e344374133805a21dc5488133051a18fc338c7d1113918fe656828d11120f9c22a863f0ce20c740ec809529621bbc2e9868505e20094719865b1d25222633891c70f0a222244eccaf25363282146c28d0ce25884659428d8a22498c1f383db0b8e227414682c90e39227665088492c962eb2099c02d113a0314099845507ce5764687489dace20314099c0c702661e347fc4885955232ca43bcc6d10ee00b454888850806567c44bc779111f464c444ccb32aa22f9a442cc6d2b3e1de4441d1930f1a2d745f38317275521fe2f7959290f7539c9338b3890ef2a44636960b195921be7df8ed500ea4e72436c09b10b7075412181f8907b35a4b40481d84963f72402c42713f90aae03a82aa8ff71f340b747f98626048407f93108fe713bc21088988fa3108438447cd805a05b460e478d817a2d723a5caa9281e038239cc0db1e851cde1de859728611cd60ec93b08dff0d4437f47238bee026c42c885b0fee1fe451483e28d8702aca8543df868e0f7a112d539044919c63388a908d4710546364671995a4b8c57f45eb883a1054642455185fe20f2016c02d02e90a8e15187348827042c181831b09ba146488388111026217c4298e192a561cdc33d857d0aa217ac40e43d9849a2d1a148c0df1776525c6b785010d9a09cc5fb402d995600b4148841307b2141c26e8cef083a1464408919309c3499c5ff441399ea59c42548cf087b31374b3884130242360420e90a6852300b414883d92afe35bc36685072ce20b0c2548bfb04e62efa1ecc31d2c6612a46794291805a32c45ae850709ba23748c988110952129c28c8291082a32bc6218c6d0c224992148c29116ea59c45b84291995e237409680bd0e3e59c41648b1917fe0c0c12181d502420a44826402d99560f6401684e103b20c74658921d10221a8a270c4e10d4620448c986708d471374282851909bf1074656402d87b205c426f81d9063a0c2c351921d102200b463646a386160c740ec8c89243a204437c44df87b232c426e85050ce2464c3c5881110d200b428c84df2912103c20c86270ce619d430885cb187519c651895511671140e0c891b502ba37fa1ecccab0a0a0f640b88cb109ba19c4351870b0d86140c5fc8deb056220445de849d094e1be46658c5b260a3212361c4a919d5140e18185050e16137418e8bf9025a048414e90571b02214424e84a7082a03742818ccb18b632149778a228d47141458a841d0a3220448c99551159d19c628284e10ce21c2c6564671955e1ed458a44e196e61ed467643dd82422fea1ecc3d907ba0ab4ab444df895232ba1eec4e107ba54c426f830309521c845b88bfb146202f40ea829089c304b415684e1027e415a270c33f0b9a0484b0d92ce87b30f64b1a831d096e137c26e83030826048414e86cb1b02465c4288627081e173c338873689bf33c41738bfc896f2b3c1738b1687b30f641ee84a5825a415c090841389522fea1eec3dd09522dc21eec24309522c5a1ecc12d07b20b2487543d9867e04841649062867f2b3c1218b38867b1b7c00b433b8f0a1e1c3ab87c50e450ce62e6874b0e350cde11c826f110109ce1399266841f114c2e5867726ca19d42c8819682d7076447e4157820e574a085c3390a0e0cfc26f833d0676042c19b871f060a12dc3e6878110b6206c92d816b07ba25b2085c10b0e3e0cda085c10b067e0cec19e833909be141c3e6885b041e055c345881b13dd083e19f83390a0e137c19d833d096e1e04107810b01f21f448c38495095213845214157867e0ce426f850706760cf425b878d0216055c182926712b1055e0ab833f06760cf419c84df0a0e1f3442d85e511720cde08589ee82af0cfc19c84df0a0e0cec19e84b70f02056404794b50e72204c28c840f0f9a216c085924b02ae22e44f74157867e0ce426f850706760cf425b878102b21ce4409851907b2055c189893c82af0cfc19c84df0a0e0cec19e84b70f02055c09c88b282d70cfc19d833d0672137c2838739102612dc3b5878d02d5083e08583390a0e083c19f84df067a0cec527871f060a1f4425b87cd0e7203e43c0885b1026056440d87370a32023caa7868b24b6179420789cb28a2283a085c6c3021610cc27b83370a2631eca69873d0d4e0f9445e89390fd90f9629c853f08fd0cde08584f70d860ce4283820f0d46292425289a9066e)) (q (ReplayFast.packedGroup 6 0x177e0ec93948b3b00e407d4515822a006c04f80fa89c3006421d9416814b027c05244df8c2a1b1a25ec60f2385112e254849d19c10a0626c828087b312a424e8ca4867f019498a433787a214ec29986ea85230764101428189b6320213ec41518e504261b783be81db124c178408780d6006a041c517000605c2006c181046d000e076810b001a045c27f91eb1cd650f4a91816d02961c9c001956905860424a3b8281094a074c04180868213045c006810b000655a4161831d01da13fc735943d02da052c39380fb1bce09f417881d303be021e22584df0a0e12a45df8b1717f633cc93382fb04b20c4c39081088007042c08b800d052204b407684ff23d617ec735943d2a4605b40a58727067e12f418982b90242021ca3b85db0de212947db957f017a1bb40019060810f13fc0a5872701f603e468c8de704fa0cdc19982c30b3a0bc40f180870012022c08a845109aa140412d80d101ae3cc219bcf55207e416425584a30f7103b6006810b022e551c27f91eb066e03ec1fe80ec866f003408581171cd613fca1e8de701db58d40764291822e042c006952309fe50f414894771cd647ac3b6956905020cdc207845702da052c39382c3094a020c22583d909bd115e735817d0e2218e433a43d9aa461a8a19bc10b022e003473584ff23d60a441ec95690502548ca1e947702da052c39396350586129404180b1006e112c26f96350bf60cdc0e581af090e2db2225c117021655a427f91eb0bf639ac6b784570b16008a1ecc11702160034a9184ff287a0a44a3b91eb1cd605b40a585db089612f439384a507b112f63af8ce6894b0ccc16193f687b355fc37683d88897045c148810b001a13fc8f5954707fa03b2148c10b01f6045c0068e6b02da112c3b695690506129414884de88af35bc31d93670cea3884354444b822e58d43b643d9a1ca19ac88243938026001c08a43378b9e465a076c2c90b9a1a32006c11702da0cdc085811709fe47ac735816d012203b400680fb07b214541c9844b063a115c05581ff0979112e0b6844b015620d21c9c0910aca0e4c5b69105063a1a9c1fd84e10bfa07fc66a4515801a042c07d80ed022e05b404884ff23d60c7ca1b91050a2a115c735856509fe052c39386031c9207fc340801e8a2b1e340628ff487b320641ec4457a14e0944a9843938dda023c225860907f6000c8814223826a4092006c1170bbe0c74085833501da05b473584ff23d60034048814b0e4e09f4178930f03be0f6422b8451090e032c28a84d5232e0e4c1b8822289c3137c25ec507097a20448c9921d09c1137e6748ce717760a6c5fb439387d610b2076c1172c6a177a006c1170bbe0c740ae816d021613fc006873d23d613142b285eb01da379c26f86010bea1a9c22b848707b610141c98875085e162c11b81cb00ee077c06545f5821617ac1ec44df821613fc08b873d063a47ac2b2814b0c3e09f498740ed89fe0c740a5872703b255a4321868101da137a2f5c4ff10ed112e283844b10f6464c40885eb295212f22f5c8850a31177e2ef80c50f1a042c6bd88351fb9177e062878d022e05b419b842d1fe9167600c80ed27d9137e0a594550c8512f6441851909b6322a225c5f50bd633921eccb6d1992339a19bc4df195509ee0c08672822f042c13d9523022d0a367cd8f8108963d3208bc16f021605d413d94431cd6307419b811705190e1615e87aa851b0e14146830d15fe177c6fe43858d7a32842518cae822f042c0ba827b2886100c1ec878d018a0cdc60e8117051a0b2c7e84117821605d413d84030f1a031428894a50bf639ac35e811705a618dc3a685970b16042c0ba812d2886100c1ec8d4f084e3ed47e98fd91faa0e149ce4337983a042c0ba827b1cd6510c292817d0b6a12f41ec8639035e589c19b870d0b3912f608594ab0a4a39ac34594a50bca510c1868aff175a0aec6fe8c6d19421f5404d810128d109ee6568c1d021605d425e88b104a632cc286827a897b1e340628c1d04a63f720d1c63b097a525c25c8d6f0dbe1b6c0d1815b0d29068e0d1957a910b136426d8c7891071be42548c86814b029400d487791060c840a587272a8e21dc73594a50d421ab466a866d04fa0984a3b80fa90ef39acadc84610d4221da441ccd10a6e481443bc3db0dbe55ea341c6db07b5055e21b815683f3026c2f981f88bdb1a0c079843e8b4b16942f68662901730bc6168bd087b30f64405486f99de50cc5fc4841ac8e558a41ac83516de094455748358496090c58a480b955e091c56f48099202494a3fdc4dd0a3247a439f476d818a1e347ee475f96e22c5c3af8c8680072dd45b886d300051d66ad9959e8e6b1cd404d809914b11cd657a8097151118be283876d11b917d620e8c82854b03f417e8288844b0a940b286cd0f12464c00b87b30fa6189c11242a5861a0ad409081650f121e1c8c987b30f8a1f4c15245e9861a2312085c10b19610826286830d0b66139c17c88d9191a0cb42fa85e90fa6217ca3194890afa19ec317410b8412042c099802d0e6a0c3457f824d0bbe550a39ac403195a0be457f824d23721f5442985f110121eea34fc5d50afa19ec2fa862f8c5e20d43ac428d85820aec5df4209805a04cc085828d04121cd442146718d3e21043384735861a0c2c17c87fb065a177e44787d284130c94104816f0296) (q (ReplayFast.packedGroup 6 0x3140298517210a09d4a4285f9085a44148b58ff5043624cc59b82e716c506960628517210a10c413a832503ca10a432686750eda07140de95ed0bd63fd4882912721ae069483944318a2e05c413a8431187a245c0ae902f018a30f428b843122d644143b68ff52bda41cc41181370cae449c0e291648c97253c2424217a20a45ac8398f9d22ca435c85b93f30aea085c6fc4541acce4b84b31436b817a2d8a13ac0c504e909f62c3836a84eb09f42c49317210a145c13a86690a82192c0ee892c92d72804716492d840a070c3b64541863e18cc2e1854084eb28044ad80c70c8a0c7c4b481dd066a24b413a896a92e30c7c2a0427d8a2e09f40b8496b92b6031c2168513063e1d44495965b116509f64ad8053210a145c4b589692b5e09f43948513063e55fc3a886370c6606fc37281970cee082c214816100ee13840524969818e0c7c19a8969037e230a4b5d08500a6145c49695af12d609f613e84a919ee25b63178b6292d7421428b892d2b5e014c3948513063e1d4431b86330dca14f40cb81950cee082c207888d0866225e5bd8896925b256c063842d0e52144c18f892b066a25a444682c32cde544a461c1dd29e11db6b3488c301ba035476a47398eda24b439c8fdc8bf3107420a85f917d60b9c64c4969818e343c11e46df890a11fc96d84330dbd0f6e0ec80a903b247440d683db2aba17d24b3c31d03b209848e6883d907a057a4b1c9610636228c26e84db18e925862548cc4892307640d688ab014a5574248495f9b8206b42fa495d80ce483a4adc02500fe25662f28c52912f12a444b49578e52363a44bc62f112d25562ae961c92a714b48e749519fc2438c0688f02834b0854149909f0349253e21c86ea929710cc4a6894b00f5253601e803908b5252e030806517b9252695e8484928f242c26e8b4104e62cca4a2c82d0901250e25d84b90f725064240427d882a31dc13e894185ce2f8249ed26f040524c696d8901126124ee0ca81ca926f02f45b24933817a2d9a3b4c769003d24c6b2c8128925b1db47fa49298e56185c5004925877a248c1e2405380a6422a491c03d2a0d247e9ee847e8327569c03d933f03260a42486c06900be073a36ccb1b028e1b62465c52925e521d609f8ee290834fd464987188e2b0534914433989aa09b62ec861a841f240499f4053a10a014c27f853710ea0416164826c80a74214b1a908500a604141628338820b421402987150b96210419a820f08a64d9416f846d040e05840ae81052996227e1db87e59dc21f923d7c6750756192a38ad0850e2a0b1446582df0a051c5684280530a2e2104ab48335018a0b7c0f984290e2a2d4c3d7807b00ca0184adb846d09091c5628b908500a6210419a82df03e610a4ab4880f0b9a56dc3c68675075611b432592a50e29210616490848f5f13e421984291256057422d94412339183ea9e860f1daa035c7a1460faa7a03440668ebe86e7050c80b80d11f5504168f0951d0ba22102029d085101e145c02988490d120b14063860f01565434a80889f018a0414a7785f50f5e200400f8373085e220c48b437386e61714a7d84848c1f4214029884928f6145c5bd875f085a0314486890a8aa3200438d440589761ee4a1c847e80a74214b1a90850aa2203c063889f2a1a13f405580530c120b2438b871b0b7a11ea029d085101e031c44f851707264834164833500a60b7c48c880080a7183c0fd87170e3612141d780530809154684296350aa1246610385690405154628b875f085a03142a88ff4922f4414b32876d26ea3fd248ad2732c2924461c9920d018a145c0fd848523f2244421783af0762073a488c405081224ac02383ad28b1243e266966f05e1154641180bd0a0e2d94596855116b1023600d80a50119242e28385191022464c485490d8ebe02f43178fd709ba136c1258c969217499c59b49098b8659f2081cb3116d6040c534490784b203f48d1478d8c1614ac29488ab0f1924161d3839b1e1523fe18688fe92070b1c19c48d188f6234247fc24728da237247ec433215123ee1de803d078923de289949691e712ec9b848f18d6a16fc38e48bd8a7a22f2477c43308fe01bc97348ed89523272468c6e10e26172c46848eb848e2d9a474c58d0909239e1238a6691b71a4464648d5848e38c2468c4330a261b844c888bd235611fa463c0bd16891826371860889bf12ec21c873d09be47aa462c6c90e25230e8828fdd01a63bfa460c14d2a9519fe363867f08fd17d62fa80a3003518b639481d90c5922ce372872911660984a89853c916714a4296852b04c249d2454c0672419228e2838bc0913b02f45ad4883883a106462348778c064faca3841119106044443b8bd2912f12745b5488f839a4fc41e148899a1e1d4a2fcc41d0bf12216129824716fd220e08882c105762e3243dc2b517d921de15f8b8690eb13fc3718536906b10ec44647b989764f0a088c2b902211eae17292c28c1f07ec38b87dd080a183c20546178c2e181400f45f58bea006a3c6c64b0cdd0f361e680ca8edb1db406a80cd1f391db6a1791048ebf107420a8c708de31c4c141871a8dbf12ec21d8a1a8b8b16ec2e2801e8db7129c24e8c588d7b105463b46a3a0c604f478346958872120a346c44309a9183e308842e8c1310cc23d880106ae575a2fac493273517ae20c8415186d) (ReplayFast.packedGroup 6 0xdd63fd8374867b18dc19e44a583b21c9cad7943d097a381cab484c12cb61292321d44d23da15942788727063a0764ab482550c861a04490875d28a91d0630a855f0e81204e89c839d1e391fee440879a8fd71d7428a479b8b26484c11c478da23a3df41eb91268ef70bfc4574761829618b23afc6e1002d163e08d8264805b125401645598ab2163a391c49502151b3e35a8a6f02022a1a35ac0fd01fe2e92359c097159518a6a54810a864f0aec17983268b731adc38e457d84a22b8a2a0c4950176020a291d5af02e113e6161956889b7064414844d7892a000a10ccc2d0da22f4a05dc51702ea086418e963301761ad220ac4f729a631ea155c5f3049e0bd43bd82d7013905de21c9330823f18e4aba40bb8a2e05d428384db082a146440a87670176144c10c811f02ee17cc12885b90cc105de0298176848b08840b841778a0e136c20a84d6823f144ca4b84db0a0e10542a08518823b203c0ba40bb82ee1d7c05d84db0a0e13e428c40bb848a05dc26d85070a3220448c98aa90176217caf7811d023e386493388150ece1dcc40987f50f521bd4232857d013615042f9825107c2198c0fb82ab0a4605e401a87608afb014c26d85438a0e135e28c88112326499c566424582ee135c0bb824509f320448c9850724ce2fc2122c81110be014ca448e190afa20448c98aa9017657bc08e811f0a0e499c40985410c5210543fa87a917da0914566417782ee086428b963502e905de359851702ea105484588112326141c933821909f22fc427f91eb0bf620448c9885f02ee1b3c1ec44f99022464c28392672116014c39188112326141c933881310a6014c2a1821910220c7490e81e103be217c8c98177045213e4ab481ad0376032c33795e323391c8e60887fb15a9150e25485428d9f06bc24346bd8136294a359c50709b625d22dbc6390b6d150e359873f18191506408919324ce2faa26bc5071c5e0c662548cbc850304841898540813b425404e92b083eb0c6439081f4844313fc2a1421984322d6411084dd0432421435e86cf0502135c391854311d91c8e26e84a919351be63918c748d9f1ed463846bd8432088426e84d70df2090c06295268443086484280c500a6088436786bd101e1ad2110c3170a0e2bc451880bd048607543c488670f66189c110819f05a10a0640782812952327a391d4a918d51be663a943d15e11b3e28385191022464c9338be08d6b12a46394219882a0862359c4a9093a2c3a10cc0530432136c84286b30d9e203c37c8b850d6a1c8c55b46f98432014c35986f91026214c556873f16c91b3e35986c389522d8a35acb850e7e2ada10dc21b1e0d17862f083d08d33251423f45b78b6e19d210cc415043252a426d849d0c5e2d6a10cc69909b6422ca5282190a0a1464408885f0d6625b4a0e8b368d67136c3174219818a145c4998ff5085a199c7ee8ff91216086445146a58132026c52b42458d9e026c12885f303ee09141f045e18bc20bc234cd0850a8613fc845408d8926023226fc43309bd07e612881f88c83139c43f4605858e1a9222cc50f131106760ce84588bf30bf448341338e5e04ca2fac3511141049618a81248bd7014c04142af875a4ea210ec2af043916762a689d28b2b0c3445a412b87364ee2092c1250255013e1cd804e8a07140c1ea454181fa4c42281c46f0c66234222cc4591692094455344598496090c570443195ce2d3219ac6890d6a007a0cec253048e0934559404584ea4e9a020c19d008a010407d4275806e167212ac02512b2546a076cc9301d908f6052815d291d069691a8e290409064e35985d280a7064c0d2851700a60c2c0b84053a10a0694ab4831d0a2e064c6e388f70c9a0834029832503ca05c4ad781fd1b8202e411e85cf04ea0954207896284ab09541e2427583b2569c0df9253052109560359253052206fcb35423d8a2e10a42f592d3220a454c86b82550f363f220fecdc703b206cc0d6829125020294aae81968327064c84281a52ad20c740ec851723a20b0c72881712a1a02ac9d882910c0a00040fe89710e2a259a054c1d90152474418e92af1b82257c2ca81b32aba230c00f41938a2e10b484281a512b609d40c9831d03b21d7411e930f05e2190c0008a010682186c14885672bed08f6ab482c3063a324c11e8966832742140d2831d03b2064c0d290850a2e10b413a884d0ebe150213ac95b03b20c74ab482c3121e4abc6e08595037206cc49588c30c821ca42898275111a596a199c63312e1088e32d91688437088c83141a58a2e05c40d29085043610c419a831f018e02ac16f8203018a4e6c1998503276202a4171950d09fa35ec307873900ee06d420783eb0bea032c48888c10d9a116219ac1a5210a086c0628335058602aca8684311af6183c39c896900f201dc1d881b9081e17d4906848508761b3424084598a02251c168c69905a110c6308963c84eb1d4445987528437069410d80c5210a145c0b881f301561b0c16f8335037e183a10dc1a50a2e05c428b842f018a02ac39c41ff993a3414acf8aa2834b145c0b89085034a0b0cade8502834b421428b817112b609d4a428053034a086cad785cf2c9e19d43c680c5081e10c444b843309f207fc03b83b729961164906894883ff183cac0815d03fe08043f581d12cea3752218d1f90762072c100860e8437)))) (q (q (ReplayFast.packedGroup 6 0xa74185864d01761704106802d04ee2afc4898413121e0f340d0429d84ee02ec2e084950bd62ec44668abe84ef0cec05d85c1176a52a405d85c1034312a45d940bb83420bfc01684a9093a4214041827712921504185831d054658cc32685410106083458289e517da104c14e841910a202ea151d633194909de24a85eb0a82000c25381a105fe00b4282833b05462fac62382b104b209da151c4dd083a1c2c2a1427787b209da0d0c33b092a000c2f584a7054652a42a0866d17de2c1c62587850562096417d87bd03410a8e25384a90a822fb458282a318910f663df81a086774214041963507b10686aea81a12acd00b60419085063a58cc01689608547559caea82fb0562096413b868b0f4d02ee6618c4909ba25da041d08b0896020c151864d08c2202c24a800301760cec36183cd16ca2ab44718b4f0832104a19dc33b08c3112c04182a3092a17ac00180bb018a02f423083cd09ae1374317841915d6090c7ee44d7894e312a230c8dd0f0a214c05d844b0106129c27d84dd09522c14a9588651891020e4a3844b08c223743c288530106127424a85eb194e25ec5d581f517c91186016849d1951112e2a09523054717041518b6108960c6c15184950bd61184496841d114624dc4668aac88c3118415194a90d851186151894688970a8c19dc02d16cd0a8e22587b50546137465f844b0f6a0a8c19d84a9295232f219dc4d919450a8e46e844b0f6a1e1442985410c5e103c19d8461122e32fc44182ff0545118623088830952559c357894e88c352a4853433b8f6a0cea225c44b005a3302225c541005a25642ab84d9092a11842258bb888c300b4663802d29522582225c4d9005a338c66786db08961fb461582c908c10c66129824d1619014e0918116805b4214029880b005a58d418c84fb0952137420e8507119a1464408919309ad13ee2548cc289af09dc56943198d7a0c62016c02d00a7150428b817109f6144c26b402d90ce014c01680830d7a1bfc26e895909522f2237fc4a91795014e37f80530e451bfe37f8867901e1c8a35ec31f2c661af4405d08b00a6135a35ed08b0d7a23dc26b46bda116170437f802d09ae521431386bd157d1bfe845831f09ae521428986270ea21b3425485070dfe09cc59f46ff8a0e1af41398ad28d7b090c35e43cd8b96108c37f835102ae0ef403280a124d20f34b0c46bd91ba02f418b88808ae34dcc5f641db840a082c2b881db00860fe405746b38d661af23f6c2f3057623fa3dcd49d05ba05dc37083d5070a1ee4356873c8433086461a86d517a91ec63a1880a8433119410c4431a95e10c23a6d44310cd1a1e62a8c508c030c344bc44a5aa4612920bbc6dd02ed16ee0168b2e8107098c041449181ea1a1a051c0a31209104e286841287cb0f948f543db845e1242118c23107b515663d88112880b12e420244e389c6236a270c14d09c115463f6874c806300c42ac446188c256e492c86010b76154235ec6bd14ed25ee55f8fa715f925e618d8317169925de21182a292eb2b642f78ae492e7165c9ad496da0a211a48794969a0e211a48a8496781f622d4af9925292c702840b148b58c7622d4abd494f883a32f243dc0672b751ace04c86b28f8757cc07d466d84ee2fba2ffc0290319170628b817504c613e404141e783b2367c2ff81e684f712eca2742798d7e09e43364119884616dc08c85c104f507860f0823a8f6741cc3b1d2a7224d192e32584808ce70b0443d42498a5a14a43794083892a020a0f9c1f302e107462e881d08107092404145b59bde2c22124d085005a19cc01682490176548c029850729ce1e143ba85b509ba129c3e18c4b021a57522dac50729ce1e1442980bb2a46014c28b862f0832258c21995d5269e312c3b18aea849300b405d952312ce253c029850729ce0f6431787890f161a2420787b310d2092431385b4849302f418b94890492090c96249678176145c407851324ba0ccc4b383d88ce719cc28b817112d251ec4a78959067525a606280bb0a2e0f6408695d5110610bc05e8ff48ce7145c0b886d7017637cc1ec45b58ce619d42da811892cf13d435f835723e6258e08681708d3347e434c495f8d121b8423783d50c660cd400f85bf8b7e1c4a4acc41d0c5d253e26e84d9194d2526a918540805b2cb436185170a8237cc016851702e251ec4a3c49d16b52516161957e925b13745b246878d0e0982490c099012e2af248bc41d17612446770821a81d307240749446921f10645cb428b85860a2a2e0c4230b81202e10c880a92170df438d4199833215c2482c1db27351f0e58394bb15310cee24e8ca28423048419d8165042a08443e1481392162414409490b872a0e841d18f0c920f3c741c78f1291db011c1ae48d3a6861edc36448d18b22007a461c00b0d8922de003810e8d73185435c9470916b008c2cc82388c33218c3c2861891671e6c91048af83aa0276180809c914310cc4ab48978866234a440d47925891ffe0b491930fa656122edc7d3096a3332193c2bb23660c9a020c4ff28ea0102011c7ff1ade525c25c80228a7f176c9fb4385890a1ee429f91ea849f093c1c244158866105243fcc7b0c06121a34bc5ef1f410e1634b838490cf47b4a2686a102b616d429282c92c4e1664082481589da11723fdc305116d1a06213963a8983072c25ed19f26ed) (ReplayFast.packedGroup 6 0x6e400c83c5025a11e484881bb037200641e2812d00da04a43ae847903e206cc908892b12620584a3b88c107e64a02114c65f22e505c60dd81b900320f1411d812d08e611e41e3822907fe01b490694df02e108ee96d8b9e845306ec0dc8019078a01b40f88229242107861e885dd03c108a6036920f02521d740ba92bb05e20764058d477125500660dc81bb016200620efc35d1d0e0d6a00cd21300da0064096819f0236077c366822908962f7a114c2ad054e1f1c3c595ef189907c60dc8019025a06ec036819f2bce166c2cc890703bf046c156812901e611fc280850f0aae220c13892670f0e1f1415382a10a82096429b82c50a2e204200cc12d01e206e400c40f18a2601b434c80f3025102c69098906803303c4036812d058606ec96d920d025203cc39483212a06053400c81750a2613641908729058e06cc0b792252b3612c426a80b103be0fc440983c71882128c62440f1825a07c4289831f10961ca403694910ea208a431e80f10a7a0bc496d8d1483e305d491288988093062c0f88793105e0122113c6230cdd088687591270cbe44a20fac11f0475077e3558278834701ac81d4105994a2ecc34d8cc281774ebc11a4069a7a201a2045c08b05e1008ea548e0b07261f0a006c09102ea1b6c0119523001a037c0d180bb0c5e148c286810524ce1e143ba94a90d7a096c43341058a1a09cc36692670f0a1dd4a9181f50e161ac40828a568177228c46e88cd14621e143ba87a90d62236cad794a50f4e179405d41a38046003406f850d2a4609dc93387850eea068c33688ff0fda07d435886ff2b5e1b9a006d569058655a416480230a1a1d0c0ef8171110200343f641df84ee068e14d862e804708840b8802310da037c14e87be804705c4a5286071cd655a418e84a52a46068c47b863b1ade22d401189670cfa4d9c2c59323050608dc33a86c703be10a428280ca8443037c12282210bfa59c4138886d0b1e26243df8171001a059412c95af096a1e14113857c848b0484487824510d9088611082768b7702f43414221818a020c34180bd01be05c4ad78221000604b41598fb50b76090c4054989817a163a4c3c7bf05ce1fb23e4c3130f92074c5db490d921a494a3cdc79b2705261668194331811019e0f280669307260c0a181391d65260e7a2813d1d6126062e584270b2616444928856917725ec45d497f8b024cf24becf4902723d4a4bdc2ef008e5662431cbb101fa218a4bcd0570272407a381c253162515062a085570da6220a2f5c7210e3e17aa35ec5bb0d7a139443346138c261c0a0c2c101030925de096939d00d125be82e813d1e05241e48383a307420e2478a4907920e0e9c1c8914a929325246384961a99e029a269d28309a51ba6374912092b3119c2349076929f15ac843494998ee18ac5ac492dab0e0f0a444c43302524b6c90684e108b614ac1ae41dd8a220b7c0ec81dd1112500a431cbb102022a723d8c433087604522cac2f9115a165449687d48e7b443495991088d0f0b1c38d45db8c562fc210cc7b1043230ba19bc475066e13522e0c4210d8113fe1869198899f124426a421d824225bc2ed821c89930c0c5124489882e2be20a7c13d01cd049e40c8bb080ff40cc83c8137225101a60938147028a3b5a033c927012e2a32012c07f063a0bac0a7814d1b36006c034823700d6019c01285e50296132426794db120208148e8817123da55a416481c1035213fc24480b50dca473227fc10b0246376a17dcd571c890a764b2800d84e61b34082825b04b2048418982b124ce1e1c3e282a1033e1e1427f8091053a47ac39e8607001a0a6c041400d8626096443185c10dfe1a9c39082fb03ea1d5c33681d3063a003212dc25902420c4c15892670f0e1f14150819f04e61b34220810104b601cc082868709fe024414e85cf128f01040e54105812204140be492d895e460a0c2c2b104b21a6c0c2491784ee0ac431746778ac2159c33b4891877200f41af402d805a2242487c02d180909c60168270920b00b463748ff805a323a256c02d095923760168b3a91b700b453d48cd805a2e2a451c02d17c5220e0168bda910300b4601486d805a301a433c02d16d1218e0168cd2902300b460a480b805a2b123f6c02d17851efe0168bc68f4f00b45684723805a2c02385c02d15ed1bfe0168b1c8dcf00b454f441f805a107a36dc02d19711b0e0168a928d7b00b45324683805a2d7a336c02d16f118be0168bae8bfb00b465b45eb805a34022e0c02d19fd163e0168b7c8afb00b45904557805a31922a1c02d188915060168c608a6f00b45ce428986020a22112c2b502420c3412380bd0449146618d850d017e218c3c28e1902d21b342c745178a1a0c3415a812104fe499c16795b08a0f0b1c94c450580be535a27dca8508222a0226ec1d92cf6470a26cc6e72a6504261a895d501d64834ac38108847706042fe823a89af157452d44a98e561cb400f44a7827a415a230c461092912762788536892b0c84a0144618d06524a225d5712bdd0cee19d857d1861107677c90e301b23dca20cc0d31fa1104e4a880d501ba3b221ecc493014a080a1e6c2472a4d0a76016829c812300b4048433b84a6093459142a3813617cc0fb429da87a024206fc02d01bd09de0168be883435024a7240bb85f621b2041ccbb005b422c19d80830a82)) (q (ReplayFast.packedGroup 6 0x37409e904c80d30d2490983a90366166c1b281b700d20a3c0a28147016e3b6a034c34924260ea40d9859b06ca06dc0348145027e051c19680b705420d0e06a8ec2816f057405b834306a24a64059406980d20d2690983a90366166c1b2892b030e213414782a101b603742cd836524260ea40d98187078203e41a4892a830f061c20e43c18db20f040c3c18713f10f061e080dd01ae4a1a1e0c1451db6036c7584349827e0f52034d2130366166c1b283c7027e01a210dd213075206cc2b7859b06ca104c75b83ff06a24f4410d83c106910ffe97093d104350f56909859b06ca01c41ea8eb1241a3aca1eac3c727a23b5a1e3c0810ade4cb41a4835107830644921406780ce2bea0bec92102f90556afc81552b6a3cda196ced91db6035476042eb8c562a6a153c6a727f10a860a38874851f051c147429d90260f1c036428f827e3b9a145d351129e0d7213cc001246a4f9c1f48efc84bb03f407f8ac083df37140f78f6303da3e320f7c1eb03de42ba11fc88105621fb20c3c0dd01ae3dea0aac0d3019e3ada098c3c5120e01b2097c67706bd030e1e0891b00d9024e71e806c810f0224043406d80da024a05ac611084a4bea036c543016a009c03694a9025d01b62a180b500da04c40618a81053a055414482a71af62bb42728aba825f10fc62640b580da2e5c09880c31502584c625406d80da04c42a180c3150202d4013812f18b203fc6f7815515de35ec61f412f8542150a05ac06d01862a040988c4b1c2a3102036c0c3150204c403680f90eca2064625406d97ae0c4c2a180b500da206408593730f1621a40c38c4d20fe3122036c0b50a86566435586b709da10cc22d95990a1e1e7c036825d2c6e49b42cb8bdd25b6077c70183e9109a025477e82e105d63a8c11f812e84bb1e7c276843308b6143c13288ef25b604a40ef814d07d2025477e406d8a1e20ec03640b58a8613b4288845507ce061c12e95990f3e10cc372894b0d7e116c29e80b5108a0314abc94ce84bb115497f86ab04ba0a2a0c3c4ed0d6e0b148ce871d051e070c4bb4131830e2e5c27c85430262009c13c802318920cb440c83ff09463162196c13104f2548c326854323da179401381870eea030c5408ba1165611245ca8619115d09e62a18131004e061c3bc919304f22e845188b2a84f3150c09884f1101a31248f685e5004e030c540827907fe31a45ab8c3f0647092c3b842798a8604c48f685e5004e1df43d680c3150235ec13c830106462d5c04b885a8647150c09882a189e2203421f42798a8604c4278880d1892009c1ff8aee8263312c3c0885d01862a0440d8779232604c408593c5030e2e5c27c8b4e82631a2c2a182a107ce0c8c13c8c4901861e7c177959912f62f5c09882b902421c04894907905861b12150c2a118990c8e196818717321de48c9832309f22d42196c0c31502312c13c946118910a8621f82798ef2464c15087792326042c407827917ad0a869b98bd6830f2f5c2a187790f820a8422a86cd030d0a863bc919304f355446264245acb659ca0f8c4fd2942379ca5940c3812605b42a140938126304a058d27317e5024e0618c4d0162024c5a740b181625582049c09303e209e4ab08403188e0a842a441f184f20c840f8956081272bacab082790806024c5408c472ac20c842978c4b04a60c3417c85b3065a1f4c8c98c370ec2052cab083210a220764192950d01560914a5e87ab29da185c26c8116848b5584288947d0ea1024eab08279064214bc20183250126045ca76878523261f4c6c391c718cd024eab0949f1892024c3ea83d5017e0912049c09317ad0f56ab0949f18921f5442982451b0a310213ccc4d0187030c25841a98c2206a2061c2791af62bac18780c30fa6464c1ea44b198960be413f8bd684f3558413c843e88f340dc81c86f72065115e01188c4852b0a54863444b8e2e245438d44499576510c5d8443f98920ffe1738bd687e3143418d919310be57bc3a292ab02361b34132811687ab55445eb43538be6105c7154323817a0c5c0b282a182422f5a13cc30f064a0a8417982bb06561f4c8c980231b6e09e2153cb9509ca30e2150c525172d0a760b685aa83c712ecaee41a18a1e15520bec6a514dd008e397800d0e9a008a020c6a5150e025c579402382de008c397800d2886149470594a51cd601040be94ab02da17ec3508711067a068408f81af08ae109c26041a182961c9c0d040238e5e0034a2185250046078ca528e6b02fa19ac38d85992c4d078e0b7872f0e9a0032011c023106d0686191829d01f633f40f181a0853b51dc29f429ba3d613c4ad1415b9e7611a479840238e5e00348f686070536510c011944d0d42160c3a68525128e05ba011c15b23da1834a2185250e4a1d340b78023264e566a0add1ed0c1a513435786a11302056a14dc66523d909e608b825b885636f2122c32103e314bc62540f1a92e1ca437083d512be07c4334863301e24b6c38984e124fe04a40e5806f294206543b441f18dc20f5424284830cd218cc909938308721c4c00f856d0395058627988990296144439485251cd652aca5286a108560fac1fd84d501f603bc1c9843f02521ee2058c22517ad01b63f888ef26f500660dc81bb00da07c400c83c702c212a42b38353140204a43ae80b0847717644604171889200c20b0c1710376) (q (ReplayFast.packedGroup 6 0x4384861904f05262faa350c3991e511a6e2e4841a852f0af474582970fa612bc9df46998e3611f448846958bee31d42f98b068d1323b4960867d8a5219b627a8011244119767268c768c7b308c2518c1a8c7710cc28788bb05de14a427a801124424834240426ba05609ac8a7460d8c7618341cc83971e0918ee88b8f03073e4492306cf01074a4462302c6510d950bde17b91b88ae315c4657438d8c0a0e041c68f108c0b3c6c1cc91368bef17c42f78af08a7f31c465f85f71605022e04584d48a5714fc4374329856e1b4c19444f58a560d5c1e844b185ee0bd452b425d84ba295a256c4ad227e0e8c78844ad872a01b47904387870e3c1a15fc141299108fe15f823e8853160c1c88428894b3c841c39152845319741144479863a076441e446f87d24b02214cf1b074e455a1edc46f22c9089e258839b0959079e27a87ce82bf10a40a0c42702ea0504213800d0e5e057c2e7860d084659c431c88f70c7635bca5895d9044d05062e7860d084e0f6c06285bb02820b240f341419fa205047638077028a04fc7d4920d1f690f6e2138255863a58cc0f3c5fd01060b9c13b415f8b9e1834213842304aa181431e831d094a079cb19866d02be199c31a91c3140222ac940817f2ad20f6c12283c7037e17f46e0895d2cea1a1477f9057026a11e2336d2070d8518f6213860d0c7316eca9441419fa201cc09d8141039e3ed4a3f8fa88c571534017834c8c331aa40bf4611886e1172306c42704ee109c06f860d0c5d057e18e815f03fa55a2306c423084e0ac412c800d05fe183430280df0e3e2414303868309ce0c743e4926a8c1b181421380df001a18bc30386830d260c74b1985fc8c0f1c7c13b862f122e096417f82108bdb261c2f64605884e05d22f6c0df119903ce07995868bc316fc06a85dd92d211ac23390668b7f16fc23584671f7116fe7f884691f7916e642689108b5f4f3c33482388b5b008c201826f0b96570c2db88050c6a4e249b2833508f62fca1a1c3431dcd16ae7f684691f7516a678883831e35169e792839b1e21168e2d180d10b460e4406b8f3a81771aa40ec80ba8b47166c0668ecd07063b2a2cdceb907063aea2ccc5991fce0e6c7f7459987060e3c7f445839e4a0e3c78d457d8afa3e2c1c18f828afb0e3c1cd8f7e892709441258ab4840b124c102456d910a2d2c1258c30810f13b42198bdd010e135229fc9850a7e1b4460544a78ada4f742538efe8adf04f47a9456da1f60e4477f452782f2160402a85d50f3a1e9429393968aaf143c77e4555807a0d7429493828a87078c6e4424582ba09122a0c5750b39118e00a829f08c514fe36a89848a7b16bc23486e88a6f2ec407c8dd68a6306e40dd81308a4b109c6de45238e3a1c6c27b86748a432124481445384de570c40285d709ee114a28bc3050606295a289c42124d1140e31a8639030211ec2df40ad9f6202b440a44f78cfa2342056c591015913968018469205513667c484691eb1135e2358f56898313b459e44b59ea611a47ba44b1a1de0e0c87a44ad871e43b21bfc37f0b5112ae1bf85ac869b0dfc1a6434b86fe0d2a250c37f09590da61bf836886cf0dfc1b3441f86fe14821cec37f083d01b61ce806c873f0e7c036439b873601b2208c41100d9127e24f806c893712ac036441b883601b21ccc39900d90e5e1cb806c87470e8c0364497892e01b21c8c39100d90e3e1c7806c871b0e34036438b871601b21c4c38900d90e1e1c3806c87070e0c0364381870201b21d3c3a700d90e961d2806c87430e8403644758b4601b2237c5a700d90f064ac83c080cf249c03342a384a20a8a153c4f7054d015602a897e88b7199426b443f88ea17b2193c56111210c4629280de84230c4410842f385e60c9a170c4eb0ff508c6190823084130aa410442878952126a0bbd3a12ada0a720b0c56111d9004e00988b6823b045c013810a81e34ffc7da40758dc2203c143811d0ebe527ca4e82df087e03c424587f305c24d0c3db806d02c21b2438b8713262e07149d8819d00ea3bfa078c11d087e13cca4e82dd293e1d7c28980f108b652a473594a50f72058429881770d5a0f941699317087624b2078c11d0a2610fc279851f08de12dc078445b823a527c3af82870dc2116c03685d10e260b84469445b823a144c21f84f30a3e0dfc215444988560a7221fc80f02dd0b8608e949d05c2527c3af85130dc2140c27687f108661edc4b04395872a01b2143c28701bd0a3e1bc93dd051e25ba202d2e70866247a143c5130dc20a1c21f84050a3d10fe37082870de2257c2e8875f293a0b74a4f85130e5210ac27787b70d120b1c34385bd0e2e4c5c00f86b70fba177420588c12bfa4c82143d49d05ba257ca4f875f101e1b841638687050e4c5c30281c3033a1b6220ec4a100d910668f5810a88271b7434a43ff88d2119c82a43d5a09e11ac87c43c783b20c7417843c1a0d211ac8aa436591ce29fa1a4c5f329190cb62f084d485430cb448582a10e390cb6030920c843703ac2e8821b059205b4b0685b91a15086e10d943905430f0c09884211a31086e38e82c502da044c46184ed112d01c603a806c801f166c038800e816f104c4a884191df101a690983a90366166c1b281b7069201a410d93d1082602dc36c421b80d20d240479213075206cc2cd836512de0a8410d8ef88543) (ReplayFast.packedGroup 6 0x1c4056840f062604840b287850f121dd43b980e501c2126c12a823f00ce07fc2908259154a29ac53a871f021d096604c8c9f2c262ea212ad44300460cc211fc141032a109403881f3062604840b287850eea103c3c4877301ca038424d8721042229845428a970d4a008c2908a9914e2043e17f810e8423025c04c8c7315e2008c2908c752c262e8a0fac1f3028206542128071015a103c5f8874b14f202645f0408ba4260c74a1282e505da022cab481bb0cde024c8098567086a07d20f9c16d032907a60a081d9284a22cc0d286690125076eab491c30cce11e20ead2db0981065606f80ad02be548c2f58965001a09c40ea8785032a07cc0e982df03b61dec13b41dbac6617b20cac0ad12ca07543c281950e4507569338276832b003418180ad04e2037c0af95230bd606543ab827704b218ba0cac00d0f7a050403880df015a103c0ea819503d2076cb1a85bb0e96163a0edc5ed047e485434985fc832b050403880ad04e225942078dbb04aa16ea087c25905620842056c0ad08060034397814111ee1aaa056c2d5015a05b40a0810f00ea065424d8c22832b126c5b1822517d9047624b8002815b05bc16a80ad07ce18cc013810f00ea25c44a28625084a0f9c333866902820474028849b066104760ca81da821f043c16a40ad85aa0f9c31984250282256c056810f865a0472056c4ed08aa0f9c2888729086625c427088a1015a0f4431d80090d7e043a196c141092d0b5600686390d06037c30342d1a2460e1c88e4213a67e084a045c08b06590ade1ff83d483df07bc586422b87d2011c96092d4841b00cc414819f8fc61e446f2834c83371a6c0cd85610b861724048819f037a484c252419f83360d3c34d85c30b92171c2b190b70ac2157c2948547227e435cae88035031a1e3c323819f04561edc1068fc922a64e0c256422ba92645ac06280551fe9067e2af916d0aba45a42b190b702f2151c93c916b0b02175431f867b12a645ba0cdc5610b92066c0cf822b24260852115cef700da433a0cfc5c90336158429481bd2706433c1c190d2833714a42e4819f25a6066c2b081eda1f60e0c878419f8b8e17242e181ed033649e42ae855f0ac615842a3909b033e08e47ee910d21e24444168910f006a149c5b141ed84560d3c2e481ed0ac20ada15ec937118e2f1444e42b7a23a01b4783422b83da170c2e4855f0ac2171c115956d27ba10bc17782b705262fb424f8be4856f41940368eea845717240f68561042b16a41c8806d226d07b610a85c30b9210bc0cf81ed14c6157c0cd834f0ac615842e38529270608ac13482d50f6e1d4c1b588c729460af415b82d116510b562e48561069e171c134819f0ac6157c190823529d20442134d0df07064382115cfd307063f5210ac5c30b9210bc0cf8a630aba10ac277834f0ac6158440387530f6e08ac0e395a704d107b61a785c307ce55a43db419b833e170c2e4834f0ac615842ae855f0b8e066c10a957f0b8617242ae855f069e158c0e385610b8e0cec16a870503da1eda19dc42f085613bc19d4215833e071c93c8215085e10ac27782d50677017c13442d58e0a08e42b64215a85a12f43828239042909a692991e7081508562498b7f04862c8a0cdc5c703360dac0f6c34f0aba170c2e388ab2ad20cea0cdc19f042a09a40f680b90a5217241a78563038e4e0c2e1842b085e15842ae855f210e066c8e587b711560c8411a956929d20b541298ae515721a4c85f914902f6457a16acb2515c22ec415e96088337085405c819f0ac615842ae823905aa2acc5c08955033650b40558bb123760d9216ac65322ba451c6d490bc83db02e41a785630b861724217855d0abe171c0f68251049a118c11c91cb210e0c8416a823529d22ec4ab488c9186509a605c85290b92067c1a78563038e4e0c2e1842b07a615842ae855f0a8e09a412884630472472c190823529d242ec5d8446384a2208a16ac25103ca0cecab48b7e84d30854134914307064562134c2d5226a446c8528fc904d2503216ac383088a42bc88f826905a90d3e2ae81c5094e1abc1a780d11e510fd62c28462869f1af436186ad094e07142b1855f0a8e3bcc79580351b6211143cb87e707ea0d3a35ec6c30b9201b2357c6c30b9201b436186ad0d7a4f3c25381c50ac615742af85471d8a3b443578ed28d871ab425386bd279e15840e28f1101a23faa35ec6bd038a158478891370b920e4235ec5c900da129c0e285630aba157c2a386bd1dde3c6478b86af806a36c43cb87e7088a1abc1a746bd8b920e0a1fac5c30b920fd2357c3d30b861ab42e4842a84fb017413e46ad838a15842e484ac894b129478583912261129e0e285c9094d1a8623894348d371a6c2e185c90d42104463846a18d42158487886a10b921a6c2e1855d0ac2103c203856301aa03748a286ad160607b477693b51f891ab634d85c30b8e15742b0840f0122172465e8407011e157c05591bf152a32fc1828d830f022174a158ca305de1aae24b810a8d43171c2ae8561081e170c34d85c9197a101c2b1855f0a52151c1cc83810d56035435786ad0d424e0c8ad46afa16a4e0c9698ec48d5b023c1e9803503da36c45818797015646fc3f38a95197e0d3ca8b94268d5717241c083990aba158420785c30d36101c29486ab07324e0c77f46ab9df607140de803724fe))))) (q (q (q (ReplayFast.packedGroup 6 0x42ef814b125622a43ae81150f32021c4b987128177003405d85d1084e108407941ff8a0a494a079c00d00ee072c000893b0bbe01140b684f302964ccc28d91c309ba232c30d82390bb21d7426a81150f62113c9ad8092817705b42ef807703b24ccc10191c3000234ac0e08093017610ac13d87b106e902ee006851b266602ec1ba884d11ca03b63d8848281d73fec9f8928080ef05b407581d901e601dc8e192812b4206fc0e18235064207fc05bc065207501de00680f301d602dc022816d03b203b414880ab2666568411a82dd064257a435481e301ee029403b82de81db03cc2ef816d01d607640df81c301da4ddc9d0821881db070c0df800101e6177c0b680eb022e02dc0ec814b00ee40ec0768219846a0c840ffc16b0e364d94a9b40ed83b208cc3ae82f101da21040ff40f3801a177c0b680eb022e02dc02281d9047208dc02f93772b4203048f382e3100e566c1018919238633f428981bf038603cc28d86750c36232c29d935b0de64e240ffc1110a7903ce00695a100be030467e937723ce144c279814b2582135422880f3077a109c465938902d7044414540f380be045c19f91ff12e615cc46587190c9a0444091905f20b23d54859905c81d7003405b84f30a1e03ac01c87b109020cfc28f40eb801a566c27995a12a1a143c05b81d9029608e411a93ef05ba0b8c11e84d508720034032807701d606fc2a192810d5210aa075c00d0472150c2158d251212186205bc00d03b204b407995870a1e03ac3ae959b047208d4171888c808b0034279814b0e4e05ac12d80b703fe143c02280f32b0e018426a80eb2b36494c9f78238808b00340b581ff04ea011410c4275801a09d403b82a72bca0eb41b68276854f0034287872709e60a9a10cc4df1b9107fe006816d0596044445894430327045c376812d05ca04b410c852b0246094c82640b7801a02dc0b6825b059604440b588b10e4e13cc0a5828b0a1e064c3a085df038e07fc18987f10866162c10f4313801a143c95a959b040251c43bf867e83ff003428781ff12222f7408a428b822e04b4376853c83270034287872709e6052c04982d30fe2579419b8011243102de006816d04b60b2ca2180b7263a073a05bc16d04b60b2c05b858d039d02de0c9816d04b605ac14585df075e0b2c0888277126a02da172c12320c109de006872709e6143c1b78277054f21dc2708514851705b412d82cb039d09de006850f0e4e13cc0a586b908660a9ca6584d5003e0f3c0654193801a05b412d82cb022205aca21828b05ca064c13b42e5801a0a2c16581112886163413b428b801a0b4c5a9828a84b7096c189804505c90c4e006849d0b2652ac1b885df0fd655d2172c00d04b612740b594ab05a6510c2c6844884b7003424e853302d652ac16984f3240a510c0b682e50126162c2e282ed04b604b2176c48505bd0b9600682ed093a0b94aba42ed84ea52ac02f87ea85cb0034279816d02d652ac169827505ca12742de85330ae61bd4a21872703ca14e438d842b037e01dc148851524a60bb428784e085db045c09682b7078226842df854f2aca20a441387910c8e295485690cd08d64122172c00d093a16f4a268dbd124a0b7e24b811681270f0c04942d588d604e476f42c5846e068c11a42b3806a4f52140d22306f6024a13dc00d09e6052c1f58d78810f0034287808684ef10ac306416d82da00320bac6b72aa904ce32a910e81bf066c2e9409185c21e12041c0072139003613d82d501be05d419280910bfa18bc006827705ce0acc04188f7026509ee0ba963505a909ce031821284b305044fe425580e2106c0734187816e24340c3415f80d6479a06cc16d04b2057c12a884d04e2057406c8de301ae04f47ac40d981b203742b7427180e6598c06e959084b305b404882590eba05b406f807304e201c42e784fd02620a740358351248e258a12cc25504b209c6211807084b305b4048425580e624ac0ae837301a603740a18fa882bf057c21640898e5e05b4006401b8bbe06b400d4081811202048fb423fab9a2aa2107c0711b7507fe21d8dc883eb169c1d3806d228107ce0cd91d283d307a473d83a71a3907a61d183a11a3d078616288f108a5076e18687fe832b41ac235916082fb05f40388f1a82fb448c0a2813f205a4de483540e18756148a045c40904f6101c0fd83cb098e3722033c6a515e2025c5424051815a065421281f301c202e408781db011613e40f0866700a247b403386a50d6605f42868c7505022a120f0c239037255a2045c1f3032a10940ed80b3015a0384087831d01720504038895b0a36147424b841d0116004400381e103d20144684823910f61354909898328e6113c2cd41e992b6033439a80411a2e4902045c195084a05040f981db01c202e420e84970a3a146c056810f00e2256c459808b019a1cd40208d1711122f72045c42502820144045823883b702b40ca842503e6038408780b90282076c480820f03d1043e05e893314c22d6459b955101321e143ba90951b062ab4a21893681c3050403880ad081e043c3a580e10ede464c5f881d586264eaa087c10f03e605040ca842500e202b404781db00ce1a9428681f50d66126c198884902fa0ac413992a914461b3408580f90d9e10cc0ea826483eb07cc0a08195084a126c12a410f83ea07cc0a08195084a) (ReplayFast.packedGroup 6 0x3211ec8b1001902fe05f800c84772264006423784ca003211ac5f5001908c645f800c845f100c006422d89160032114c4550019088e177800c8433353c00641fdab3200320fdd2fb00190746a26800c839f1e5400641c7ab3600320ddce03001906dea21800c83674bfc00641afa55a00320d2d2cd0019009e013800c832f0f9c0064193a3ee00320c3c50f001905fe276800c82d71444006415f884a003208ac421001903de28f800c81e7147400640ed8a360032075c4f3001902ee278800c816313bc006408d872a4452043c50d1965021639e82290446459203bc79f001901a66ec800c808b18742ae85650e3100660068045035a006403b8085080601ac9368087241a10e40d796370bbe372404683d9022a01a4177408d801a011400c8077010a100c035926d0e5614ec287830b09e61382043c00d0e5614ec287830b09e6566c27080a480d7173423686dd00d5021600680770a1e00641858045035a177c042959b014a10ec23f8087001a06bc0cb8a01111a484c21393cc810f0034acd80a50a1e13cc29d872b09c10216006850f241a03b203bc00d0032100c02281af02da01dc14881b7036606d49c4811102d6061c0a08e6280ef00340228019025a0c2c0d781ad02da07640528077010e07f416581bb045e09bc0d2828080ef04b40d781b52502065c21e825f266603da035c8ab02fd00660068045035e13cc0a580770032021405886f3049214ec03582870522003c28d81b7036a04c2035c00d008a06bc00c8077010a02c4379853b049201ac24e816d015602340da8e3681630034279814b0e521444267862c811b00340d680a5025a06bc2798087036606ec386928105023fec0838610810b00340228019025a01dc0d7806b035a05b404280a507e622ac23093332141021e9998910810b003426884cb008a06bc035849d03b20a448e18919036e06d42ec861b07de09ec14e4019801a01dc02281af00d612740d685df03b201d436e80870162023400c91c31232185c13640198bbe01140d6807700d601d404380b1011a07640558019010a0fcc94081b31ad20b7411e920d0fc902c60d781ad000212a41488a011252159c1a082e9047a11f4049408d801a143c279814b09aa23043d880a52b35021e006850f035e06b42ef81d909e6052c0da829125020f6421d921707e655646b44077801a01140d7806b093a06b42ef84f3029601dc287808d010e06e40de81b50e324a041ec8565087612a419c408d801a143c279814b2a1a24a490687b103f61352043c06b00ee0064215800d008a06b427985d1010e02c4052808d020e532a058c29103661c6a046c00d0ba2024c2878045035e12740d684f30296029421d8483241a1c4c34c81b325020fcc0584087801a143c1d487f101d61b7a00cc00d00d601140b680870ba2478c09880690522074499980eb00321162043c00d00d6143c2798045035e12740d685df03b2069404a829d036e066c94083d90476186a03bc00d00ee0114096806b092a06bc0d6816d2712174496582ec80ef003403b804500d606bc24e84f3029606e40d981bb05224a0405580870a620a74007935701d5021e0438ffb26a6024a043c00d015613cc0a5851b26ad01de006804500d606bc24e81ad0bbe07640a584cb099a1244178822d011a10dc21e8077036606ec9408bf30e2501de00684cb098613cc0a5844a80d701140d685df02da07640a58111059601ac043807709961334178822d011a10ec0c94077801a0114035816d0bbe06b403b926d0e561bb4287853b09e602ec240920d0252543427040bb801a01ac376850f02da0b2c2ef84f308fa147c19f80ee80ef0034165811100ee04b4906850f08fe02ec19f87e48177224c006407780ee0032043c00d00d601140b682cb022206bc0d681d905ba0ba42488b1f010e1c54a3e855904ca4d4c1454087801a566c052825f0dd601de0c9850f090501ae006814b0c5a1244035959b292600342888729111901ae006806b029618b4190851111621ca402281ad03b21c54a3e80a509ba1d52035c00d029618b4288804504625434a3e8754808b05b403582cb00ee1f94006808702da01ac1658077039e066c2ef804501760ebc07783b5025a4ad428787b108fe4af417740bb801a05b403582cb00ee13cc077851f0a1e04b2043c16d00d60b2c03b8111010e3c1c1d19126810f00340b6807700d604441658087038e052c077812d2872143c13c82d0810f01dc0b6806b05961f92035c07700d61f9400680f325b64ad4043850f241a23bc3d880bb00d613cc0a588a51002533c11c40f380d601dc077c6a3028e46f205dc08700d601dc0ec85b9115202ec07980ef08661562079c00d0a1e13cc0a58dc902be135205dc07700d658b404a408782da045c03580772c5a125a035c00d00ee05b4043959b2a1a01ac05d81cb01e608640968233846656347754233828604f48034219801a0004279851b2b3608643ca83a9233a1c343f84219812607fc1b78239106a0292079c00d03960804000893b0a3607640d2809308560dd40bf8d370872223205dc5d10b9a10aa035c06b23c612b2035c00d2a1a566c0ec84f3034a03ac2e883c503c61e7c22e8117025a0b14386959105ba50fc13880a500d60b541a1408782da076405d93330406070403b829d026207640b693330406)) (q (ReplayFast.packedGroup 6 0x393463587792b3d0b0e2868ca50ff22fb2154c31b1b6e1e143c3878b0eea1f14434810f0552567c83f8c72855331d46618d77059e21cc5f7410f8dea0784108810f1b06061617e8bb4824b08fc18d8127017e103c27d8a99150a139c0c28a910e9e1e1c3c587c510d241fc54b81e114e2049453c4185953201dc54782a903c209645388a790bca0bfc0c242a9951e128c54b423f824e02fc011823f09f62a5c1778499152108fe05d80bf287a008c11f8af1160a1044177849915fd08fe05f80bb024e50f4033840f06020234ab482c3021e1de48c9874f2aa20a1c5f3410f9aee054c07e8ba2811b02ec046943d00ce1d0c062892b00e6043c1808aa9047e1e1412187751aee2d62093c12701d6061c20780f6824f05b4001840f024e0aa40f1874f0f0e1f141ec8ddf171e04945e743d9891e306a154cab11845049e0018509017e19341878127024653b43c291930f16214c3e9886928ca31cc4f28219198606dc582823b857237f2093c0bf0006103c3a791930fa6078c18781271bbe08ec00e8ba284771d3c3c5886923261f4c3c288530246008c18785090c9a00744898bb50433139c15487bb2a921b2c34f9462824f1d3c3c58869091e38445f240bf881e024405f82191982049c54a823b195a2ac465e94ab0673123c651423b8122103c1434127817e103c04880bb024e05846564127817e31c4274840f01220864660848f0636328cac48126817f105c048840f04762a14044833904a6086405f850d11ae2f8211dc151047631dc1e8c02702dd08ee05d872f02c231b4558848f0df231ca05fc41718ed02460488417017e02442078cbf152a0c146bb877923260f44085848f0e9e328c660817f04750f460488cbf017e2a541828d770ef2464c20783d107af3304aa88bea87a301d465e80770946328a05fc0bf081e05b419c8cbf05f203ac11d87cd198102fe20b8091817e0ce40488c73081e0f4403b83d5894631aa1e8c09118e60f1624c810a812331d4207816d03c62a141e28c6b02fe01dc11d810b18ee02443a743c598ea0c14ad48779078a123c08543c5830e01d432e40bf98e231d4207825305f202fc075830d23721f4c8c98db70787058408540bf98e231d417c8253150a0f0c18691b90faa1dd46c180cf09fe042c03a80bf0676138c63543c3882e094c1868a8518ea31dc275850d11b221ac3288746872b452c234906c86eb06f425e823886b3048c0908bf8863b41cc1cb9078854f104463b429f984230942f88ada84571624989420386ea41aa0e0c0c509f2009418e820303b235a42c4819b09520f1c3ae919f02da4a8cab481c128aa548464982292399080e06281d904060704ab44161830e03da046d523287a02ca004c0091e520e448ad403181da00561158160801300240368f288013002401883c5011a4514153921321b202c474d83a322c60fa41ca917f002a504420c846b20e900562c28e9b030e13542399075053e00543d0881f026a167c81887dd22e10a9e8a2800900620f1474d956d2456001c96a82e307d201da00fc18708260f2c2e3801e801300c41e28e9b228a0b340c383c303be00240039221088614a41ac844d054d0f167468e530ac212fa0b9c64911c102360188f0f1e4615842c6808d10620d72046c0b10ac2348c74d956d2456061c003835f05c60fa407b40319d3601c47878d2307423c7c0188f270fba3b7404680b107d20e548bf83c5030e135423981391dd102362b5817306ba002400382cd08860232018c3a11e3e348c74d803122fe0f3e23b83950b2e50d41e19221000e077a1cac0b107d21a82018c3a11e3e348c74d867b006202c41f492131dea0f14232818709aa11cc1ca8ee8878b1064a08846b1dd100c63808d231d3648d477888df088200c476e82cd030e0f0a1cac6f707290f0e344925687830b2438d42b98ce6308c15c8bce876b10cca3943af875e0e8c1c89152875f3c6c1c48f20872b19ec1fa438dab96598a005c00b04650e1e1ca838707190e561c39172871b45ec32b910c870f0e1c327865b221d0e1e8ba865322110dee2c480de86eb41941c0907285d319dc1ae41e9a44a03da041c1e9010648aa0f4c35b059a0254219818702fe07a426a867d06ba23b400382e886b749441ac834506b614a4418813086e7061c0bf894a86e3042c0018d7b0fa10d961c684a4867b409409c9062866b0cf41d08334867b0cf41c4839522650cf619e9138869f0e6c8ab4343871e45021a0c0bd16b10cf61c1914a866b0e3c1cd913083331b8c400833503310ba60bf82e903d20024346433b98e6330c65e960b152d0ce660b841718410cde2b291f085cb10cc172432da1e20f5c7bc431381be07cc474408d830e1132040c38901190036040800c83c30784006408b81160032087c10f00190c2eaf2800c85e3150c00640b5816a0032177c52500190bb66e4800c85d3130400642e59f620032171c55700190b762d6800c801f003c006421b8436003216ac3f100190b46467800c85430a8400642cba3de0032162c88b001906a60d4800c83c7078c00641df83be0032153c8bb001906860d0800c8517221c00642879b7a0032140c5c1001907760ee800c84ef14bc0064225844a003213ac6c1001909c628c800c84df1274006426d8d020032132c33d0019097e321800c84b712dc0064017802e) (q (ReplayFast.packedGroup 6 0x173c1de80b70ce9020e24d8023801602b4034802302a2020c070956d271e19d2070c0ad0046054404181190b9a002c098811d02fe047c1ab816f05920382041c0690016061c03b807505a20d6c08780e90302041c0419383283214a43438456820f002c915837927ba0e32074c0690016041a011c0ad0046002c07480eb01ee063c0568069092d047e00581e300d22534174411d801601a4098803d025d0466034800b02ee041e2e6833481d305bc034802302da1aac034800b00ee107454740ad815a308c074816d152d03a60748107023204743c280fd0eea2ecc6bb881918e6330c9818d8306122c1208ec0e902321e143ba8d770eca31cca918cc28233002c0838077195e1d3c0b38cc5045e0daa083c0e9194a56a43bc919317da15c4aa881d5030e3314a4b836a81d30c141808cc3036e2c12056c0ad198a08bc5b1822517d902b607480ad198606dc582830f064a1f4c11d40e9a32655445f640ad85f209fc5f6406b8622044a028c0ef00a2018624b849b00c200f403d8063039248d49f380b106e6042c20c8d7b103203a2030c32706e618a4657405180a20e6c1c180610272049c1bc905a80c301441c1839b2246019499383792045014624b90590272408401c932726ee01940318fdf222a43242c38269215a010e3d187ef04f90046215800b80a2002c03080ad028200440fa8141242616ba008c1410429002e0088047001500460af814100220b34030909d0851002e0088061001500460af81410022077c0218011038e05ba008c0ed02de03ac0a5814102be495c4768433020e004426a81410129004629484f50cda004448e406180c20504056815f1a4a0dd2030c14102be01840f082de80c301ac0a082df015a050425e879b044e1664030933f035501860a081870f36047c11780610c9501ae0568141097a1e6c0af80230b9a04740d48187023201ec0d680610d5208e44a18485090218d4035816f03321c943d88162823302b40a084bd0b9a04743cd8211023200dc0d5c0cd0af906a60a086aa823b0504117815f10e20d1401e81e106ba34dc29682490a0504660af8141044e21c41a281e102fe039624b8418815b0504038840f00a202b408c8933023a10c40728c2716ce2c243b982f5035104760568119126601440a08071081e06dc08e80e5184e2d9c663877305f206a63ec88d4823b02b408c805111d6309a08cc0ad00a218040af814100e206a4062864d081e143411881b702321d2c107808f023a08b49098219168a06ac8c8421995521e2c43491930fa61e14429850d048e238c5ac8b65043204fc4564119836e193405e88c7126e238c5ac84e702321f4c3ea885f10a6522470c95490d3e1eea08cc8c705f203ac195801d02322cb42e6950904e6141a118c50d015a0144300815f028201c420782311616083c47188c7155a2d64104809b126e039c011877302321f646fe423184622b6c1238aac846309341218b44823b050408e81a8845b03ac0af8141038e50542d1859904260dcc3359535072508462e6859883c30dcc1a241a980a205ba041c29d010604c20c7c1870215060629a887d082505c6ab6821482b7308c1738bce82330dac16088c6820b048c1ee40f1828205ac07b80f12449040e380903681e325140b5823102da0414089822f018a09b40348229004e0cdc0cb86650c6e050411680f70d9e03c408c86770c160ef4059825d0d4a0df44be82430206520c44e80d5051904160b5823102da044c11780c504da01a41148027066e065c3329037020a520c49b8691113904660a08161244a0ccc0cb40698282172c034816b00ea099412d828b04b203c6a6e923d286103267d681451fc501a60a0806901920b741648141047d03261088069054e09240c081bb098a172c0a082a70e6e0d541a880b10046042c12c82bf01c204640d48401019219e416393a502e224ac07883ad031e136406a815a831f033406d85aa82e30afc2e581410e6e008c08586f50c9a1d744b991fb248e0784154846902e2036c1ca90b704d643440f5818e82e33e3c7b181711e950aa637a82a901b63d6c7a881711e890aa637a84e5216e05c483741e18dea426c47c813902e2414a078c92b075a25b425a80cf01e106062e5814100d2084415387370492078c0c081e10b6e53741b08ddf02dd06060348211054e09242e581410046096415f895b075616dc31181810952006434283c702dd0a9e2e5814110ae0a9c15494dd056e541c1d5847a856f008c085814104b2100415f82ff0346177415b80db0686119c26b43439eba11a47c842ff92560eb417f42a9828216da153c5cb028216dca184211825a172c0a0816104220df447d83bd0cee06ba108c14102c2172c1e0922480d3172c0a08211055201a4153813080d305040f18023075a01a4085812d018a0bfe2f082b68553172c0a083bd054f0a9c2c982be831f153c0c7923906fd0a9e2e581410f5d08fe91281608423172c0a082110dc61eba108d2f5057d049e09c905e824b04941a79136824b0e0c1a1410f854e049c0b780bf047e0494087841104222504639421198ea1bd415487850eea08446c142a9aaa22f82087c125047e02fc18d850d081e0aa4085816109760bfc15f810f0c4e1de48c9885f2bde1d2408d86cd03410bfe20780770586330c177c4a3194d0b0e0c382c32536) (ReplayFast.packedGroup 6 0x152c7798f2d0e26120c97380090e7605e42bb867b19b2337c3d885e704c619c2003c00706c6085411987dd008e4b541858497015d001e006802b003e001c916401f8016007c10a80df02e2061c11980ef0e1e120c16387b0803f002c2b0909d07ee06bc00f80df062607cc0ca8418803f003400f802b827a3c6a00fd09d25aa0fa404a956d030e1014171869d0276349a006cddd1bb60034839800b001e04540159079006e41ac2c6922d01be0de4ab680071dd6061c00f8efd00da4b548324037801a41cc0078115006e0e447754037805641e40069073001e045482b838320ca4f8401e8f5f26ee03347df402b801a41cc007811507360e3c1d3906520d60abc775400f801a41cc01b800f1dd60edc832802b20f20ec4835857900aa401c3ef87e3105249c40078eeb005641e40069073006e0edc832814520c61f7c3f09283076241ac2bc849906d201740dc904a80ab003c775803900aa411401b800d20e60ec483583b720ca00ac83c80570e0e128c83181b92096415c02e812a80af00d42bc854d24e247f441482630fc6049c1a68441091e000c0894055805641e401b800d20e6003c77583b120d615e41db906500aa42040df90630e0e05148038285036a49c482582451052209c02e8f5f0fc64a0c315848f06d101560078eeb005641e401b800d20e60ec48358579076e4194380805526da401a02ac02b20f21c0401b800d20e6003c77583b120d615e41db9065036a013c8259057005e1fa408e400f80e608cc0079056806f00ac83c839b071e0e9c832906b0aaa3baa015c00d20e6002c01583bb085500ae82b8eeb0466003e06880d70239003601180bf001e00341c4906a801b00ac007800d20ca103c016d22b2ada001c03b92d48057003c006906520f20e941c58eeb275241aa007c3d3001a419403e8351001e41e4207802b20fa00b4775811f026100b600690650dfa41ac01b8fbf019e015c7af802d1ff6041a01bd5a10266415a015d07900563efc82b80dd01b63bacad08f5e80571954006906501a63bac1ce86fd0ffa134c835400f801a41941a883271dd6037482b400d801a003c1a3840f0732080c1bc8eea801b0034775813500fa003c1a3840f006e24d407e400d826a0f4c0078347081e0ecc16281fb20d605ac115800d038641f47df90450afe015c804930106cd003e09a840f063a0d1c00782cb098a0b12007d079001e197c82b400f881e0c7483c8347026a0f4c03e800f1dd6030c01580d31f7e068c2a0907c801f103c18e813500fa41e42a68347058a0ef439b9431001e02dc841857303fe412c83e86fb1f7e0154946837e826b008c05f413381b63d7a08fc0d303463efa08ecf5f25c23efa083c65920f503f60698fbe81b3175c08e40138006042c00988192b9502e60ae87d0815f0744085404380864c2203ec11501620582006c00d233500de1df8364800b0014b358f210eda036401b807d010900de01b807da4a60704a6d4037abee10044044005800a1ce402f803723ce03f201bd105000a3e7439c8251010a0ee40e180b9227d00160b6811f006e001404281fb1202070c0834005823e44fc8828251000a13e41fe90b7056611040898447205d001608f913f006e44141258251018a3fd45568201216e05e41598a550ab600d4220878f0f2e1f9c1a583d3015e24c401f807d20e60014817411fa20a19341dc9165010a195c200856702da45ac0598a5b004e097c06340fd82da1ce407e83b9007a047c0b080c50eba34fc27c90732c1a04e481740fda20a3e7439c8251227e0b2c05c8569220a19340df81c322ca195c8b58a5b004e55a406340b9805e05b485b8a550ab61e5c3f3834b127a1a9204ec00b013a18840a880b30d4a03a47d0409d82a202cc352809d02fe002c393829b03a220646b18cd5090e03b42ec84d508a23d3c07e8abe813b05fc0058301013a1c9c14d81d11032358c66a848701da176426a84511e9e03f40a18bb104a2122204ecd39001618841a48cbe808304cc059800b008202746388af304a23de204ec00b013a2c3469c909519b61de4013919319ba55445fa409d95fa13a420782510be6425404e8dab0efa074c05c876706a6227431394248267306c020800b081e0c642588133065e1f543ec87750ee635dc0ac815301ce31c457984af026a076a099c4b100160c6402081471aee054c0a08ba504ce04ca0a3c40f0efa1dcc0a380e6828335dc6c18c7f06220b0463e41338082002c09982fd02821ac435a81528283002c3be87ad057630a460c82a315b904ce5d88b91174a29cc1558ac0825f153c2ff41278f620bb208fc17f247a021208ec56509ed046688281332211043e0f9837b002d037e2c680de820f596c10280b281d31a5429f40e1952a0bac53040b597ca2f145f7408d82464222011c00b016a008a041c4a3151d008e011800b010603c40468077015a03841738be481c3128c01140ad894632a2046c0e1017602b404180230932128c04640e1878a008a056c0ad010603c4005802301620d440b0952302162ac42468ca8815b002c05680b581d605b40b081170932008a056c08301e2002c0f180230dea02b42518499011a02ec0bf810b194e2a3c1618ca8811b03c40058161021610645488cb3194250f42fd848715fe16dc04640ad801602c40dd80b502c213140c994db297e)))) (q (q (ReplayFast.packedGroup 6 0xb9c3c28caf0f7a0c442fc8bac800b008c076803b00aa01340b68057000a00aa01dc0bf00aa01340b680570836007c3a7878510a600ec02c848f151d016626284c3295208d40ba955515321794538868b24f500ee00f874f0f0a214c3ba81230836130c02e8059295200ec0ba818480bb181445c4059803e1d3c3c28775091e329c6bd831115fa0a945d54057803e2a54091874f0f0a1dd419c801f0636140425c84c3295232fcb09853726210156026816d003e12e42618499152e1d3c3c28775092e123c6528055176620641708cc280ab0bf4358803b18e501460118cc0803f061c0b5801f196500ee08a88a68057061c015803a809f007c08b404d830e04b40c38049806e045a015d3990055007e0918015825a0032000c0150002007c01ac125034e001a00fc001002a10a2000c0012822001a000c187059207a4005842b0162061c01a8001003e08dc47781292872178c1fc81c6803f0004164800b08561d6c386860904461cb41e74001806a002c21580b1058e00041c98213003d000601a82c9001610ac058875b24260b1c00a950d038e06241f681cb000207c42388712806b061c005842b03020b1c1648015003e0dcc0df94192706062438985290d921c9c6bd800700ca4c9c44d83730eb6002c21580b107a6061c239884d09aa1e6c1f5819d070e426c431901d20323d24024901a803f0054005842b030e02c407b8095000e07d423983e9003e135200ac035030e0b243ad819b0b7a12a438881e9009a00540fe92d525b6001a026c1c50087001c9ee8214807f39aca52803f265e1f740e3403f830e02ec07b94a50e4e10ac003827b07f611cc0e39379042900f61da82ec8073156c0cf4035825a001a017c0231841004e009802d000e0ec403283b3001a04fc110903b0cea0d62009c02d000e0ec41d683b3001a06fc017914100aa442485c8013267600d2009c007001a000c39b8012806b044c22082b303ca07ac9bf8f9e805f06fc0dc8007075a0ec40068139005a00bc89f902f21ae441485b805902561104222848f22da000c99a402f837e06e400383ad076200b41d98039006a00bc86380db1ee100be0068059007a0cb47bc802f0af60034027911124ee16743f080850232191c06c829525ad00f606d840d009a3d0c0d18fa28073001c00690f1219e42ac32f80590af6153c25588270c8e4bac9ae914703463faa01ac1bf0372003409c802d00724044863908d02ba197c01a803d01aa3f3a01ec1a3245e43741e98540807306fc00383b100f200b400680590072426c2d8804d034642f201cc57b001a016409c8007006a013c01c897922220574141811326fe11040f282b2807300d42bd865f081a04ac2ce8441091e0f4c00192a3007e3eba016c00d000e0ec41d983ad00ee01f40b080eb005a00e437a80bb03420db409f813909461c04021803d205e040c05f833704d900f601f878d287600f4048916c80872a1ca7f8c7e807b03c40df826d07561ebc14889530c4500b68b28055007e00b201cc00707620584075807d00ee0db41d9800d0072459402a80bf007e04fc07880691f3e44a419881bf007900e600383b102c203ac05d81a100fa01dc1b68465075a0ecc003800d027e04e401c833d205e40a40dc81bf017e09b4808900f00d20cdc2bd8035009e40da01cc113007e00e489f911d1f0e02fc0df82c7066203c401ec2910f5d00e62a680392aca107c2bd864d0122449c0dc90d6807320a441587e310061284222803922da449c386943a807302fc9b580691efa50ec7d2401388d645e2003c0430076004c003800d007a06fc01c8979024a226c032933f00aa014409c8f4e80ab04e4819405180a24fcc3c8882900aa0e6c8a340558aea195c24d854480a30e6c855403980720cfc092404b801a04fc19e4043800e071401ec00d027e014201dc013000e003401d81c3037a071401e932700ca012c021808080974c9c02f806522a644fc85b910521ae3fd40bd81e503d602e47ce4043809644dc86782930246010a025c38102f900f6003803b038a004c00687b306f2020409b902d070240a201dc00700260cd4032807b264e4cfc01d803d0f664df40dc8216807b004c003833500ca4cfc01e83971f0e036c878403d8026001c19a8065267e00b67cf80db2211004e016800700960abc01e937700f6018c02a81c500ba004c02b405d800e00f49bb82af005a15ac178835d092e0dc439c405780ae42d481690d31fe6457c8ab805d21f5015e02b838b1fea40bc86b916d216e441402ec17326b9015e8bb8ff721b642e4819910911c2161c9e5405580c2001a009c007007a0abc03d802d001a0bc40918012809700b4003803d27ce01dc0df804b00f600dc009404b800e070c157802d001a1d8c006807f071640b409b9122806f048c006402d800e21c4079802d03c20392016c007007a01ec031804b26ee0abc43883d307f200b401b830b039e0d7c005841d0416015c1c7805503dd015e7cf8ff7019a442202ac38f08ea3e4c86990b522b6062c024878f22ba191c6b987b6806f03cc003887101c900b60798007055e21c4193830b01c9001e003802b875e12b4016802b22ca0e8c792402b874e0e84790401f9a4e0e9c7494007800e07d40058095001a08cc3ee8047092e107424d813d015e3c942c18d271e56061c13c83cf1a22) (ReplayFast.packedGroup 6 0x4005825300222b4c2f48377017a2c9c11e8ab48023002c20b80010012094c008801f002a20fc3b5918517d9007e0008bed00160004004825306ee3312008c00900020c340058087082e094c192811100320cbc04080110fb2045c3b3801f1706303c10e8bcc803f39ac03f94a509be53042f291f5017d005600080090016094c73586bb0536179430186610c4e22f4082801480230004008800a8027002c20b800904a60bd4ac285f301361f543ec87a90fea1dcc3b381f703f20f840738353004205e416c81d70a9a0e7c2ba9565105201943f187910dde0904097868f05e500463da8b62800b3314000c00b00120004002801300220edc0d340118022004e192800707520edc0778233008e01241638126800b0014004400180120014004800b01a6007c0098001081e00c400880530542016c15a812d006a561c021808a80b70ec48949123223a4d04812405380e6046c12982ad065e1f643eb87730eee039c0a4808f01f2071a008c253064a2134008404381d61c9c07d87cb018d00d603a812c8063007c004800b000200c41d8823301de00341298325058e00d41c98cfd0182004201ac05304461c3411b4031801a0024005801f0026094c878910921f6016c8f240138ba20002008ceff0c1e050c999901e8003094c20d8011002600c4000828e8063085406c80068027049401a801303e900161928004803f034c0058009003e0c9400280d101ae000404a814b04a600d406c804300621f9206cd39906e60c9c0f640d7a7ba00d206ac14b01d61cb41e5804481a7210c0044035800200d4427871a800b00140f440238046043a068c0050589033e01181dc819b008c26e40c980464d0a063c0051181030e00284e0817f00142a840a78046029a05cc023104502de0118cd4815f008c71240998046573a049c0051c990246002818280db008c98c40618046187a02ac0230c41011600284d4807f008c063402b804631c200ec00501ed002e004802b00460c9400587d3232653b408b807507ad002e011830d003a2ec41888beb1afa00b2004c009007e002c015403f82de00240b6802e801301540b680910012024c0b687b516890026048805502da02dc00481172ade2f3a004c06d013200fc0b68009008a10cc56d8bcf184a018460d955106065412022c00509061b3470c88690f1602ba004c03f02da046caf787850f16214c4348e190d9a4b6c05f800902ae02e2004c005004600fc0b680eb012a000493f88c1079601840228008817f001409488ef01732b6c61280610992306a05bc055012205b4049403f804600140a580eb0e4e09d4a558e6b0502529400f803f07d64a3a04cc16d0132024e0498c26813301b40b680b9016e52ac73594a50d16179456d8099179e305c5c78c1b04a2026caf78101056223d205bcc17184a02dc5638ab92aa21e0cb2640b98622305c6128adb016f1cfc4289193015f55445e740a98be625d2036c01902da01b40548099001902a699980a92b0e0b1ca2e40a9858e1f9204cc121179d024e03a804e812301540b68c2280ab05bc048805500162a5c66287b516c6003cb108cc2812301540058a97160a33141288097012202cc7bc4091800a01e408d95ef0f121dcc162825480f3003403c810480ab002c013805519862a5c9718b04802f005c01a405580460014114925d0b220c7c394800b03ba02440588025018a0dacb3f864526864c646c984d52a2603d418f896b04c10096ab480a904521d74012862d0d0a571c03c80548123008c013800b0675023634294548117094c49f8bef17e208245f0408784a603ac05d94f50b662a82042d51f0eea1f5417b408199f253b203fc005086602ec43f84150a6a0f9449c406fab0e024a00bc01f06fa01bc9bd8016806b00d4214401f800a007a03dc0190156136a035c11500d501e603e800680db136c00c406b821204b202bc057070901a6058808a80cb156c1064063862a0ca201cc1150e1100ce019803880c3008c14f405f804603a202ec17f11410166285808680af02ec29c4055801606ca001c003152101360118ca28097008c581403d80462faa01dc02316c100de0118a94805b008c65f402b804632f2007cd7b04bd002e164800502da00ac007812d25b6002c16295ed000a0b14145817f012a0bec3f2846f11fa1b12005c00500560a2c005800f025a00b4215400f800a00ac1458007001e0c2c1d880ee801f001400382c5005652a40858123001d00b610d889f05c900aeb1a800500aa1c6c01b804d06fa10fc162806902da20b401d888f2b0e04b4498814d0dc60d04015802d007a1c9c05d821e807b208c49b86210d2d00b600280550e3600dc026803b025a1b8c03492d1018e208c41682c506fa223cac3802d0e3a09bca2e8299070d00ae002804d006e00ec162816d0682015438d806925a2031c016809901c200aa01dc00500aa1c6c01b882d005a1c7402682c500d205b41be888f12460df437a92d11262215406380c901c2252404c8f3b1e5e3cfc9a08f38806f012c016c0550e361c74026816d0226572c14284f90362073403c821b007605b401b802d007901562e8804d82da0134ae5920d000d013600395ed0fc900ee0b694a900d500de01b810a805740d40a2912c803f0b140034005830e0014057868b0006042c00f8501011a2a445f3831b02d2)) (q (ReplayFast.packedGroup 6 0x442478002802700040b7800d000a0c3417c82532372138c3ea885300262bf42a4812117c9004e000849b00261cbc08a8351002e4ccc08681e7015e069200bc351022a574c22f88f30d161794942400d801a05bc003800d006e005c0628a61017a207200bc00d000a1cbc00380171536009401840178002001c00b800d82da0004006814b000a00bc18682f9058237dc44a8e8b022e01343e987d505aa1fd4028805d0792006c00c810d2656502c00a82e5026a023c27383de80370004017800505820be474587d32326008a006c16d0026003400d815b184d006e0008005064a0c34160801f115a2f142d981170fa6004463b82d518d50046000807d09350036394800d00321d84190950300210056000830d178a31ac5f091d702421a2c2ca401183b20064002872f00f6136c0c88da5013e35a4052845b0036569c0e5400d8002004c0b68005018a003415c8011118e2d145e7824b024207543c287890f0e214c3b387c509360054055950d022a03e424c8ba7022e01cc31e803f02a900560008135182e17bc98384e70cc61cc416782da8023004c15c800d000a007c45685b3022e1f4c8c98011068207545f040118002004c15c800d018a1cbca8680a300220af424d8433019601ac1b782ec8023000417c872f03aa0a5c05a810d1711003e24c8002801b0c3418b8b44800b0004006802d002a30941608d2d0fa6464c002893703aa2fba002c001001a003c6638015184a00b40038a99058234b43e98005160e07643b0832117de095c5db400f8002011c006c005000e00440068089153600dc52b87b5001e2982008c011009d007e00082c104a60202008c00102de004411e801f16120b9c566401f800208f400c86d7015a000417384a317c9004600080110a1a007c01780b900760b04410401f80021ed45a282c11a5a1f4c16a84a316b50046062816f003e004456d83cd1559007e01780510076089401e4011800200443008c2712660b0469687d32326059400082c11af604d409e870280231c9c05d8d7b00fe0b4ca5286030c2a030c05388bd01924c5c0084005802a007c000804f000a126a00ec8250001001603e8013000a001c53e814b0e4e02ec0f28021003a0112010ce6b294a1594013401d886618f2002c001049a211c3e987d92326217c3b98039003a0014010850d012657bca3184cb087610e408d86cd090a0db41b78029029e026c1ea4029822a024430980a100d1008600e803900fa211c3ec8773049a00a404d802101c6014411e80b880530f5400040218002211c3ec87670ee61f543fa87a9049a0bd42f9809b054607e41f0830706a6169401080e70052075c2d0863110661f8c3c88033069a093c0c64005849a079400380411536001405980671ef101060008007049a0bd4286806314f1007620780bb003900e60b78039022a01da01cc4330e4e02ec0f2814b008a105463d80278bb2018200fc001002a07940038c25153200b417a8253125e03ac0a587d30faa1fd4a798117003e009c16a8433198e255c1e48039000a017c63a8bef01360f8c25788d6807f004cab387db2ba900e62198135006b0d44ab395d501aa4ccc04c81a4804f0bbc00040158002001c006801501122a6c00bc2e714f100560b68a98801b05b40138a98800f05440068017000e2c1c04b801f01a202cc00a401f89360002003c001000e003401a804b1a72007c01540358002003400392e32c162bc400fc0390935005e003800d00020744353829b0e4e05fc0a880170166019c09a80b71ac63e742a9809d008a12642198c6c800f00040068151000e02cc0338015017600742518040802b017c02a8fa0800f000400680b1000e007c01a8def002a045424c83c2806b000494d8b06803f013457e92e3194d0056000877d0f021dcc42e8015060a50ac026881715f900560168035160d001e43c8027003e001c08d80150ef2464caf7841d1951005600680152bde1e243b9841d009a2bf401ac0710836025c12880e6803f000443c8027001a04541438035093203fc00f828915fd00d60008ca91562328200fc00100b21de48c9926709322f9a00ac5b5195100369a68151001a0f440068017002a014463b8c270536003c2f2801e802b00041738015007e00d401e85db166d00d600080c505ce3fe405e8b36802b0004173800d001e2f3a006c001002e00d4006801500865884023c2e717dd010e0288cc72c1631da00ac043005a00546634043808600ac01d875900a1010eb05801518ed003600b803502a200c40064035805e305cb058c24801b005c0a880cf02de08a40cb859100da00d4090800d1262081a01acbe1007a582c5f74031832e08a4ab480cd12b6596c046862c804702e40ea803c803f0c8c5b340158f6a0052002c01301a20012004c01300020344004802308360f6a00bc00101a2126a00ac00116ca2ac494d8b5d04e22d6a009c6f5000100460378056801701540548fa080130454002400180120c94000816e800b008c00b400180260004004800b04a6001413b823d100e0dac7ee4005802600440008d7b000a005408d8078802b000400580090a1a076c5824013801200040058cc300262c142a4812117d9004e004800b04a600040088bed0bd201ec1b54011800231cc004800b04a600040428a9700120c3400585b30002330c004830d0026) (q (ReplayFast.packedGroup 3 0xc0038005000205b40414005800e0034001816d14ae0944002851700162a6c0cb862710720024542400b80020014003800d000605b452b85f10a2e1cbc558800b0216214424d873f0e662194542400b8002217c8c98ab12bde3864085811b0d9a08da001c00d000a000c025802f270200740158011022d000e000816f001a001400185f700160c3417c82530b66352ca7982c118da00545d1400b82de000c09a800d000a1cbc56d8c1704a21cfc04d88610016214442c82d702ba464c3b987f701ce190403984b32a8a08ca001c00102de0034002872f0006003c21980350935003e0008007001d000e00980071836) (ReplayFast.packedGroup 0 0x7000600040b680368003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34226 : (runProg 6 (evenMask 217) (s34226,get4 s34226 0) p34226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h44 h64 h72 h76 h79 h80 h84 h88 h91 h94 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s34226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,Z7177,(R u1 Z3 1)⟩,⟨Z1140,Z4660,Z1140,Z1140⟩,⟨Z1969,(R Z5698 u91 91),Z1969,Z1969⟩,⟨Z2768,Z6428,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z4152,(R (R Z7396 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1348,(R (R Z5149 u39 39) u103 103),Z1348,Z1348⟩,⟨(R Z2237 u108 108),Z5801,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2928 113),Z6616,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4420,(R Z7663 u88 88),(R u12 Z475 12)⟩,⟨(R u29 Z1508 29),(R (R Z5483 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z5868,Z2382,Z2382⟩,⟨(R u44 Z3066 44),Z6829,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4550,(R (R Z7850 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,Z5582,Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z6136,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3458,Z6993,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3771,Z7238,(R u65 Z32 65)⟩,⟨Z1169,Z4691,Z1169,Z1169⟩,⟨Z2067,(R (R Z5728 u39 39) u103 103),Z2067,Z2067⟩,⟨Z2784,(R Z6470 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z282,Z4182,Z7522,Z282⟩,⟨Z1381,Z5190,Z1381,Z1381⟩,⟨(R u44 (R u12 Z2257 12) 44),(R (R Z5817 u39 39) u103 103),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2973,Z6696,Z2973,Z2973⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4452,Z7703,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1594 93),Z5502,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z6010,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6862 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z953,Z4582,Z953,Z953⟩,⟨(R u44 Z1835 44),Z5616,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2633,(R Z6188 u88 88),Z2633,Z2633⟩,⟨Z3503,(R (R Z7030 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,Z7311,(R u65 Z67 65)⟩,⟨Z1203,Z4722,Z1203,Z1203⟩,⟨Z2136,(R (R Z5761 u39 39) u103 103),Z2136,Z2136⟩,⟨(R Z2834 u103 103),Z6520,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4346,(R Z7567 u88 88),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u12 Z1432 12),Z5436,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2317 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2993,Z6731,Z2993,Z2993⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4482 u39 39) u91 91) u103 103),(R (R Z7758 u64 64) u128 128),(R u12 Z579 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5530 u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6054 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3209 u94 94),Z6896,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u84 Z1030 84),Z4612,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1867,Z5643,Z1867,Z1867⟩,⟨Z2666,Z6252,Z2666,Z2666⟩,⟨Z3572,Z7082,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,Z7351,(R u65 Z116 65)⟩,⟨(R Z1304 u91 91),(R (R Z5107 u39 39) u103 103),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2187,Z5780,Z2187,Z2187⟩,⟨(R Z2864 u64 64),(R (R Z6568 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4388,(R Z7634 u88 88),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1491 93),Z5460,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z5851,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3031,(R (R Z6763 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R u80 Z712 80),Z4518,(R (R Z7796 u64 64) u128 128),(R u80 Z712 80)⟩,⟨Z1763,(R (R Z5562 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6096,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3327,Z6946,Z3327,Z3327⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4635 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1947,(R (R (R Z5672 u39 39) u91 91) u103 103),Z1947,Z1947⟩,⟨(R u113 Z2726 113),(R Z6356 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3632,Z7120,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R Z7203 u88 88),(R u65 Z20 65)⟩,⟨(R Z1146 u94 94),Z4666,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1974,(R Z5702 u91 91),Z1974,Z1974⟩,⟨Z2772,Z6436,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4159 u39 39) u103 103),Z7498,(R u65 Z233 65)⟩,⟨(R Z1355 u94 94),Z5159,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2241,Z5805,Z2241,Z2241⟩,⟨Z2942,(R (R Z6628 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z502,Z4430,(R (R (R Z7677 u64 64) u88 88) u128 128),Z502⟩,⟨(R u29 Z1554 29),(R (R Z5487 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z5956,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3074 u64 64),Z6839,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4558 u39 39) u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u44 Z1823 44),(R (R (R Z5590 u39 39) u91 91) u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2602 113),Z6150,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3464,Z7001,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R (R Z7256 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1187,Z4700,Z1187,Z1187⟩,⟨(R (R Z2078 u72 72) u103 103),Z5734,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2789,(R Z6478 u88 88),Z2789,Z2789⟩⟩,⟨⟨Z292,Z4187,Z7529,Z292⟩,⟨Z1385,Z5421,Z1385,Z1385⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z5822 u39 39) u103 103),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2979,(R (R Z6706 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z4458,(R (R Z7722 u64 64) u128 128),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R Z1628 u64 64),(R Z5509 u91 91),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6877 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z959 u20 20),Z4587,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1845,Z5624,Z1845,Z1845⟩,⟨Z2649,Z6200,Z2649,Z2649⟩,⟨Z3528,(R Z7041 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,Z7322,(R u65 Z71 65)⟩,⟨Z1210,Z4727,Z1210,Z1210⟩,⟨(R u44 Z2152 44),(R (R Z5765 u39 39) u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2838 u103 103),Z6534,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4358,Z7578,(R (R Z352 u79 79) u103 103)⟩,⟨(R u84 Z1457 84),(R Z5444 u91 91),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2321 109),Z5838,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2997,Z6737,Z2997,Z2997⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4491 u91 91),(R (R Z7767 u64 64) u128 128),(R (R u12 Z586 12) u16 16)⟩,⟨Z1733,Z5538,Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z6064,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3237,(R Z6905 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4618,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1871,Z5647,Z1871,Z1871⟩,⟨(R u84 Z2670 84),Z6260,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3589,Z7093,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7364,(R u65 Z126 65)⟩,⟨Z1322,Z5112,Z1322,Z1322⟩,⟨(R u44 Z2198 44),Z5785,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2872,Z6580,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4392 u39 39) u103 103),(R Z7641 u88 88),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z5464,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z5856,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3046,Z6774,Z3046,Z3046⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4523 u39 39) u103 103),(R (R Z7811 u64 64) u128 128),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1789,Z5567,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6106,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3337,Z6961,Z3337,Z3337⟩⟩,⟨⟨Z1098,(R (R Z4639 u39 39) u103 103),Z1098,Z1098⟩,⟨Z1951,(R (R (R Z5682 u39 39) u91 91) u103 103),Z1951,Z1951⟩,⟨Z2742,Z6384,Z2742,Z2742⟩,⟨Z3641,Z7131,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R (R Z7226 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1151,Z4672,Z1151,Z1151⟩,⟨(R u8 Z2043 8),(R Z5707 u91 91),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2776,(R Z6450 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z250 8),Z4164,(R Z7502 u88 88),(R u8 Z250 8)⟩,⟨Z1362,(R (R Z5166 u39 39) u103 103),Z1362,Z1362⟩,⟨(R u44 Z2247 44),Z5809,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2958,Z6668,Z2958,Z2958⟩⟩,⟨⟨(R Z507 u76 76),Z4436,(R (R (R Z7686 u64 64) u88 88) u128 128),(R Z507 u76 76)⟩,⟨(R u29 Z1564 29),Z5493,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z5974,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3093,(R (R Z6847 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u84 Z920 84),Z4564,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u44 Z1827 44),Z5601,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2612 113),Z6164,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3489,Z7007,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,Z7278,(R u1 Z43 1)⟩,⟨Z1193,Z4707,Z1193,Z1193⟩,⟨(R Z2082 u72 72),Z5747,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2813 u39 39),(R Z6488 u88 88),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z296 u72 72),Z4326,Z7536,(R Z296 u72 72)⟩,⟨(R u12 Z1416 12),Z5426,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2299 45),(R (R Z5826 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2985,Z6714,Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z4466,Z7733,(R (R (R Z563 u76 76) u79 79) u91 91)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5518,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6035,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3179 u64 64),Z6885,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z988 u91 91),Z4594,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1851,(R (R Z5628 u39 39) u103 103),Z1851,Z1851⟩,⟨(R Z2653 u20 20),Z6228,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3538,Z7054,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R Z7335 u88 88),(R u1 Z92 1)⟩,⟨(R u8 Z1217 8),Z4732,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2172,Z5769,Z2172,Z2172⟩,⟨Z2843,Z6550,Z2843,Z2843⟩⟩,⟨⟨(R u8 Z359 8),Z4367,Z7597,(R u8 Z359 8)⟩,⟨(R u29 Z1470 29),(R Z5449 u91 91),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z5843,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3005,Z6743,Z3005,Z3005⟩⟩,⟨⟨Z671,(R Z4500 u91 91),Z7774,Z671⟩,⟨Z1749,Z5544,Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z6072,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3260 u128 128),Z6918,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z4623 u39 39) u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1920 u103 103),(R Z5657 u91 91),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2674 84),Z6278,(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3613,(R Z7107 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,Z7375,(R u65 Z130 65)⟩,⟨Z1331,(R (R Z5119 u39 39) u103 103),Z1331,Z1331⟩,⟨Z2229,(R (R Z5792 u39 39) u103 103),Z2229,Z2229⟩,⟨(R Z2889 u88 88),Z6588,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4404,(R (R (R Z7651 u64 64) u88 88) u128 128),(R u65 Z446 65)⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z5473 u39 39) u103 103),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2358 109),Z5860,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3050 u91 91),Z6801,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4531,Z7834,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨Z1801,Z5574,Z1801,Z1801⟩,⟨Z2574,Z6120,Z2574,Z2574⟩,⟨Z3393,(R (R Z6970 u64 64) u128 128),Z3393,Z3393⟩⟩,⟨⟨Z1114,(R (R Z4644 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1957,(R (R (R Z5686 u39 39) u91 91) u103 103),Z1957,Z1957⟩,⟨Z2749,(R Z6404 u88 88),Z2749,Z2749⟩,⟨Z3651,Z7143,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7232 u88 88),(R u65 Z28 65)⟩,⟨Z1157,Z4683,Z1157,Z1157⟩,⟨(R u8 Z2048 8),Z5718,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2780,(R Z6458 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u8 Z262 8),Z4176,(R Z7510 u88 88),(R u8 Z262 8)⟩,⟨Z1374,(R (R Z5170 u39 39) u103 103),Z1374,Z1374⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5813,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2964,Z6680,Z2964,Z2964⟩⟩,⟨⟨(R Z511 u76 76),Z4442,Z7691,(R Z511 u76 76)⟩,⟨(R u29 Z1568 29),Z5498,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5990,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3102 u108 108),Z6853,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u84 Z924 84),Z4576,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1831,Z5610,Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z6172,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3496,Z7012,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R (R Z7292 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R Z1197 u88 88),Z4714,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),Z5754,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2820,Z6500,Z2820,Z2820⟩⟩,⟨⟨Z300,(R (R Z4338 u39 39) u103 103),(R (R Z7556 u64 64) u128 128),Z300⟩,⟨(R u12 Z1423 12),Z5432,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2313 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2989,Z6721,Z2989,Z2989⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4474 u91 91),Z7742,(R u44 (R u12 Z569 12) 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5526 u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6046,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3183,Z6891,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z1023 84),Z4607,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1860,Z5637,Z1860,Z1860⟩,⟨(R u84 Z2661 84),Z6244,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3547,Z7059,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,Z7343,(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z5096,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u108 108),Z5773,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2852,Z6560,Z2852,Z2852⟩⟩,⟨⟨(R u8 Z366 8),(R Z4376 u91 91),Z7618,(R u8 Z366 8)⟩,⟨(R u29 Z1477 29),Z5455,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z5847,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3023,(R Z6752 u88 88),Z3023,Z3023⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4507 u91 91),Z7788,(R (R Z695 u13 13) u16 16)⟩,⟨Z1759,(R (R Z5551 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u49 Z2531 49),Z6084,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3318,Z6924,Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4628 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R Z5666 u91 91),Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z6288,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3617,(R Z7112 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4143 u91 91),(R (R Z7387 u64 64) u128 128),(R u84 Z183 84)⟩,⟨Z1337,(R (R (R Z5130 u39 39) u91 91) u103 103),Z1337,Z1337⟩,⟨Z2233,Z5796,Z2233,Z2233⟩,⟨Z2893,(R (R Z6600 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z459,Z4412,(R Z7658 u88 88),Z459⟩,⟨(R u29 Z1504 29),Z5478,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2362 109),Z5864,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u44 Z3055 44),(R Z6818 u88 88),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4543,(R (R Z7842 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1814 u103 103),Z5578,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),Z6128,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3451,(R (R (R Z6981 u64 64) u88 88) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z1119,Z4650,Z1119,Z1119⟩,⟨Z1963,(R Z5694 u91 91),Z1963,Z1963⟩,⟨Z2757,Z6414,Z2757,Z2757⟩,⟨Z3677,(R (R Z7169 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3729,Z7180,(R u1 Z11 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4662,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1971,(R Z5699 u91 91),Z1971,Z1971⟩,⟨Z2769,Z6430,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z4155,(R (R Z7397 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1349,Z5150,Z1349,Z1349⟩,⟨(R Z2238 u108 108),Z5802,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2933 113),Z6620,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,(R Z4422 u91 91),(R Z7665 u88 88),Z478⟩,⟨(R u29 Z1509 29),(R (R Z5484 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z5870,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3067,Z6831,Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4551,(R (R Z7852 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1820 44),Z5585,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2589 49),Z6138,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3460,Z6995,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,Z7242,(R u65 Z34 65)⟩,⟨Z1170,Z4694,Z1170,Z1170⟩,⟨Z2068,(R (R Z5729 u39 39) u103 103),Z2068,Z2068⟩,⟨Z2785,(R Z6472 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z283,Z4183,Z7525,Z283⟩,⟨Z1382,Z5191,Z1382,Z1382⟩,⟨(R u44 (R u12 Z2258 12) 44),(R (R Z5819 u39 39) u103 103),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2975,(R (R Z6698 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4454,(R (R Z7704 u64 64) u128 128),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1604 u79 79) u91 91),Z5503,(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨(R u49 Z2492 49),Z6012,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6869,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z954,Z4583,Z954,Z954⟩,⟨(R u44 Z1836 44),(R (R Z5617 u39 39) u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2634,Z6190,Z2634,Z2634⟩,⟨Z3505,(R (R Z7033 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7318,(R u65 Z68 65)⟩,⟨(R u8 Z1204 8),Z4723,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2147 44),(R (R Z5762 u39 39) u103 103),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2835,Z6528,Z2835,Z2835⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4350,(R Z7569 u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨(R u84 Z1450 84),Z5437,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2318 109),(R (R Z5835 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2994,Z6732,Z2994,Z2994⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R (R Z4483 u39 39) u91 91) u103 103),Z7760,(R u44 (R u12 Z580 12) 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5531 u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6056 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3211,(R (R Z6900 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1031 84),Z4614,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1868 u108 108),Z5644,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u84 Z2667 84),Z6254,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3574,(R Z7083 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R (R Z7352 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1307,Z5109,Z1307,Z1307⟩,⟨(R Z2188 u108 108),Z5781,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2866 u64 64),Z6570,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4389 u39 39) u103 103),(R Z7635 u88 88),(R (R u8 Z377 8) u16 16)⟩,⟨(R u93 Z1492 93),Z5461,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),Z5852,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3033,(R Z6767 u88 88),Z3033,Z3033⟩⟩,⟨⟨(R Z722 u94 94),Z4519,Z7803,(R Z722 u94 94)⟩,⟨Z1765,(R (R Z5563 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3328,Z6950,Z3328,Z3328⟩⟩,⟨⟨Z1091,(R (R Z4636 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1948,(R Z5675 u91 91),Z1948,Z1948⟩,⟨Z2731,Z6362,Z2731,Z2731⟩,⟨Z3633,Z7124,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z7206,(R u65 Z21 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4668,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1975,(R Z5704 u91 91),Z1975,Z1975⟩,⟨Z2773,Z6440,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4160 u39 39) u103 103),Z7499,(R u65 Z239 65)⟩,⟨(R Z1356 u94 94),Z5162,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u44 Z2243 44),Z5806,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2946,Z6654,Z2946,Z2946⟩⟩,⟨⟨Z503,Z4431,(R Z7678 u88 88),Z503⟩,⟨(R u29 Z1555 29),Z5489,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5958,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3080,Z6840,Z3080,Z3080⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4559 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1824,(R Z5593 u91 91),Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z6154,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,Z7003,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3797,Z7257,(R u1 Z39 1)⟩,⟨Z1190,Z4702,Z1190,Z1190⟩,⟨(R (R Z2079 u72 72) u103 103),Z5737,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2796,(R Z6480 u88 88),Z2796,Z2796⟩⟩,⟨⟨Z293,Z4314,(R (R Z7530 u64 64) u128 128),Z293⟩,⟨Z1386,Z5422,Z1386,Z1386⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z5823 u39 39) u103 103),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2982,(R (R Z6708 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4460,(R (R Z7726 u64 64) u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5511,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6030,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6882 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),Z4588,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1847,(R (R Z5625 u39 39) u103 103),Z1847,Z1847⟩,⟨(R Z2650 u20 20),Z6202,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3530,Z7045,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R (R Z7331 u64 64) u128 128),Z88⟩,⟨(R u8 Z1211 8),Z4728,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2156,(R (R Z5766 u39 39) u103 103),Z2156,Z2156⟩,⟨(R Z2839 u103 103),Z6536,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u8 Z354 8),Z4360,(R (R Z7587 u64 64) u128 128),(R u8 Z354 8)⟩,⟨(R (R Z1462 u76 76) u91 91),(R Z5445 u91 91),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u109 Z2322 109),Z5839,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2998,Z6738,Z2998,Z2998⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4494 u91 91),Z7770,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1735,Z5539,Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z6066,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3254,Z6908,Z3254,Z3254⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4619,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 Z1905 109),Z5650,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2671,Z6264,Z2671,Z2671⟩,⟨Z3591,(R (R Z7094 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R (R Z7369 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1327,Z5114,Z1327,Z1327⟩,⟨(R u44 Z2199 44),(R (R Z5789 u39 39) u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2878,Z6582,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),Z4394,(R (R (R Z7642 u64 64) u88 88) u128 128),(R u65 Z434 65)⟩,⟨(R u93 Z1496 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z5857,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3047 u91 91),(R (R Z6778 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z4524 u39 39) u103 103),(R (R Z7814 u64 64) u128 128),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R Z1791 u39 39),Z5569,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2556 113),Z6108,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3339,Z6962,Z3339,Z3339⟩⟩,⟨⟨Z1107,(R (R Z4640 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1953,(R (R (R Z5683 u39 39) u91 91) u103 103),Z1953,Z1953⟩,⟨Z2743,Z6386,Z2743,Z2743⟩,⟨Z3642,(R (R Z7136 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R Z7227 u88 88),(R u65 Z25 65)⟩,⟨Z1152,Z4679,Z1152,Z1152⟩,⟨Z2044,(R (R Z5709 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2777,(R Z6452 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z258 8),Z4167,(R Z7503 u88 88),(R u8 Z258 8)⟩,⟨Z1368,(R (R Z5167 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u44 Z2248 44),Z5810,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2959,(R (R Z6670 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4437 u39 39) u103 103),(R (R (R Z7687 u64 64) u88 88) u128 128),(R Z508 u76 76)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5494,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2420 109),Z5978,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6848,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z921 84),Z4566,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1828,Z5605,Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3491,(R (R Z7008 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R (R Z7282 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1194,Z4710,Z1194,Z1194⟩,⟨(R u109 Z2110 109),Z5748,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2815,(R (R (R Z6490 u64 64) u88 88) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z297 u72 72),Z4332,Z7537,(R Z297 u72 72)⟩,⟨Z1417,Z5427,Z1417,Z1417⟩,⟨(R u45 Z2303 45),(R (R Z5827 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2986,Z6715,Z2986,Z2986⟩⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4467,Z7735,(R (R Z564 u79 79) u91 91)⟩,⟨(R u80 Z1638 80),Z5519,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2511 113),Z6036,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3180 u64 64),Z6887,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z1017 84),Z4595,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1854,(R (R Z5629 u39 39) u103 103),Z1854,Z1854⟩,⟨(R Z2654 u20 20),(R (R Z6231 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3540,Z7055,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R Z7340 u88 88),(R u1 Z99 1)⟩,⟨(R u8 Z1221 8),(R Z5090 u91 91),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2179,Z5770,Z2179,Z2179⟩,⟨Z2844,Z6552,Z2844,Z2844⟩⟩,⟨⟨(R u8 Z360 8),Z4368,(R (R Z7604 u64 64) u128 128),(R u8 Z360 8)⟩,⟨(R u29 Z1472 29),(R Z5451 u91 91),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),Z5844,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3006,Z6745,Z3006,Z3006⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4502 u91 91),(R (R Z7775 u64 64) u128 128),(R (R Z692 u13 13) u16 16)⟩,⟨Z1750,Z5546,Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z6078,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3261 u128 128),(R Z6920 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1042,(R (R Z4624 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1924,(R Z5660 u91 91),Z1924,Z1924⟩,⟨Z2675,Z6280,Z2675,Z2675⟩,⟨Z3614,(R Z7108 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z4134,(R (R Z7376 u64 64) u128 128),Z141⟩,⟨Z1332,Z5120,Z1332,Z1332⟩,⟨Z2230,(R (R Z5793 u39 39) u103 103),Z2230,Z2230⟩,⟨(R (R Z2890 u88 88) u128 128),Z6592,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4406,(R Z7652 u88 88),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),Z5474,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z5861,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3051 u91 91),(R (R Z6805 u64 64) u128 128),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4538,(R (R Z7836 u64 64) u128 128),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1811,Z5575,Z1811,Z1811⟩,⟨Z2575,(R Z6122 u88 88),Z2575,Z2575⟩,⟨Z3395,(R Z6971 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z1116,(R (R Z4646 u39 39) u103 103),Z1116,Z1116⟩,⟨Z1960,(R Z5688 u91 91),Z1960,Z1960⟩,⟨Z2750,Z6408,Z2750,Z2750⟩,⟨Z3671,(R (R Z7144 u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R Z7233 u88 88),(R u65 Z29 65)⟩,⟨Z1158,Z4684,Z1158,Z1158⟩,⟨(R u8 Z2049 8),(R (R Z5725 u39 39) u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2781,(R Z6460 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u8 Z263 8),Z4178,(R (R (R Z7511 u64 64) u88 88) u128 128),(R u8 Z263 8)⟩,⟨Z1375,(R (R Z5171 u39 39) u103 103),Z1375,Z1375⟩,⟨(R u44 Z2254 44),Z5814,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2965,(R (R Z6686 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z512,Z4444,Z7692,Z512⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5499,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u80 Z2470 80),Z5994,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z6855 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z927,Z4578,Z927,Z927⟩,⟨(R u44 Z1832 44),Z5611,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2617 113),Z6182,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3498,Z7013,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,Z7307,(R u65 Z64 65)⟩,⟨(R Z1198 u88 88),Z4716,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),Z5755,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2822,Z6504,Z2822,Z2822⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R (R Z4339 u39 39) u103 103),(R (R Z7560 u64 64) u128 128),(R u15 (R u8 Z302 8) 15)⟩,⟨(R u12 Z1425 12),Z5433,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2314 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,Z6722,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z573 12),(R Z4478 u91 91),Z7743,(R u12 Z573 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5527 u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6048,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3206 u94 94) u128 128),Z6892,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u84 Z1024 84),Z4608,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1863,Z5638,Z1863,Z1863⟩,⟨Z2662,(R Z6246 u88 88),Z2662,Z2662⟩,⟨Z3563,Z7060,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,Z7344,(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),Z5099,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),Z5775,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2853,Z6564,Z2853,Z2853⟩⟩,⟨⟨(R u8 Z369 8),Z4378,(R (R Z7622 u64 64) u128 128),(R u8 Z369 8)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5456 u39 39) u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2331 45),Z5848,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3026,Z6756,Z3026,Z3026⟩⟩,⟨⟨(R Z696 u13 13),(R Z4510 u91 91),(R (R Z7790 u64 64) u128 128),(R Z696 u13 13)⟩,⟨Z1760,(R (R Z5559 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2532 49),Z6086,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3319,Z6929,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4631 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R Z5667 u91 91),Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3618,(R Z7116 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4146,(R (R Z7391 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1341,(R Z5133 u91 91),Z1341,Z1341⟩,⟨Z2234,Z5797,Z2234,Z2234⟩,⟨(R u49 Z2895 49),Z6606,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z462 12),Z4414,(R (R (R Z7659 u64 64) u88 88) u128 128),(R u12 Z462 12)⟩,⟨(R u29 Z1505 29),Z5480,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z5865,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u44 Z3060 44),(R Z6820 u88 88),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4544,(R (R Z7845 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,Z5579,Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z6130,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3452,Z6984,Z3452,Z3452⟩⟩,⟨⟨Z1121,Z4651,Z1121,Z1121⟩,⟨Z1966,(R Z5695 u91 91),Z1966,Z1966⟩,⟨Z2762,Z6416,Z2762,Z2762⟩,⟨Z3679,(R (R Z7171 u64 64) u128 128),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7185,(R u1 Z18 1)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4663,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1972,(R Z5700 u91 91),Z1972,Z1972⟩,⟨Z2770,Z6432,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),Z4156,(R Z7489 u88 88),(R u65 Z227 65)⟩,⟨Z1353,(R (R Z5157 u39 39) u103 103),Z1353,Z1353⟩,⟨(R Z2239 u108 108),Z5803,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2934 113),Z6624,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z491,Z4426,(R (R (R Z7666 u64 64) u88 88) u128 128),Z491⟩,⟨(R u29 Z1510 29),(R (R Z5485 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2385 45),Z5872,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u44 Z3068 44),Z6833,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z883,Z4555,Z883,Z883⟩,⟨Z1821,Z5586,Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6146,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3462,Z6996,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3774,(R (R Z7247 u64 64) u128 128),Z35⟩,⟨Z1172,Z4696,Z1172,Z1172⟩,⟨Z2070,(R (R Z5730 u39 39) u103 103),Z2070,Z2070⟩,⟨Z2786,(R Z6474 u88 88),Z2786,Z2786⟩⟩,⟨⟨Z290,Z4184,Z7526,Z290⟩,⟨Z1383,Z5192,Z1383,Z1383⟩,⟨(R u44 Z2259 44),(R (R Z5820 u39 39) u103 103),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2976,(R (R Z6700 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u12 Z522 12),Z4455,Z7706,(R u12 Z522 12)⟩,⟨Z1606,Z5504,Z1606,Z1606⟩,⟨(R u49 Z2496 49),Z6014,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6873 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z957 u20 20),Z4584,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1837,Z5618,Z1837,Z1837⟩,⟨Z2639,Z6194,Z2639,Z2639⟩,⟨Z3506,(R (R Z7035 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3855,(R (R Z7319 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1205,Z4724,Z1205,Z1205⟩,⟨(R u44 Z2150 44),(R (R Z5763 u39 39) u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2836 u103 103),(R (R Z6530 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4354,(R Z7576 u88 88),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1452,Z5438,Z1452,Z1452⟩,⟨(R u109 Z2319 109),(R (R Z5836 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2995,Z6734,Z2995,Z2995⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4486 u91 91),(R (R Z7762 u64 64) u128 128),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5534 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6058,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3234 u64 64),Z6901,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1035 84),Z4615,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1869 u108 108),Z5645,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2668,Z6256,Z2668,Z2668⟩,⟨Z3575,Z7085,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R (R Z7361 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1316,Z5110,Z1316,Z1316⟩,⟨Z2189,Z5782,Z2189,Z2189⟩,⟨Z2867,Z6572,Z2867,Z2867⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4390 u39 39) u103 103),(R Z7637 u88 88),(R (R u8 Z378 8) u16 16)⟩,⟨(R u93 Z1493 93),Z5462,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z5853,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3037,Z6768,Z3037,Z3037⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4520,(R (R Z7807 u64 64) u128 128),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R Z1786 u39 39),(R (R Z5564 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2553 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3333,Z6954,Z3333,Z3333⟩⟩,⟨⟨Z1095,(R (R Z4637 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1949,(R (R (R Z5680 u39 39) u91 91) u103 103),Z1949,Z1949⟩,⟨Z2734,Z6366,Z2734,Z2734⟩,⟨Z3637,(R (R Z7127 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,Z7212,(R u65 Z22 65)⟩,⟨Z1148,Z4670,Z1148,Z1148⟩,⟨Z1976,(R Z5705 u91 91),Z1976,Z1976⟩,⟨Z2774,Z6444,Z2774,Z2774⟩⟩,⟨⟨Z244,Z4162,(R (R Z7500 u64 64) u128 128),Z244⟩,⟨(R Z1358 u94 94),Z5164,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u44 Z2245 44),Z5807,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2950,Z6656,Z2950,Z2950⟩⟩,⟨⟨Z504,Z4434,(R (R (R Z7681 u64 64) u88 88) u128 128),Z504⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5490,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5962,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3082,Z6842,Z3082,Z3082⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4560 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1825,(R Z5595 u91 91),Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z6156,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3467,Z7004,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R (R Z7264 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1191,Z4705,Z1191,Z1191⟩,⟨(R (R Z2080 u72 72) u103 103),Z5740,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2802,(R Z6484 u88 88),Z2802,Z2802⟩⟩,⟨⟨(R Z294 u72 72),Z4318,Z7533,(R Z294 u72 72)⟩,⟨Z1413,(R (R Z5423 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u44 Z2263 44),(R (R Z5824 u39 39) u103 103),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2983,(R (R Z6712 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z4462,(R (R Z7729 u64 64) u128 128),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5513 u39 39) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6032,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6883 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4591 u39 39) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1848,(R (R Z5626 u39 39) u103 103),Z1848,Z1848⟩,⟨(R Z2651 u20 20),Z6210,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3531,Z7049,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R Z7332 u88 88),(R u1 Z89 1)⟩,⟨(R u8 Z1215 8),Z4730,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2170,(R (R Z5767 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2840,Z6538,Z2840,Z2840⟩⟩,⟨⟨(R u8 Z356 8),Z4362,Z7595,(R u8 Z356 8)⟩,⟨(R u29 Z1468 29),(R (R (R Z5446 u39 39) u91 91) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z5840,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,Z6739,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4496 u91 91),Z7771,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1736,Z5541,Z1736,Z1736⟩,⟨(R u49 Z2525 49),Z6068,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3258 u128 128),Z6909,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u84 Z1039 84),Z4620,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1906 109),Z5651,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2672 84),Z6272,(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3595,(R Z7095 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3927 u91 91),Z7371,(R u65 Z128 65)⟩,⟨Z1329,Z5117,Z1329,Z1329⟩,⟨Z2209,(R (R Z5790 u39 39) u103 103),Z2209,Z2209⟩,⟨(R Z2887 u128 128),Z6584,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4396,(R Z7643 u88 88),(R u65 Z440 65)⟩,⟨(R u93 Z1497 93),Z5466,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z5858,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3048 u91 91),Z6796,(R Z3048 u91 91),(R Z3048 u91 91)⟩⟩,⟨⟨(R u80 Z819 80),Z4527,(R (R Z7816 u64 64) u128 128),(R u80 Z819 80)⟩,⟨Z1799,Z5572,Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z6114,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3341,Z6963,Z3341,Z3341⟩⟩,⟨⟨Z1108,(R (R Z4642 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1954,(R (R (R Z5684 u39 39) u91 91) u103 103),Z1954,Z1954⟩,⟨Z2746,(R (R Z6400 u64 64) u128 128),Z2746,Z2746⟩,⟨Z3644,Z7137,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R Z7229 u88 88),(R u65 Z26 65)⟩,⟨Z1154,Z4680,Z1154,Z1154⟩,⟨(R u8 Z2045 8),Z5712,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2778,(R Z6454 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z259 8),Z4174,(R Z7506 u88 88),(R u8 Z259 8)⟩,⟨Z1369,(R (R Z5168 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5811,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2961,(R (R Z6672 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4438 u39 39) u103 103),Z7688,(R Z509 u76 76)⟩,⟨(R u29 Z1566 29),Z5495,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z5982 u88 88),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R Z3100 u128 128),Z6850,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z922 84),Z4567,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u44 Z1829 44),Z5608,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2614 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3493,Z7010,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R (R Z7289 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),Z4711,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),Z5751,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2817,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z298,Z4334,(R (R Z7538 u64 64) u128 128),Z298⟩,⟨(R u12 Z1419 12),Z5428,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2304 45),(R (R Z5828 u39 39) u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2987,(R Z6719 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z567 12),Z4468,Z7736,(R u12 Z567 12)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5522 u91 91),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2512 113),Z6038,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3181 u64 64),(R Z6889 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z1018 84),Z4596,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1856,(R (R Z5630 u39 39) u103 103),Z1856,Z1856⟩,⟨Z2659,(R (R Z6232 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3542,(R Z7056 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R Z7341 u88 88),(R u1 Z100 1)⟩,⟨(R Z1223 u20 20),Z5093,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2180,Z5771,Z2180,Z2180⟩,⟨Z2846,Z6554,Z2846,Z2846⟩⟩,⟨⟨(R u8 Z363 8),Z4370,Z7607,(R u8 Z363 8)⟩,⟨(R u29 Z1473 29),(R Z5453 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),Z5845,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3009,(R (R Z6747 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z4504 u91 91),Z7785,(R (R Z693 u13 13) u16 16)⟩,⟨Z1751,Z5548,Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z6080,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3263,Z6921,Z3263,Z3263⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4626 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,(R Z5662 u91 91),Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z6284,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3615,(R Z7109 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4138,Z7383,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1335,Z5126,Z1335,Z1335⟩,⟨Z2231,(R (R Z5794 u39 39) u103 103),Z2231,Z2231⟩,⟨(R (R Z2891 u88 88) u128 128),Z6596,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4408,(R Z7654 u88 88),(R u65 Z452 65)⟩,⟨(R u29 Z1502 29),Z5475,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z5862,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3052,Z6813,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4540,(R (R Z7839 u64 64) u128 128),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R Z1812 u103 103),Z5576,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),(R Z6124 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3397,(R Z6973 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z1117,(R (R Z4647 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1961,(R Z5689 u91 91),Z1961,Z1961⟩,⟨Z2751,Z6410,Z2751,Z2751⟩,⟨Z3672,(R (R Z7151 u64 64) u128 128),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,(R Z7234 u88 88),(R u65 Z30 65)⟩,⟨Z1160,Z4686,Z1160,Z1160⟩,⟨(R u8 Z2050 8),(R (R Z5726 u39 39) u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2782,(R Z6462 u88 88),Z2782,Z2782⟩⟩,⟨⟨Z267,Z4179,Z7513,Z267⟩,⟨Z1376,Z5174,Z1376,Z1376⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5815,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2967,(R (R Z6688 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4446,(R (R Z7696 u64 64) u128 128),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1581 93),Z5500,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),Z5998,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6857,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z934,Z4579,Z934,Z934⟩,⟨(R u44 Z1833 44),Z5612,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2626,Z6184,Z2626,Z2626⟩,⟨Z3500,(R (R Z7015 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R Z7308 u88 88),(R u65 Z65 65)⟩,⟨(R Z1199 u88 88),Z4719,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),Z5757,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2828,Z6512,Z2828,Z2828⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R (R Z4340 u39 39) u103 103),(R (R Z7563 u64 64) u128 128),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1426,Z5434,Z1426,Z1426⟩,⟨(R u109 Z2315 109),(R (R Z5832 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2991,Z6723,Z2991,Z2991⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4479 u91 91),Z7744,(R u44 (R u12 Z574 12) 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5528 u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6050,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3207 u94 94) u128 128),Z6893,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u84 Z1025 84),Z4610,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1865 u108 108),Z5639,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u84 Z2663 84),(R Z6248 u88 88),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3564,Z7066,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,Z7345,(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),Z5101,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),Z5776,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2856,(R (R Z6566 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u8 Z372 8),Z4384,(R (R Z7629 u64 64) u128 128),(R u8 Z372 8)⟩,⟨(R u93 Z1489 93),Z5457,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z5849,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3028,Z6759,Z3028,Z3028⟩⟩,⟨⟨(R u80 Z708 80),(R Z4512 u91 91),(R (R Z7793 u64 64) u128 128),(R u80 Z708 80)⟩,⟨Z1761,(R (R Z5560 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z6088,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3320,Z6930,Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4632 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1945,(R Z5670 u91 91),Z1945,Z1945⟩,⟨(R u113 Z2719 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3619,(R (R (R Z7117 u64 64) u88 88) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z4148,(R (R Z7394 u64 64) u128 128),Z194⟩,⟨Z1343,(R (R Z5140 u39 39) u103 103),Z1343,Z1343⟩,⟨Z2235,Z5799,Z2235,Z2235⟩,⟨(R u113 Z2921 113),Z6612,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4416,(R Z7661 u88 88),(R u12 Z471 12)⟩,⟨(R u29 Z1506 29),(R (R Z5481 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z5866,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3061,(R Z6821 u88 88),Z3061,Z3061⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4546,(R (R Z7847 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u103 103),Z5580,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),Z6132,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3455,(R (R Z6991 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z1128,Z4656,Z1128,Z1128⟩,⟨Z1967,(R Z5696 u91 91),Z1967,Z1967⟩,⟨Z2763,Z6418,Z2763,Z2763⟩,⟨Z3689,Z7175,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R (R Z7187 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4664,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1973,(R Z5701 u91 91),Z1973,Z1973⟩,⟨Z2771,Z6434,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4158 u39 39) u103 103),Z7492,(R u65 Z232 65)⟩,⟨(R Z1354 u94 94),Z5158,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2240 u108 108),Z5804,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2939 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z492,Z4427,(R Z7676 u88 88),Z492⟩,⟨Z1553,(R (R Z5486 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5954,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R u44 Z3072 44),(R (R Z6838 u64 64) u128 128),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z901,Z4556,Z901,Z901⟩,⟨Z1822,(R Z5587 u91 91),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6148,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3463,(R (R Z7000 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,Z7254,(R u1 Z36 1)⟩,⟨Z1173,Z4698,Z1173,Z1173⟩,⟨Z2073,(R (R Z5731 u39 39) u103 103),Z2073,Z2073⟩,⟨Z2787,(R Z6476 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z291,Z4186,Z7528,Z291⟩,⟨Z1384,Z5420,Z1384,Z1384⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z5821 u39 39) u103 103),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2978,Z6704,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z531 15),Z4456,(R (R Z7711 u64 64) u128 128),(R u15 Z531 15)⟩,⟨(R Z1627 u16 16),Z5507,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),(R (R Z6026 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6875,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z958 u20 20),Z4586,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1838 44),Z5620,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2645,Z6198,Z2645,Z2645⟩,⟨Z3527,Z7039,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3857,(R Z7320 u88 88),(R u65 Z70 65)⟩,⟨(R u8 Z1209 8),Z4726,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 Z2151 44),(R (R Z5764 u39 39) u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2837 u103 103),(R (R Z6532 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4356,(R (R (R Z7577 u64 64) u88 88) u128 128),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u84 Z1454 84),(R Z5443 u91 91),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2320 109),(R (R Z5837 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2996,(R Z6736 u88 88),Z2996,Z2996⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4487 u91 91),(R (R Z7765 u64 64) u128 128),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨Z2522,Z6062,Z2522,Z2522⟩,⟨(R Z3235 u64 64),Z6903,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4616,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1870 u108 108),Z5646,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2669 84),Z6258,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3578,Z7092,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,Z7362,(R u65 Z125 65)⟩,⟨Z1321,Z5111,Z1321,Z1321⟩,⟨(R u44 Z2197 44),Z5784,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2869,Z6578,Z2869,Z2869⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4391 u39 39) u103 103),(R Z7640 u88 88),(R (R u8 Z379 8) u16 16)⟩,⟨(R u93 Z1494 93),Z5463,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),Z5854,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3042,Z6771,Z3042,Z3042⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z4522 u39 39) u103 103),Z7808,(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R Z1788 u39 39),(R (R Z5565 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2554 113),Z6102,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3335,(R (R Z6958 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z1096,(R (R Z4638 u39 39) u103 103),Z1096,Z1096⟩,⟨Z1950,(R (R (R Z5681 u39 39) u91 91) u103 103),Z1950,Z1950⟩,⟨Z2736,Z6382,Z2736,Z2736⟩,⟨Z3639,Z7128,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7214 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1149,Z4671,Z1149,Z1149⟩,⟨Z2030,(R Z5706 u91 91),Z2030,Z2030⟩,⟨Z2775,(R (R Z6448 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z247,Z4163,(R Z7501 u88 88),Z247⟩,⟨(R Z1359 u94 94),(R (R Z5165 u39 39) u103 103),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5808,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2956,Z6660,Z2956,Z2956⟩⟩,⟨⟨(R Z506 u76 76),Z4435,(R (R (R Z7684 u64 64) u88 88) u128 128),(R Z506 u76 76)⟩,⟨(R u29 Z1557 29),Z5491,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z5966,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3087,Z6843,Z3087,Z3087⟩⟩,⟨⟨Z908,Z4563,Z908,Z908⟩,⟨(R u44 Z1826 44),(R (R Z5600 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2605 113),Z6160,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3488,Z7006,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R (R Z7271 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1192,Z4706,Z1192,Z1192⟩,⟨(R (R Z2081 u72 72) u103 103),Z5742,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2810 u39 39),(R Z6486 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4322 u91 91),Z7534,(R Z295 u72 72)⟩,⟨Z1414,Z5425,Z1414,Z1414⟩,⟨(R u45 Z2297 45),(R (R Z5825 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2984,Z6713,Z2984,Z2984⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4464,(R (R Z7731 u64 64) u128 128),(R (R Z562 u76 76) u91 91)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5516,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6034,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3158,Z6884,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4592 u39 39) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1850,(R (R Z5627 u39 39) u103 103),Z1850,Z1850⟩,⟨(R Z2652 u20 20),Z6218,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3536,(R (R Z7052 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R Z7334 u88 88),(R u1 Z91 1)⟩,⟨Z1216,Z4731,Z1216,Z1216⟩,⟨Z2171,Z5768,Z2171,Z2171⟩,⟨Z2841,Z6546,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z357 8),Z4366,(R (R Z7596 u64 64) u128 128),(R u8 Z357 8)⟩,⟨(R u29 Z1469 29),(R Z5448 u91 91),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z5842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3000,Z6740,Z3000,Z3000⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4498 u91 91),Z7773,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1737,(R (R Z5543 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u49 Z2526 49),Z6070,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3259 u128 128),(R (R Z6916 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z4622 u39 39) u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 Z1917 109),(R (R (R Z5655 u39 39) u91 91) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2673 84),Z6276,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3596,(R (R Z7106 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,Z7374,(R u65 Z129 65)⟩,⟨Z1330,Z5118,Z1330,Z1330⟩,⟨Z2215,(R (R Z5791 u39 39) u103 103),Z2215,Z2215⟩,⟨(R (R Z2888 u88 88) u128 128),Z6586,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4402,(R Z7646 u88 88),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),Z5472,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z5859,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3049 u91 91),Z6797,(R Z3049 u91 91),(R Z3049 u91 91)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4530,(R (R Z7817 u64 64) u128 128),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨Z1800,Z5573,Z1800,Z1800⟩,⟨(R u113 Z2558 113),Z6118,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3392,Z6966,Z3392,Z3392⟩⟩,⟨⟨Z1111,(R (R Z4643 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1956,(R (R (R Z5685 u39 39) u91 91) u103 103),Z1956,Z1956⟩,⟨Z2748,(R Z6402 u88 88),Z2748,Z2748⟩,⟨Z3649,Z7139,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7230 u88 88),(R u65 Z27 65)⟩,⟨Z1155,Z4682,Z1155,Z1155⟩,⟨(R u8 Z2046 8),(R (R Z5717 u39 39) u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2779,(R Z6456 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z261 8),Z4175,(R Z7509 u88 88),(R u8 Z261 8)⟩,⟨Z1370,(R (R Z5169 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5812,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2962,Z6676,Z2962,Z2962⟩⟩,⟨⟨Z510,(R (R Z4439 u39 39) u103 103),Z7689,Z510⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5496,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2435,(R Z5984 u88 88),Z2435,Z2435⟩,⟨(R (R Z3101 u108 108) u128 128),Z6851,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z923 84),Z4575,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1830,(R (R Z5609 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z6170,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3495,Z7011,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R (R Z7291 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R Z1196 u88 88),Z4712,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2818,Z6496,Z2818,Z2818⟩⟩,⟨⟨(R Z299 u72 72),Z4336,(R (R Z7545 u64 64) u128 128),(R Z299 u72 72)⟩,⟨Z1420,Z5430,Z1420,Z1420⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5829 u39 39) u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2988,Z6720,Z2988,Z2988⟩⟩,⟨⟨(R u12 Z568 12),(R Z4470 u91 91),(R (R Z7740 u64 64) u128 128),(R u12 Z568 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5524 u39 39) u91 91) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6040,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3182 u64 64),Z6890,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z1019 84),Z4599,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1857,Z5633,Z1857,Z1857⟩,⟨Z2660,Z6242,Z2660,Z2660⟩,⟨Z3545,Z7057,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R (R (R Z7342 u64 64) u88 88) u128 128),(R u1 Z101 1)⟩,⟨Z1254,(R (R Z5094 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2182,Z5772,Z2182,Z2182⟩,⟨Z2847,Z6556,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z365 8),(R Z4374 u91 91),(R (R Z7611 u64 64) u128 128),(R u8 Z365 8)⟩,⟨(R u29 Z1474 29),Z5454,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,Z5846,Z2329,Z2329⟩,⟨Z3018,Z6748,Z3018,Z3018⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4506 u91 91),(R (R Z7786 u64 64) u128 128),(R (R Z694 u13 13) u16 16)⟩,⟨Z1755,Z5550,Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6082,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3317,Z6923,Z3317,Z3317⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4627 u39 39) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1937,(R (R (R Z5664 u39 39) u91 91) u103 103),Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6286,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3616,(R Z7110 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4142 u91 91),Z7386,(R u84 Z177 84)⟩,⟨Z1336,(R Z5129 u91 91),Z1336,Z1336⟩,⟨Z2232,(R (R Z5795 u39 39) u103 103),Z2232,Z2232⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z6598 u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z455,Z4410,(R Z7655 u88 88),Z455⟩,⟨(R u29 Z1503 29),Z5476,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),Z5863,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3054,(R (R Z6817 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z830,Z4542,(R (R Z7841 u64 64) u128 128),Z830⟩,⟨(R Z1813 u103 103),Z5577,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),Z6126,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3434,(R Z6974 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z1118,(R (R Z4648 u39 39) u103 103),Z1118,Z1118⟩,⟨Z1962,(R Z5693 u91 91),Z1962,Z1962⟩,⟨Z2754,Z6412,Z2754,Z2754⟩,⟨Z3675,(R (R Z7162 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3769,(R (R (R Z7237 u64 64) u88 88) u128 128),(R u65 Z31 65)⟩,⟨Z1167,Z4687,Z1167,Z1167⟩,⟨(R Z2051 u39 39),(R (R Z5727 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2783,(R Z6464 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z281,Z4180,(R (R Z7521 u64 64) u128 128),Z281⟩,⟨Z1380,Z5184,Z1380,Z1380⟩,⟨(R u44 Z2256 44),Z5816,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2970,Z6692,Z2970,Z2970⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4450,Z7700,(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1583 93),Z5501,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6006,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6858,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z936,Z4580,Z936,Z936⟩,⟨Z1834,Z5615,Z1834,Z1834⟩,⟨Z2628,(R Z6186 u88 88),Z2628,Z2628⟩,⟨Z3501,(R (R Z7026 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,Z7309,(R u65 Z66 65)⟩,⟨Z1200,Z4720,Z1200,Z1200⟩,⟨Z2133,Z5760,Z2133,Z2133⟩,⟨Z2831,Z6516,Z2831,Z2831⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4342,(R (R Z7565 u64 64) u128 128),(R (R Z347 u72 72) u79 79)⟩,⟨(R u12 Z1429 12),(R (R Z5435 u39 39) u103 103),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2316 109),(R (R Z5833 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2992,(R (R Z6730 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R (R Z4481 u39 39) u91 91) u103 103),(R (R Z7747 u64 64) u128 128),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5529 u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z6052,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3208 u94 94) u128 128),Z6895,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),Z4611,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1866 u108 108),Z5640,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2665,Z6250,Z2665,Z2665⟩,⟨Z3566,(R (R Z7067 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,Z7347,(R u65 Z115 65)⟩,⟨(R u93 Z1299 93),Z5105,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2186 u108 108),Z5777,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2859,(R (R Z6567 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4386,(R Z7633 u88 88),(R (R u8 Z374 8) u16 16)⟩,⟨(R u93 Z1490 93),Z5458,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z5850,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3030,Z6762,Z3030,Z3030⟩⟩,⟨⟨(R u80 Z710 80),Z4515,(R (R Z7795 u64 64) u128 128),(R u80 Z710 80)⟩,⟨Z1762,(R (R Z5561 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6092,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3325,(R (R Z6931 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4634 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,(R Z5671 u91 91),Z1946,Z1946⟩,⟨(R u113 Z2720 113),(R Z6354 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3620,Z7118,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4151,Z7395,(R u1 Z195 1)⟩,⟨Z1347,Z5144,Z1347,Z1347⟩,⟨(R Z2236 u108 108),Z5800,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2927 113),Z6614,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4418,(R Z7662 u88 88),(R u12 Z472 12)⟩,⟨(R u29 Z1507 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z5867,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u44 Z3062 44),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4547,(R (R Z7848 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,Z5581,Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z6134,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3456,Z6992,Z3456,Z3456⟩⟩,⟨⟨Z1131,Z4659,Z1131,Z1131⟩,⟨Z1968,(R Z5697 u91 91),Z1968,Z1968⟩,⟨Z2764,Z6420,Z2764,Z2764⟩,⟨Z3718,(R Z7176 u88 88),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34226 ok34226)
