import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s37582 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 107763145932836) (lf 57349)) (node (lf 101715094462601) (lf 6641512492847125954576) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639465) (lf 7379508364282998194206) (lf 3825639465) (lf 3825639465)) (node (lf 119311374549144) (lf 85222083919892) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 13355901063) (lf 3359055) (lf 134156257230956) (lf 13355901063)) (node (lf 1026919682161262724) (lf 100065222246416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1564855) (lf 963875879145439272) (lf 1564855) (lf 1564855)) (node (lf 843843) (lf 1098987171132375110) (lf 843843) (lf 843843))) (node (node (lf 112710479093893) (lf 79170072240144) (lf 9002902921859335503928) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 7895990173451506008088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 864786791201767470) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638233288) (lf 8707691939896383438856) (lf 15638233288) (lf 15638233288))) (node (node (lf 29139004497941) (lf 810742501865848876) (lf 9003074076237361938520) (lf 29139004497941)) (node (lf 134702591025331) (lf 7379481341585722294300) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750412361) (lf 123158187999296) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781975) (lf 8560027918612425900046) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335431) (lf 3195173) (lf 134151559610406) (lf 1335431)) (node (lf 1286299) (lf 85771570872336) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 8265006123018195828766) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 13288128539) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499207) (lf 3490139) (lf 7305739405685070168100) (lf 110510650499207)) (node (lf 2751782949) (lf 117657408552976) (lf 2751782949) (lf 2751782949)) (node (lf 614467) (lf 1008923970718318632) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 76974940848136) (lf 1990819) (lf 1990819))) (node (node (lf 43433863667727) (lf 85766403588124) (lf 1153049060304551992) (lf 43433863667727)) (node (lf 855780147877691534) (lf 7527136356769936703512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1044953874296258756) (lf 7084369478396991160372) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307900154029) (lf 140746615816200) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 810733705035423876) (lf 918829992434565166) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9002839869819446395028) (lf 7527091322972686172188) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 123159664394326) (lf 16309215443) (lf 16309215443)) (node (lf 1693418338862825528) (lf 108861583835156) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 127556503011396) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 900799095143464976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855787295240175770) (lf 864785690750451752) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338135) (lf 891802896575283236) (lf 6510338135) (lf 6510338135))) (node (node (lf 9597722763) (lf 3457393) (lf 9076843009546522525732) (lf 9597722763)) (node (lf 3825541129) (lf 6715326495137909162008) (lf 3825541129) (lf 3825541129)) (node (lf 8412634141899923931268) (lf 819749695416352812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 101164197019656) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 10940022812) (lf 9002983993249698086980) (lf 1187857)) (node (lf 4362444841) (lf 8265105198911463276568) (lf 4362444841) (lf 4362444841)) (node (lf 59928551661581) (lf 7896107282434980642868) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944145) (lf 134149814779916) (lf 7449944145) (lf 7449944145))) (node (node (lf 118207768879239) (lf 105558351306816) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015777091751) (lf 8265060165114212745244) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415315) (lf 747682759690207244) (lf 135804250415315) (lf 135804250415315)) (node (lf 135255903944894) (lf 101165136543766) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 15972810832) (lf 2617319431)) (node (lf 352291) (lf 7084333429808762830864) (lf 352291) (lf 352291)) (node (lf 12685058205) (lf 819754091852234792) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517712) (lf 891813891691561016) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 9002983976757023670310) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 963853888912687128) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 11543363628) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 8781388844198808289288) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731932296) (lf 94568939094056) (lf 1071975465952673872) (lf 9731932296)) (node (lf 12282388627) (lf 819740897712603164) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 8265042165009354391606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1108019665060905138) (lf 90169483231246) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 13745439023113) (lf 1008918473160097859) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 6420241643651337650206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 882790748645785614) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 747680006884605974) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 90119) (lf 3375389) (lf 127554355527716) (lf 90119)) (node (lf 119307280490633) (lf 684626313432203280) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543129) (lf 7896017198347805163550) (lf 4362543129) (lf 4362543129)) (node (lf 761939) (lf 738675561106538518) (lf 761939) (lf 761939))) (node (node (lf 13745036271623) (lf 3539279) (lf 135255903092846) (lf 13745036271623)) (node (lf 88858040197222780681601030) (lf 864770298527350800) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581121) (lf 13422362664) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 129752774836304) (lf 1925349) (lf 1925349))) (node (node (lf 7526974222789667537028) (lf 878287699444989976) (lf 1071957873766563896) (lf 7526974222789667537028)) (node (lf 3154436111) (lf 7379508360984463310872) (lf 3154436111) (lf 3154436111)) (node (lf 57730333745161) (lf 109962840309806) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 882780299124572168) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321931657363) (lf 918828892922937388) (lf 9003074085033454960744) (lf 86321931657363)) (node (lf 103916265447589) (lf 7895990175650529263644) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436465169) (lf 13422411848) (lf 5436465169) (lf 5436465169)) (node (lf 1112522164304265398) (lf 8560036925811680657422) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597579) (lf 3162407) (lf 108863999754296) (lf 1597579)) (node (lf 1286173) (lf 6641539514444890226704) (lf 1286173) (lf 1286173)) (node (lf 417819) (lf 918821190637289502) (lf 417819) (lf 417819)) (node (lf 1810525) (lf 14496784472) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370117) (lf 3408225) (lf 1153022670682914852) (lf 110511187370117)) (node (lf 3825541159) (lf 6641530511643681980440) (lf 3825541159) (lf 3825541159)) (node (lf 1663171) (lf 783720898397323308) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 6051171642093026263048) (lf 7047258149) (lf 7047258149))) (node (node (lf 96216999387275) (lf 783715955829489692) (lf 1153055657374416952) (lf 96216999387275)) (node (lf 1071961176664227982) (lf 8265006119719660945432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1044953874296258696) (lf 100067638165556) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1067481769849749676) (lf 9003056017858387312648) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447000599) (lf 11677491246) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796967) (lf 8264961085922410414108) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 747682759421771784) (lf 1761367) (lf 1761367)) (node (lf 208914994790492) (lf 129752305074196) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 17181474884) (lf 10000343173)) (node (lf 10551960982613777399830) (lf 963849490866176016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 11543085096) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 1107975678689460260) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624270987) (lf 3277175) (lf 828753596270444582) (lf 13624270987)) (node (lf 1400875) (lf 86871619387416) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 864785691690139692) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 118756383326216) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973577) (lf 1008892084880957468) (lf 1044943972181082182) (lf 1140973577)) (node (lf 532525) (lf 6641539521041959993372) (lf 532525) (lf 532525)) (node (lf 100344827939107644646129676) (lf 7896125296833490157620) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893033) (lf 7231952416195958210572) (lf 893033) (lf 893033))) (node (node (lf 118209782145171) (lf 918844288233209928) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669479) (lf 8265105201110486532124) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 85221547048972) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 127553416003606) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 127557845188696) (lf 4764852231)) (node (lf 1400995) (lf 7895990169053459496976) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 12080021544) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 891820488761327684) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 95117487743115) (lf 878287698908119056) (lf 9003056034351061729318) (lf 95117487743115)) (node (lf 59926403915789) (lf 6715389545532692463640) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 123156845821996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 7231871349203642138632) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570207763) (lf 98966985670696) (lf 1062977062656868432) (lf 5570207763)) (node (lf 1482805) (lf 85767141785628) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 8265105215404137693238) (lf 44535523106831) (lf 44535523106831)) (node (lf 958517) (lf 9530114062) (lf 958517) (lf 958517))) (node (node (lf 48929945346057) (lf 117653516173379) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813353) (lf 7527046288075924013086) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401625) (lf 1044920335231418382) (lf 5973401625) (lf 5973401625)) (node (lf 3326217) (lf 882787995705966614) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 135250937036836) (lf 77978150488493595035746308)) (node (lf 972861642219094152) (lf 5829873768000938803216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719513) (lf 819741998834958366) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765570287955020955674) (lf 85222218137622) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 40134926082057) (lf 3359063) (lf 6789149506826970382372) (lf 40134926082057)) (node (lf 100617059360903) (lf 900799095546380304) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115624304824) (lf 13690830888) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 17181139024) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980976582788) (lf 83568118751256) (lf 8707836081472738623544) (lf 7527046286980976582788)) (node (lf 34637770711055) (lf 7896017195049270280216) (lf 34637770711055) (lf 34637770711055)) (node (lf 110514274869385) (lf 7896125293534955274286) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 9076680864566774104072) (lf 1941613) (lf 1941613))) (node (node (lf 99516339658901) (lf 11543085091) (lf 1153052362329145452) (lf 99516339658901)) (node (lf 134702591025317) (lf 7379508363183486566428) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 8265105225299742343240) (lf 5436448785) (lf 5436448785)) (node (lf 7986815065) (lf 1044913185855504398) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1089541) (lf 3309863) (lf 129754720993336) (lf 1089541)) (node (lf 10478164998020038606868) (lf 711647911196475408) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548459) (lf 963857187447881758) (lf 1548459) (lf 1548459)) (node (lf 761933) (lf 16375513115) (lf 761933) (lf 761933))) (node (node (lf 900799099506311300) (lf 3514795) (lf 7969885242734605287460) (lf 900799099506311300)) (node (lf 57728185999399) (lf 702645109988229144) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 7084360466799689891884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 666607517010395144) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 819740898585133084) (lf 8707755023276515573828) (lf 96217938911371)) (node (lf 3154485265) (lf 918817892102406168) (lf 3154485265) (lf 3154485265)) (node (lf 15772262603) (lf 7527136372163099492404) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 666609716033650700) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 864791188510081078) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 7896071240443822080028) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 85221278613512) (lf 65426915254295) (lf 65426915254295)) (node (lf 1711431637323710524) (lf 7305649324896429572116) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 129755660517446) (lf 11074117765)) (node (lf 122606218043535) (lf 7084324422609508073488) (lf 122606218043535) (lf 122606218043535)) (node (lf 499765) (lf 819750793317302312) (lf 499765) (lf 499765)) (node (lf 15101321375) (lf 91269867634726) (lf 15101321375) (lf 15101321375))) (node (node (lf 15944059559947) (lf 3506553) (lf 7305793449980110340134) (lf 15944059559947)) (node (lf 11745468587) (lf 783709901133512728) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 7527172396562072010796) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 134149546344456) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361882121) (lf 878296495940796446) (lf 140750776565830) (lf 44531361882121)) (node (lf 335889) (lf 7526983236581629083676) (lf 335889) (lf 335889)) (node (lf 130306960629957) (lf 117659824472116) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 8560181039900245147660) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145159) (lf 13422362691) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418967) (lf 819741997224230942) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 1071941932861472780) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 135249997512726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 135254426697816) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 7379508356586416799760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 900819985864507432) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095064) (lf 1062957274601717828) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112711552835723) (lf 107212047712272) (lf 7305793459875714990136) (lf 112711552835723)) (node (lf 103915460010125) (lf 94568200896536) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745223) (lf 98967723868206) (lf 57730333745223) (lf 57730333745223)) (node (lf 860233) (lf 8707610875103090622472) (lf 860233) (lf 860233))) (node (node (lf 14161191059) (lf 112155286634531) (lf 140753058463824) (lf 14161191059)) (node (lf 64325255864341) (lf 6420241642551826022428) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929465414) (lf 8265042170506912530496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 134706416615604) (lf 130851414065166) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 48932092846101) (lf 14362894422) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543159) (lf 7084333437505344225310) (lf 4362543159) (lf 4362543159)) (node (lf 12691792317210438467608) (lf 1107970730014720014) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244301) (lf 1044917583902015510) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 118758396592166) (lf 1335429)) (node (lf 237595) (lf 6641530507245635469328) (lf 237595) (lf 237595)) (node (lf 864792845495992472) (lf 7527136360068471586846) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810587) (lf 11141341222) (lf 1810587) (lf 1810587))) (node (node (lf 79791760605869319544422404) (lf 3539287) (lf 8707610890496253411364) (lf 79791760605869319544422404)) (node (lf 1035927981531652258) (lf 112159850332176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 140750441922744) (lf 117653516173352) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 1108013062084804712) (lf 1990891) (lf 1990891))) (node (node (lf 43433863553039) (lf 13087473688) (lf 8707908139066776682552) (lf 43433863553039)) (node (lf 131403384971431) (lf 819738700300075032) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906181) (lf 1008901980485697582) (lf 128107668906181) (lf 128107668906181)) (node (lf 893005) (lf 1153030365385375752) (lf 893005) (lf 893005))) (node (node (lf 702645114753925252) (lf 819750800632234030) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 134702322458773) (lf 7896017197248293535772) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223377) (lf 117661435084876) (lf 6510223377) (lf 6510223377)) (node (lf 7852597305) (lf 675621313334919188) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 17181376568) (lf 4630585349)) (node (lf 846763051944411276) (lf 783705503087001616) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 8265105202209998159902) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 747687708499165220) (lf 15101304989) (lf 15101304989))) (node (node (lf 1138699) (lf 3342691) (lf 9002983975657512042532) (lf 1138699)) (node (lf 7046766629) (lf 711652306692849688) (lf 7046766629) (lf 7046766629)) (node (lf 112713432342661) (lf 7896017206044386557996) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 7969669054559328321544) (lf 16443580645) (lf 16443580645))) (node (node (lf 783705509597364358) (lf 918820090991370268) (lf 1062957271447371844) (lf 783705509597364358)) (node (lf 385065) (lf 963853888912998424) (lf 385065) (lf 385065)) (node (lf 1679437) (lf 8265006135112823734324) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 9395896332) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87421443301511) (lf 900825483422752832) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407757334) (lf 109961632350236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 698139315498287116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248936127) (lf 9002983966861419020308) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 17181491270) (lf 13221798021)) (node (lf 999903581552459918) (lf 94567664025616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 95662746484776) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 1071947981182058534) (lf 1843297) (lf 1843297))) (node (node (lf 42334217707533) (lf 3375485) (lf 1044926379995037734) (lf 42334217707533)) (node (lf 15772016811) (lf 900803493189976088) (lf 15772016811) (lf 15772016811)) (node (lf 963880284776317062) (lf 918828887218683948) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 6789140484234552836104) (lf 6912794663) (lf 6912794663))) (node (node (lf 79724123619464) (lf 918821190502998046) (lf 9003056051943247773766) (lf 79724123619464)) (node (lf 3691421747) (lf 8264852999531353325596) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472097464516) (lf 105565330604086) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662515) (lf 1153040261258608652) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 112155421147203) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 86866653413406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 10403037198) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3449251) (lf 7305649325995941199894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 134155988795496) (lf 10134610055)) (node (lf 125906229502117) (lf 8264952072126085890064) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 900825483422728232) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652184) (lf 972886381565771846) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 95118293082253) (lf 819744752043212816) (lf 8707746009480191049784) (lf 95118293082253)) (node (lf 846771849111306380) (lf 7084333434206809341976) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729796874309) (lf 819750794927980590) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638249700) (lf 7231952413996934955016) (lf 15638249700) (lf 15638249700))) (node (node (lf 7748434236364146507923) (lf 123158389325864) (lf 140753863868496) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 94568469331996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523156041) (lf 12885540928) (lf 44535523156041) (lf 44535523156041)) (node (lf 13798700558169410289718) (lf 6125057700878335901710) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10330573028832560971784) (lf 5829855753602429288464) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542185) (lf 95668115193886) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622395033) (lf 747682760227078164) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244303) (lf 8707908120375079010326) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3162391) (lf 108862657576996) (lf 90117)) (node (lf 119307280507017) (lf 6715299469142098378768) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825639449) (lf 7527082316872943042590) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627905540248) (lf 1044920335634071572) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13356032135) (lf 3408207) (lf 135255768875116) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 8264961079325340647440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 1008911876090232872) (lf 12819226783) (lf 12819226783)) (node (lf 843811) (lf 1107994370387132486) (lf 843811) (lf 843811))) (node (node (lf 112711552835717) (lf 107212048023568) (lf 972878680488017976) (lf 112711552835717)) (node (lf 1062952877763625100) (lf 8264925054926368129048) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57730333810761) (lf 105564793733166) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 8781478916191355863048) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004465157) (lf 819749701120606252) (lf 9076897081329353392216) (lf 29139004465157)) (node (lf 99517816152213) (lf 7527055294175667142684) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 918844280381472840) (lf 5436465225) (lf 5436465225)) (node (lf 16577781943) (lf 8707601871202370748430) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597575) (lf 3227941) (lf 135251071254566) (lf 1597575)) (node (lf 1302683) (lf 711647908646338576) (lf 1302683) (lf 1302683)) (node (lf 499763) (lf 900806792127774750) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 13288824902) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370119) (lf 3539291) (lf 8560118002699601379364) (lf 110511187370119)) (node (lf 31338833174565) (lf 123154966773776) (lf 31338833174565) (lf 31338833174565)) (node (lf 680003) (lf 6715398563727063498796) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 630578719991365640) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81604190059559036492267526) (lf 107212853018652) (lf 8781713129760258621496) (lf 81604190059559036492267526)) (node (lf 1071961176664260774) (lf 864774696573861912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 972888033719779464) (lf 7379517383576880857140) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307497500845) (lf 8560262102494514708488) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 918829986596020270) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 819740899323330588) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 698134917183275016) (lf 14430134419) (lf 14430134419)) (node (lf 1693418338862694456) (lf 9932767252) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 129755526299716) (lf 4630683653)) (node (lf 1302559) (lf 918813493921382416) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 900814488306286632) (lf 1548349) (lf 1548349)) (node (lf 6510338127) (lf 1044925283906158628) (lf 6510338127) (lf 6510338127))) (node (node (lf 11476770955) (lf 3482023) (lf 1153049058962374692) (lf 11476770955)) (node (lf 7046897705) (lf 7084261376612771282968) (lf 7046897705) (lf 7046897705)) (node (lf 1026930679425286276) (lf 100067101294636) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 107761266884616) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 10469531676) (lf 8707908145663846449220) (lf 9346855575561)) (node (lf 3020234769) (lf 711654505716105244) (lf 3020234769) (lf 3020234769)) (node (lf 100344827939109294114947140) (lf 8265042163909842763828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909417) (lf 135249326424076) (lf 909417) (lf 909417))) (node (node (lf 118209782161559) (lf 12886237248) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 10469621788) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 828747552983023628) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248821441) (lf 108861718052886) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 16375513168) (lf 4764803079)) (node (lf 417827) (lf 7527055287578597376016) (lf 417827) (lf 417827)) (node (lf 12684992669) (lf 864790088797028392) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348696) (lf 101165472284728) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 1153040263003439142) (lf 81000834017446539126980612)) (node (lf 3020201997) (lf 1008889885857480728) (lf 3020201997) (lf 3020201997)) (node (lf 44535120453701) (lf 963864884029276204) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 9002749773083725561864) (lf 16577847527) (lf 16577847527))) (node (node (lf 1204243) (lf 107213926793256) (lf 1098997064119550032) (lf 1204243)) (node (lf 16308953267) (lf 864776894657396764) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472097415308) (lf 918834384776822838) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007157) (lf 91268994875406) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 639043) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 6641602572536254922782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 891797947900542990) (lf 6510288983) (lf 6510288983)) (node (lf 3211529) (lf 8560036930209727168534) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 129753378816036) (lf 155655)) (node (lf 119309428007061) (lf 83572547584016) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825541145) (lf 8264952079822667284510) (lf 3825541145) (lf 3825541145)) (node (lf 761931) (lf 747682760361295894) (lf 761931) (lf 761931))) (node (node (lf 22541666230281) (lf 3178833) (lf 17181818990) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 105562780467216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 963880277192015912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 130852286480464) (lf 1990885) (lf 1990885))) (node (node (lf 7527046280383705464964) (lf 774708756306296856) (lf 1098979471933440056) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 7527082313574408159256) (lf 7449468967) (lf 7449468967)) (node (lf 99135754527527676485877828) (lf 8265042160611307880494) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 7969876220142187741192) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190675) (lf 918828887084392492) (lf 1153051262549065832) (lf 99516071190675)) (node (lf 103916265447573) (lf 8264925057125391384604) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448841) (lf 963880277192065096) (lf 5436448841) (lf 5436448841)) (node (lf 7986913385) (lf 828740402130911246) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1335443) (lf 3211559) (lf 12348686392) (lf 1335443)) (node (lf 33537050976269) (lf 6715326490739862650896) (lf 33537050976269) (lf 33537050976269)) (node (lf 11584834534455200006170) (lf 112160789856286) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321741) (lf 15570526312) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187435657) (lf 3440993) (lf 7305793448880598712356) (lf 110511187435657)) (node (lf 2751782921) (lf 6715317487938654404632) (lf 2751782921) (lf 2751782921)) (node (lf 1728707) (lf 95669054717996) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 6124958618387998687240) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365063) (lf 783712101566103580) (lf 891820483728162884) (lf 87420906365063)) (node (lf 8781505959233624260750) (lf 900803493592891416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044953874296242312) (lf 7896026217641687826484) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 130307833036972) (lf 9076842994153359736840) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 30238650327059) (lf 98961281417251) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638441930791) (lf 7527136358968959959068) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587207) (lf 828747552714588168) (lf 48934106587207) (lf 48934106587207)) (node (lf 208914994790460) (lf 134150351650836) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 13288210502) (lf 11074084997)) (node (lf 10551960982613777399822) (lf 6420241635954756255760) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 532541) (lf 963864884028997672) (lf 532541) (lf 532541)) (node (lf 6375989279) (lf 828753601303609382) (lf 6375989279) (lf 6375989279))) (node (node (lf 13624500363) (lf 3408249) (lf 8560118003799113007142) (lf 13624500363)) (node (lf 3154485291) (lf 7895918115857467949080) (lf 3154485291) (lf 3154485291)) (node (lf 98530627489893313900199942) (lf 105564659515436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041038983332) (lf 127552476479496) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898505) (lf 89620801191966) (lf 1062958370958999622) (lf 44531361898505)) (node (lf 368657) (lf 6715326497336932417564) (lf 368657) (lf 368657)) (node (lf 130305886871749) (lf 12080234548) (lf 130305886871749) (lf 130305886871749)) (node (lf 893009) (lf 828739302619283468) (lf 893009) (lf 893009))) (node (node (lf 100615985488007) (lf 109962102161480) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669463) (lf 774706000279437342) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 972862741059141644) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 129752439291926) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 129756868477016) (lf 2617434119)) (node (lf 1466531) (lf 8264925050528321617936) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 963869282075574312) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 107762542051396) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112709673787531) (lf 711647910458277904) (lf 9076843010646034153510) (lf 112709673787531)) (node (lf 95119232770189) (lf 7084324427007554584600) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852103) (lf 6715425586424339398702) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 747672310303211528) (lf 16577781927) (lf 16577781927))) (node (node (lf 82814444134824463330082835) (lf 98960543219752) (lf 1071984262045827152) (lf 82814444134824463330082835)) (node (lf 64324987412501) (lf 10469310492) (lf 64324987412501) (lf 64324987412501)) (node (lf 52232238784527) (lf 7527172407557188288576) (lf 52232238784527) (lf 52232238784527)) (node (lf 16443654372) (lf 118756785979406) (lf 16443654372) (lf 16443654372))) (node (node (lf 48932092846103) (lf 117660831105102) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655861) (lf 94568603549726) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 1062934733740933134) (lf 6510288969) (lf 6510288969)) (node (lf 3522827) (lf 8560172038198548529174) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 17181212708) (lf 1106053)) (node (lf 972878684850667668) (lf 702640709391581200) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703129) (lf 100066161770526) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 1044920335768289302) (lf 1827037) (lf 1827037))) (node (node (lf 79790579942186610048679940) (lf 3408215) (lf 7305658340891777351716) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 109960827043856) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 963882476215304232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1044953871208480856) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 107212584894488) (lf 9002983986652628320312) (lf 1171471)) (node (lf 61026049777679) (lf 8264952076524132401176) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 8265060175009817395246) (lf 128107668906183) (lf 128107668906183)) (node (lf 893035) (lf 891787498379329544) (lf 893035) (lf 893035))) (node (node (lf 99516071190661) (lf 11544059948) (lf 1153055660998295662) (lf 99516071190661)) (node (lf 134702591025301) (lf 7527082315773431414812) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223433) (lf 13690847308) (lf 6510223433) (lf 6510223433)) (node (lf 7986815033) (lf 1071934784022380558) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 872488965) (lf 3326247) (lf 130854232637496) (lf 872488965)) (node (lf 10478164998020038606860) (lf 86871082516496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548443) (lf 1008893184392675358) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 16509747227) (lf 6241755165) (lf 6241755165))) (node (node (lf 900803497552822404) (lf 3539297) (lf 8560181053094384680996) (lf 900803497552822404)) (node (lf 57727112241161) (lf 85772107743256) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940559313576148996) (lf 7527082324569524437036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564517) (lf 82472499068936) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911367) (lf 878301993364799516) (lf 9002902928456405270596) (lf 96217938911367)) (node (lf 385069) (lf 7896125281440327368728) (lf 385069) (lf 385069)) (node (lf 13758980235) (lf 864790089736650804) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 90169349013516) (lf 7449731119) (lf 7449731119))) (node (node (lf 87421443301523) (lf 100060793061411) (lf 87421443301523) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 8265006121918684200988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 1044920334828765192) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001711) (lf 972858889278717972) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 130855172161606) (lf 13221601413)) (node (lf 855771350710796430) (lf 7379472327789397770256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 864786790262095912) (lf 4094009373) (lf 4094009373)) (node (lf 1827031) (lf 972868789379727398) (lf 1827031) (lf 1827031))) (node (node (lf 42333143932939) (lf 3539321) (lf 8560172046994641551398) (lf 42333143932939)) (node (lf 11611234443) (lf 810731499300388888) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 109962706092076) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 135249057988616) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435957261) (lf 878297595452440606) (lf 8560262136579375169606) (lf 5435957261)) (node (lf 532497) (lf 711654508266242076) (lf 532497) (lf 532497)) (node (lf 121509793800333) (lf 123157382692916) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986913395) (lf 972854491232206860) (lf 7986913395) (lf 7986913395))) (node (node (lf 6715326495144419672198) (lf 13423370312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 864777994169024542) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1098963530625744908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326211) (lf 17181098006) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3375433) (lf 17181638744) (lf 10134560903)) (node (lf 88255274414891845003001860) (lf 7527082309176361648144) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 918834384642424872) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 1071964473856475204) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 86321394720901) (lf 774698305241579536) (lf 882806687403638840) (lf 86321394720901)) (node (lf 130304812884133) (lf 7895981166252251250712) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166964745) (lf 7896017207143898185774) (lf 48933166964745) (lf 48933166964745)) (node (lf 860201) (lf 8781397851398063046664) (lf 860201) (lf 860201))) (node (node (lf 12013723795) (lf 112163272884264) (lf 1071986461069115472) (lf 12013723795)) (node (lf 64324987297813) (lf 6641602571436743295004) (lf 64324987297813) (lf 64324987297813)) (node (lf 100948774286038799349235726) (lf 918839882334961728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443539636) (lf 134149948997646) (lf 16443539636) (lf 16443539636))) (node (node (lf 48932092846089) (lf 15033720928) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772715033) (lf 7379481342685233922078) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709622509769) (lf 140747891392526) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293453) (lf 1062931982679932950) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 127554489745446) (lf 1597573)) (node (lf 253979) (lf 7084252365015470014480) (lf 253979) (lf 253979)) (node (lf 101717040857240) (lf 864777995108745246) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827027) (lf 12349300792) (lf 1827027) (lf 1827027))) (node (node (lf 79791760605869320014209030) (lf 3277145) (lf 8781397866791225835556) (lf 79791760605869320014209030)) (node (lf 1035923583015338118) (lf 8265060158517142978576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 140750441906360) (lf 123151745400872) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 140753058881640) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750411) (lf 711654507528044572) (lf 8781695115361749106744) (lf 25840603750411)) (node (lf 131403384971407) (lf 100065759117336) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502109321) (lf 117659421818926) (lf 119310502109321) (lf 119310502109321)) (node (lf 892973) (lf 972852292208951304) (lf 892973) (lf 892973))) (node (node (lf 810733705035423890) (lf 864786790262095907) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 6936804533563976614036) (lf 8264952078723155656732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 101553310987325458780586000) (lf 123158993305676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852466233) (lf 90169885884436) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1409392645) (lf 3211569) (lf 108864805060676) (lf 1409392645)) (node (lf 990878240020267148) (lf 810727101253877776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 783720896249823272) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 828752501791981604) (lf 14832738461) (lf 14832738461))) (node (node (lf 1006739467) (lf 3285391) (lf 1153040262869221412) (lf 1006739467)) (node (lf 31338833158153) (lf 6346391613663047041048) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907571875973) (lf 8264952087519248678956) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 8559964864919107715080) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206245908618) (lf 918841536836894748) (lf 1098986069003206724) (lf 783713206245908618)) (node (lf 4362461201) (lf 1008889885857792024) (lf 4362461201) (lf 4362461201)) (node (lf 59928820162629) (lf 7527172400960118521908) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976937) (lf 118756651761676) (lf 7449976937) (lf 7449976937))) (node (node (lf 100615985504407) (lf 918839882200645667) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957927) (lf 918820091125661724) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511405016791359471638) (lf 698140415009931276) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577847519) (lf 8707908119275567382548) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1105927) (lf 3547567) (lf 14496235600) (lf 1105927)) (node (lf 8191210140077751713934) (lf 8264916043329066860560) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 11677319208) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 1098969578946330662) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 42333143932933) (lf 3391869) (lf 1107976775717748774) (lf 42333143932933)) (node (lf 15771984011) (lf 918817891967893528) (lf 15771984011) (lf 15771984011)) (node (lf 1035937878814244998) (lf 112161729380396) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 7969732104954111623176) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724123619464) (lf 107212987547678) (lf 1153049061244076102) (lf 79724123619464)) (node (lf 12282405043) (lf 774704900767809564) (lf 12282405043) (lf 12282405043)) (node (lf 990904631520952460) (lf 7896071254737473241142) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 8707908114877520871436) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900678) (lf 112163272900684) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 10603528222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 738675560569667598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3482023) (lf 8560027923010472411158) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 135255500439656) (lf 11208351879)) (node (lf 810742502000967812) (lf 7084369458605781860368) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1581247) (lf 918839882200645672) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 1044943975603830854) (lf 843877) (lf 843877))) (node (node (lf 112710479126669) (lf 900827137522073616) (lf 891813886658396216) (lf 112710479126669)) (node (lf 1062952877763674276) (lf 7527055291976643887128) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535120437257) (lf 100067235512366) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 7305739390291907379208) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1220629) (lf 783720896249823267) (lf 8707908156658962727000) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 6641611578635998052380) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412365) (lf 963875879145553984) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880279) (lf 6789140487533087719438) (lf 16577880279) (lf 16577880279))) (node (node (lf 84122774184073) (lf 684626310882066448) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 7895990176750040891422) (lf 35737953542169) (lf 35737953542169)) (node (lf 123159866687688) (lf 828747553519894548) (lf 123159866687688) (lf 123159866687688)) (node (lf 3490067) (lf 1153051257046138902) (lf 3490067) (lf 3490067)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 11006509092) (lf 155653)) (node (lf 119309428007063) (lf 7379382255796850196496) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953443865) (lf 810734799580200990) (lf 35737953443865) (lf 35737953443865)) (node (lf 123159866572952) (lf 1071941933398343700) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 7305658333200028598407) (lf 3457359) (lf 17181802604) (lf 7305658333200028598407)) (node (lf 1368103) (lf 7379562399781945344016) (lf 1368103) (lf 1368103)) (node (lf 1564847) (lf 918844280247222312) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 118757658394704) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552966797) (lf 9664225296) (lf 1044936275599687736) (lf 112711552966797)) (node (lf 1433647) (lf 6715425574329711493144) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 7896071250339426730030) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 1153022668803866632) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182728842672787832836) (lf 864785697394393132) (lf 1153055659521900632) (lf 10182728842672787832836)) (node (lf 134702322573477) (lf 783712102304301084) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223439) (lf 112163608428616) (lf 6510223439) (lf 6510223439)) (node (lf 16577650871) (lf 8781388847497343172622) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1204363) (lf 3309861) (lf 17181229094) (lf 1204363)) (node (lf 1269907) (lf 6346391609265000529936) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 109961766567966) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 1269840) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432581) (lf 3318163) (lf 8707691955289546227748) (lf 84122371432581)) (node (lf 22542605918217) (lf 5829873772398985314328) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 7084333445201925619756) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 9076428662987640897544) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723237347941498886) (lf 774704902311346204) (lf 9003074058645175894072) (lf 81605370723237347941498886)) (node (lf 1071952929991475342) (lf 105563317338136) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1044945627757707400) (lf 7527091336166825705524) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307833233612) (lf 8707908112678497615880) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 30238650343447) (lf 95668451000366) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 100066027552796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 10402988040) (lf 16309182611) (lf 16309182611)) (node (lf 1693418338057388088) (lf 118757188632596) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 134153572876356) (lf 4630814725)) (node (lf 10551816850382935736334) (lf 79170072018960) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 918828887084204072) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 1062939682415673380) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 3506545) (lf 1153055656032239652) (lf 13624254603)) (node (lf 7046766601) (lf 7526983234382605828120) (lf 7046766601) (lf 7046766601)) (node (lf 1026932878448541828) (lf 7379562415175108132908) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 108860778528776) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140973581) (lf 13087506460) (lf 9003056050843736145988) (lf 1140973581)) (node (lf 368681) (lf 6346391615862070296604) (lf 368681) (lf 368681)) (node (lf 100344237589254090412032012) (lf 918833285265195060) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909393) (lf 17181016076) (lf 909393) (lf 909393))) (node (node (lf 100615985488019) (lf 12885450816) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505339063) (lf 963856087936253980) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 882790748511567884) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248813248) (lf 10066984982) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1543626759) (lf 3293509) (lf 16509747280) (lf 1543626759)) (node (lf 1351843) (lf 783705505234534416) (lf 1351843) (lf 1351843)) (node (lf 864795044384964764) (lf 918833285130780712) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1585320401457348688) (lf 1044936279022436408) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 81000834017453136398098436) (lf 3539325) (lf 8707908129171172032550) (lf 81000834017453136398098436)) (node (lf 7315234853) (lf 6420241640352802766872) (lf 7315234853) (lf 7315234853)) (node (lf 48933166964805) (lf 1008900880974069804) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 1153011673687425032) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 95668450738216) (lf 1108004263508508752) (lf 1543675923)) (node (lf 16308920467) (lf 900805692213231644) (lf 16308920467) (lf 16308920467)) (node (lf 44535523139599) (lf 7896125297933001785398) (lf 44535523139599) (lf 44535523139599)) (node (lf 958579) (lf 101164599672846) (lf 958579) (lf 958579))) (node (node (lf 48929945346069) (lf 1597518) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 6715389548831227346974) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 85221681266702) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227913) (lf 828744800177422358) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3440925) (lf 130852890460196) (lf 155659)) (node (lf 119309428007049) (lf 7895891089861657165840) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719541) (lf 7084369466302363254814) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 828747553654112278) (lf 778315) (lf 778315))) (node (node (lf 40133852274697) (lf 3244369) (lf 135256305746036) (lf 40133852274697)) (node (lf 88859811120682653817520134) (lf 8265006115321614434320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744825) (lf 1008916274136809512) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 134150821412944) (lf 1876163) (lf 1876163))) (node (node (lf 7527046286980976582794) (lf 864774695835664408) (lf 1107986671322398776) (lf 7527046286980976582794)) (node (lf 7449468943) (lf 810731501045317656) (lf 7449468943) (lf 7449468943)) (node (lf 119310502125765) (lf 918829986730311726) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772246187) (lf 8560172030501967134728) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516339626131) (lf 918841537910636588) (lf 9076897090125446414440) (lf 99516339626131)) (node (lf 134702859493557) (lf 6715425576528734748700) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223437) (lf 1008916274136858696) (lf 6510223437) (lf 6510223437)) (node (lf 7986913369) (lf 7969876223440722624526) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1597587) (lf 3227943) (lf 118759604551736) (lf 1597587)) (node (lf 51129237020685) (lf 7084261372214724771856) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564861) (lf 7896125284738862252062) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 15838961772) (lf 794717) (lf 794717))) (node (node (lf 684626317392527492) (lf 3473761) (lf 7969876235535350530084) (lf 684626317392527492)) (node (lf 7046766631) (lf 7084252369413516525592) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 8264925065921484406828) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 8559928836122088685576) (lf 7315693637) (lf 7315693637))) (node (node (lf 96216999387271) (lf 878297595318222876) (lf 7969885260326791331908) (lf 96216999387271)) (node (lf 3154485289) (lf 109961363914776) (lf 3154485289) (lf 3154485289)) (node (lf 5302231115) (lf 8264961099116549947444) (lf 5302231115) (lf 5302231115)) (node (lf 1067481769849749676) (lf 1153049057083326472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47830836371475) (lf 12080930868) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772698647) (lf 864776895597117468) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 882790748243132424) (lf 65426915254343) (lf 65426915254343)) (node (lf 208914994659388) (lf 135249863294996) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 118760544075846) (lf 13221568645)) (node (lf 86441664369572064459407374) (lf 6641602564839673528336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 1008900880973791272) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 882796796832153638) (lf 15101321431) (lf 15101321431))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 8707691956389057855526) (lf 7453250302387237781643)) (node (lf 3154468875) (lf 8264852997332330070040) (lf 3154468875) (lf 3154468875)) (node (lf 98531217785703672605851654) (lf 7896071249239915102252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 129751499767816) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435957263) (lf 774708756708950046) (lf 1098987168514834502) (lf 5435957263)) (node (lf 4362412049) (lf 7084261378811794538524) (lf 4362412049) (lf 4362412049)) (node (lf 112713566560397) (lf 963869282075787316) (lf 112713566560397) (lf 112713566560397)) (node (lf 860241) (lf 8707691942095406694412) (lf 860241) (lf 860241))) (node (node (lf 118208171532423) (lf 109956397858883) (lf 118208171532423) (lf 118208171532423)) (node (lf 100617327796375) (lf 783713199668396062) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 1044920335097200652) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 130851950936086) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3227975) (lf 130856380121176) (lf 4764917767)) (node (lf 1351717) (lf 6715425569931664982032) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 1008905279020367912) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474265) (lf 972885282054144068) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 95118293049483) (lf 878288798419763216) (lf 1153049059096592422) (lf 95118293049483)) (node (lf 130303739125925) (lf 7527046284777389129752) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874311) (lf 7527082325669036064814) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 7969741112153366380552) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 100059182333987) (lf 1099005860212703312) (lf 10134659219)) (node (lf 31339638464533) (lf 963856087935942684) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806735) (lf 900825483825446976) (lf 61028331806735) (lf 61028331806735)) (node (lf 134706416615604) (lf 127552879132686) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 31337759285257) (lf 14362632278) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 7895981169550786134046) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 1071941932995690510) (lf 6510288921) (lf 6510288921)) (node (lf 3178765) (lf 891795194960723990) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 101166210285606) (lf 1138821)) (node (lf 972878684850667656) (lf 6346382602065745772560) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495992472) (lf 8264961087021922041886) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 1071941933532561430) (lf 1810643) (lf 1810643))) (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 7969741127546529169444) (lf 79791760533807327459983364)) (node (lf 127005338427527) (lf 8265042144118633463824) (lf 127005338427527) (lf 127005338427527)) (node (lf 1153027620231151800) (lf 1008918473160097832) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1071984265065775208) (lf 1892547) (lf 1892547))) (node (node (lf 25840603766799) (lf 10939990040) (lf 9076770962947600744504) (lf 25840603766799)) (node (lf 91277957943849737030778894) (lf 7084369463003828371480) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119310502125705) (lf 11677581358) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742797) (lf 7969885227341442498568) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516339626117) (lf 11543273516) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 810733700068573212) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750363153) (lf 963882476215320652) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986683961) (lf 8560262105793049591822) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 134152767569976) (lf 1409359877)) (node (lf 103914386137229) (lf 8264852992934283558928) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564851) (lf 117658348077086) (lf 1564851) (lf 1564851)) (node (lf 761885) (lf 16510050422) (lf 761885) (lf 761885))) (node (node (lf 900803498022609030) (lf 3195235) (lf 9076689887159191650340) (lf 900803498022609030)) (node (lf 3825541157) (lf 7895909108658213191704) (lf 3825541157) (lf 3825541157)) (node (lf 11953940561512599404548) (lf 810742496161595436) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 7231799291609604079624) (lf 6778560549) (lf 6778560549))) (node (node (lf 6420178585566483398790) (lf 864776894858919964) (lf 972885277557784644) (lf 6420178585566483398790)) (node (lf 4362461225) (lf 8265060162915189489688) (lf 4362461225) (lf 4362461225)) (node (lf 15772246155) (lf 105565196386356) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 101164465455116) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834835) (lf 12215148598) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 7527172387765978988572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 1071941932593037320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249001663) (lf 1062930883168305172) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 134153707094086) (lf 11074183301)) (node (lf 999886538786652302) (lf 7527046280379342618640) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499757) (lf 900815587817930792) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 1044926383417786406) (lf 14967038111) (lf 14967038111))) (node (node (lf 24740957921293) (lf 3187075) (lf 8560181054193896308774) (lf 24740957921293)) (node (lf 15772000427) (lf 819738698689347608) (lf 15772000427) (lf 15772000427)) (node (lf 127007083520135) (lf 7896107278036934131756) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798663) (lf 17180983304) (lf 7986798663) (lf 7986798663))) (node (node (lf 5435957257) (lf 864777994370547742) (lf 9002983994349209714758) (lf 5435957257)) (node (lf 11215908652483279650832) (lf 86871887822876) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 130305886822541) (lf 7527136373262611120182) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 140746884251660) (lf 16577896691) (lf 16577896691))) (node (node (lf 7895918115861830975622) (lf 1008916280780783688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322663) (lf 900806791724859422) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 698139315632504846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 6125057705276382412822) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 129757942218856) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 810727102998806544) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 963870381587218472) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668572) (lf 1098986071620747332) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 95117487743109) (lf 783715955024183312) (lf 7969876246530466807864) (lf 95117487743109)) (node (lf 130303739076749) (lf 8264916047727113371672) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 7084369475098456277038) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047028777) (lf 9002758780282980319240) (lf 7047028777) (lf 7047028777))) (node (node (lf 14161207443) (lf 13086867496) (lf 1099008059235991632) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 6715389547731715719196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465358) (lf 112163071557696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 135249460641806) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988180) (lf 15033172035) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655849) (lf 7527055295275178770462) (lf 3825655849) (lf 3825655849)) (node (lf 123709622509721) (lf 10403086356) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162383) (lf 1107967979624726550) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 129753513033766) (lf 1138823)) (node (lf 221203) (lf 7526974222785304559632) (lf 221203) (lf 221203)) (node (lf 105565532897432) (lf 105563719991326) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827019) (lf 13153894427) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605869320014209028) (lf 3359067) (lf 9002758795676143108132) (lf 79791760605869320014209028)) (node (lf 1035927981061849222) (lf 9664315408) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 14362001448) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1071986464089030764) (lf 1925283) (lf 1925283))) (node (node (lf 43432789794827) (lf 878288799225069596) (lf 9003056044246666379320) (lf 43432789794827)) (node (lf 131404458746023) (lf 7896026202248525037592) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595131529) (lf 123156980039726) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 1044909887320621064) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 864786796906020910) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 7084369465202851627036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 8265105227498765598796) (lf 1728595) (lf 1728595)) (node (lf 7047159865) (lf 101165002326036) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 13153992772) (lf 2483134469)) (node (lf 990895282651873428) (lf 819734300642836496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466523) (lf 810742494416699432) (lf 1466523) (lf 1466523)) (node (lf 123160135041180) (lf 882795697320525860) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 2885787659) (lf 3375473) (lf 8707908128071660404772) (lf 2885787659)) (node (lf 57728185999397) (lf 6420178589958019465240) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026932878649893058) (lf 7084369473998944649260) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241445) (lf 90169080578056) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206245908614) (lf 85767142006812) (lf 8560262135479863541828) (lf 783713206245908614)) (node (lf 532527) (lf 117657945423896) (lf 532527) (lf 532527)) (node (lf 44535388872717) (lf 900818886755680308) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976913) (lf 127552744914956) (lf 7449976913) (lf 7449976913))) (node (node (lf 118208171548823) (lf 918839882200670272) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957911) (lf 112160655638556) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 10403020812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753998954686) (lf 9003056024455457079316) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 15570108496) (lf 1006706695)) (node (lf 303139) (lf 6641611572038928285712) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 963865983540641832) (lf 12953559197) (lf 12953559197)) (node (lf 53332555800657) (lf 1107976778201088038) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 42334217805837) (lf 3416479) (lf 140748629082150) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 83568118530072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 7896125292435443646508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 8560027915313891016712) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731948684) (lf 10940039198) (lf 1044953867785797712) (lf 9731948684)) (node (lf 12148170899) (lf 783712100156768284) (lf 12148170899) (lf 12148170899)) (node (lf 1062962225558880396) (lf 8265006136212335362102) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880243) (lf 6051198666989325418510) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 13690830915) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 963857187447570462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 747682759824424974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 9002749780780306956310) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 17181769832) (lf 13355835527)) (node (lf 1026919682631049378) (lf 7527091316375616405520) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292335) (lf 105558351282216) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 1062958374113345606) (lf 827459) (lf 827459))) (node (node (lf 112711552868493) (lf 918813493921603600) (lf 7969885253729721565240) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 783709903281045528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57730333745221) (lf 7379562416274619760686) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108541542600) (lf 828737103596027912) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 15944596496403) (lf 783720904101576748) (lf 9003056061838852423768) (lf 15944596496403)) (node (lf 101716973740197) (lf 6715398554930970476572) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465229) (lf 1008911876090347584) (lf 5436465229) (lf 5436465229)) (node (lf 16577880247) (lf 7305649321597894688782) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462613) (lf 6346364587667236257808) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543157) (lf 8264925058224903012382) (lf 4362543157) (lf 4362543157)) (node (lf 1008925627905540248) (lf 882790749048438804) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3277077) (lf 91270471270436) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3424537) (lf 118758262374436) (lf 548869)) (node (lf 101715094446217) (lf 7526956208386795044880) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543145) (lf 98966650126366) (lf 4362543145) (lf 4362543145)) (node (lf 778333) (lf 10403102742) (lf 778333) (lf 778333))) (node (node (lf 1122313) (lf 3490127) (lf 134156391448686) (lf 1122313)) (node (lf 30239724216359) (lf 7527136352371890192400) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564831) (lf 109956397858856) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 127553751547984) (lf 1892581) (lf 1892581))) (node (node (lf 6346382602072256233604) (lf 13087408144) (lf 1062950674377605176) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 7084360455804573614104) (lf 4228243495) (lf 4228243495)) (node (lf 57729796874249) (lf 8265006131814288850990) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 7305793433487435923464) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182836929063844724740) (lf 864785690951942188) (lf 8781713156148537688168) (lf 10182836929063844724740)) (node (lf 134702322573461) (lf 95667980976156) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412305) (lf 8265060189303468556360) (lf 53331750412305) (lf 53331750412305)) (node (lf 135805189939383) (lf 9002749776382260445198) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1335435) (lf 3326245) (lf 107764488110136) (lf 1335435)) (node (lf 1269899) (lf 6420178585559972954128) (lf 1269899) (lf 1269899)) (node (lf 516123) (lf 8265042151815214858270) (lf 516123) (lf 516123)) (node (lf 999920077649821850) (lf 14496235547) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 110510650499205) (lf 3375457) (lf 8781478931584518651940) (lf 110510650499205)) (node (lf 57727112241189) (lf 6420169582758764707864) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 7527055302971760164908) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 78074452492296) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365067) (lf 878296495806578716) (lf 9076897063737167347768) (lf 87420906365067)) (node (lf 1071961176664260750) (lf 7896071238244798824472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8560262138234951729288) (lf 819754093462863924) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307833233580) (lf 8781695088973470040072) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 47830836387863) (lf 107214061289518) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 7896026204447548293148) (lf 1499191) (lf 1499191)) (node (lf 1089988771729391762) (lf 738675560167014408) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1693417238545760312) (lf 127553281785876) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 135253084520516) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 9664004112) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 94563234840616) (lf 4362575917) (lf 4362575917)) (node (lf 6376054863) (lf 1071946881670430756) (lf 6376054863) (lf 6376054863))) (node (node (lf 11476787339) (lf 3252619) (lf 7305739406784581795878) (lf 11476787339)) (node (lf 57728185999369) (lf 711652309242986520) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 7527136367765052981292) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 9127460872) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898509) (lf 963877533110681628) (lf 972886377069412422) (lf 44531361898509)) (node (lf 4362444817) (lf 6420178592157042720796) (lf 4362444817) (lf 4362444817)) (node (lf 100344827939109294114947084) (lf 112162266251316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315726417) (lf 7305649320498383061004) (lf 7315726417) (lf 7315726417))) (node (node (lf 118208171532435) (lf 918844280247222339) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 123155772080156) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 891797947766325260) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162371) (lf 118757322850326) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 2097232) (lf 2617368583)) (node (lf 1368227) (lf 95667175669776) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 98961281417256) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 1071957876786708536) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 86321394720907) (lf 3383707) (lf 8781695105466144456742) (lf 86321394720907)) (node (lf 7315234829) (lf 6641602569237720039448) (lf 7315234829) (lf 7315234829)) (node (lf 57729259987013) (lf 117659287601196) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 6789149491433807593480) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422724115) (lf 98959536488483) (lf 140751984590928) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 918820090991149084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806791) (lf 123157516910646) (lf 61028331806791) (lf 61028331806791)) (node (lf 958565) (lf 107761669537806) (lf 958565) (lf 958565))) (node (node (lf 31337759301641) (lf 117653516173347) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 7084324430306089467934) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401673) (lf 972862741193359374) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 8560117995003019984918) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3473693) (lf 134151425392676) (lf 548883)) (node (lf 828746454143238280) (lf 8264825971336519286800) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 7527091324072197799966) (lf 101717107974297) (lf 101717107974297)) (node (lf 680011) (lf 891797948437413910) (lf 680011) (lf 680011))) (node (node (lf 40134926016521) (lf 3342675) (lf 17181868148) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 7527172381168909221904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197728441) (lf 112155421147176) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 135250333057104) (lf 1876131) (lf 1876131))) (node (node (lf 7527046286980775231620) (lf 83568118489112) (lf 8560262128882793775160) (lf 7527046286980775231620)) (node (lf 25841409253391) (lf 98966247473176) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 112161863598126) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071986469458493610) (lf 8707745983091911983112) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 86321931657349) (lf 107213927071788) (lf 1153055660595642472) (lf 86321931657349)) (node (lf 101716973625493) (lf 7084360458003596869660) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 123158724870216) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913337) (lf 972855590743834638) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 127555697705016) (lf 7158066364012550996100)) (node (lf 10478164980977407000588) (lf 7526983229984559317008) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548467) (lf 10603839518) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 15973179502) (lf 6510321693) (lf 6510321693))) (node (node (lf 7379382255801213173892) (lf 3490145) (lf 8560172045895129923620) (lf 7379382255801213173892)) (node (lf 31338833174537) (lf 7526974227183351070744) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953832472922519257092) (lf 6715425585324827770924) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693605) (lf 81372987424776) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938927759) (lf 810733699330375708) (lf 8560181070686570725444) (lf 96217938927759)) (node (lf 4362461229) (lf 8265042148516679974936) (lf 4362461229) (lf 4362461229)) (node (lf 5302214667) (lf 7379562419573154644020) (lf 5302214667) (lf 5302214667)) (node (lf 130307430383788) (lf 78074720927756) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 47832447049751) (lf 12080144436) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508519) (lf 105563585773596) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 891797947497889800) (lf 48934106488855) (lf 48934106488855)) (node (lf 208914457788476) (lf 17181081620) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 127556637229126) (lf 10000375941)) (node (lf 105014031999119) (lf 6715389541134645952528) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074909) (lf 810743593928343592) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 891803996086911014) (lf 1843423) (lf 1843423))) (node (node (lf 1155085) (lf 3449251) (lf 8781478932684030279718) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 774702701744554008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821732469624815622) (lf 8265006130714777223212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 130851011411976) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140957193) (lf 774706001822973982) (lf 1107994367903793222) (lf 1140957193)) (node (lf 532521) (lf 7379409283991684235292) (lf 532521) (lf 532521)) (node (lf 130305886871693) (lf 1008905279020580916) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260479568) (lf 7969876222341210996748) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 118209782210711) (lf 109964249645128) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418983) (lf 810734797835272222) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 1062934733606715404) (lf 135804116164759) (lf 135804116164759)) (node (lf 3260675) (lf 134150485868566) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 134154915053656) (lf 4765048839)) (node (lf 29140078370853) (lf 7084360451406527102992) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 864791188308672552) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 1044942876092203076) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112710479093899) (lf 89619861667856) (lf 1153055656166457382) (lf 112710479093899)) (node (lf 130303739125901) (lf 774702704026288152) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453641) (lf 810743595673223214) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 105564055535656) (lf 1108013059601662032) (lf 12013707411)) (node (lf 64325255864357) (lf 1008892084880736284) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028197523471) (lf 109964048269376) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443654324) (lf 129751902421006) (lf 16443654324) (lf 16443654324))) (node (node (lf 48929945329673) (lf 14362001475) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 6715398556030482104350) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 1098963530759962638) (lf 5973286937) (lf 5973286937)) (node (lf 3195149) (lf 972859988790345750) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 11140726822) (lf 1204357)) (node (lf 972878684850651272) (lf 6420169578360718196752) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105565532897460) (lf 7379562407478526738462) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810635) (lf 11007123492) (lf 1810635) (lf 1810635))) (node (node (lf 79791760605864921497911300) (lf 3473751) (lf 8560036937906308562980) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 918813494055895056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140750441922748) (lf 639016) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 1099005862830047336) (lf 1892515) (lf 1892515))) (node (node (lf 43432789811215) (lf 10201096216) (lf 1153040264211398712) (lf 43432789811215)) (node (lf 96218744414351) (lf 7527091320773662916632) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 963865983540903982) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693645) (lf 8560181037701221892104) (lf 7315693645) (lf 7315693645))) (node (node (lf 6641530511650192507012) (lf 963877534184423468) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 98966515908636) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436416017) (lf 1008918473160114252) (lf 5436416017) (lf 5436416017)) (node (lf 7852597337) (lf 82473304375316) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 135252279214136) (lf 2483101701)) (node (lf 121506572181645) (lf 774698303698042896) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564843) (lf 123155906297886) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 2097307) (lf 15101305037) (lf 15101305037))) (node (node (lf 900803498022609028) (lf 3260771) (lf 8560262117887677497380) (lf 900803498022609028)) (node (lf 2751766537) (lf 8264843990133075312664) (lf 2751766537) (lf 2751766537)) (node (lf 125907840344261) (lf 98967589650476) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 675614716265152520) (lf 15906709733) (lf 15906709733))) (node (node (lf 711647915559436422) (lf 900827138327379996) (lf 1044942872669454404) (lf 711647915559436422)) (node (lf 3154452497) (lf 10201186328) (lf 3154452497) (lf 3154452497)) (node (lf 1053954476615417994) (lf 7896071253637961613364) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911023) (lf 107761535320076) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 12214362166) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 900805692616146972) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 698136016963354636) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248936159) (lf 1098959680724140052) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 135253218738246) (lf 13221666949)) (node (lf 999903581552459926) (lf 774698305979777040) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499741) (lf 918829986595848232) (lf 499741) (lf 499741)) (node (lf 1826975) (lf 1062940781927301158) (lf 1826975) (lf 1826975))) (node (node (lf 42333143965709) (lf 3219847) (lf 972868784883367974) (lf 42333143965709)) (node (lf 11745452171) (lf 864774695634141208) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575462789314) (lf 8265042159511796252716) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 6125057697579801018376) (lf 7986798631) (lf 7986798631))) (node (node (lf 79724190736521) (lf 918821190502735902) (lf 8707908146763358076998) (lf 79724190736521)) (node (lf 1466419) (lf 7895918118056491204636) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 864791189248278582) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 8707836057283482812428) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900690) (lf 112161125417036) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 918821190502776862) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 698140415144149006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3416479) (lf 6789140491931134230550) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 130857453863016) (lf 13355786375)) (node (lf 99517413499013) (lf 98965710602256) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 1008906378532012072) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668568) (lf 108862053679174) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 112709673787525) (lf 878297594512916496) (lf 8560172056890246201400) (lf 112709673787525)) (node (lf 130304812884109) (lf 6715398552731947221016) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933703852101) (lf 7527091332868290822190) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542600) (lf 1153012773199069192) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161436819) (lf 1597480) (lf 140753326932048) (lf 14161436819)) (node (lf 93091568025198314593337380) (lf 7527046286976412385308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929432590) (lf 7896125303430559924288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986667575) (lf 17181032462) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573028832560988168) (lf 15033983072) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825655833) (lf 783713201815928862) (lf 3825655833) (lf 3825655833)) (node (lf 119311441666201) (lf 738675560972320788) (lf 119311441666201) (lf 119311441666201)) (node (lf 3211535) (lf 9002983967960930648086) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 130853024677926) (lf 1204359)) (node (lf 221195) (lf 702640711941718032) (lf 221195) (lf 221195)) (node (lf 105565532881048) (lf 7896071241543333707806) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826971) (lf 13154607172) (lf 1826971) (lf 1826971))) (node (node (lf 84122371432583) (lf 3391835) (lf 1153012775078117412) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 1008885487811280912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 15033172008) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1099009161364930670) (lf 1990851) (lf 1990851))) (node (node (lf 43432789794823) (lf 89620666974236) (lf 9076843020541638803512) (lf 43432789794823)) (node (lf 131403384938639) (lf 8264961083723387158552) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906121) (lf 8265105211006091182126) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315497005) (lf 1062924286098538504) (lf 7315497005) (lf 7315497005))) (node (node (lf 810733704834072708) (lf 900815593925050414) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759956) (lf 7379517370382741323804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12470512451469747699730) (lf 1008923970718318670) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1693418338862825560) (lf 107762072190996) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 118760409858116) (lf 4630618117)) (node (lf 990895282651873420) (lf 864770297587630096) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1400987) (lf 819749693805658152) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 891802890870751259) (lf 1826911) (lf 1826911))) (node (node (lf 80396297311661228071944203) (lf 3408241) (lf 9003056033251550101540) (lf 80396297311661228071944203)) (node (lf 57727112224777) (lf 6641539518842936737816) (lf 57727112224777) (lf 57727112224777)) (node (lf 918844288368394372) (lf 7527091331768779194412) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443613413) (lf 91268592222216) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 107212853329948) (lf 8707836088069808390212) (lf 783713206178758790)) (node (lf 385041) (lf 123155503644696) (lf 385041) (lf 385041)) (node (lf 59928820162573) (lf 109963242962996) (lf 59928820162573) (lf 59928820162573)) (node (lf 909421) (lf 129751768203276) (lf 909421) (lf 909421))) (node (node (lf 100615582834823) (lf 918841539252813888) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669491) (lf 7896125283639350624284) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 738675560435449868) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753462083774) (lf 90170020102166) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 15838576720) (lf 1543577607)) (node (lf 319523) (lf 6715398548333900709904) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 1008901980485435432) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 882806692436803640) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 8560262118987189125158) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 10200875032) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 8265060173910305767468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 8707601867903835865096) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731948680) (lf 10603749406) (lf 1062968266563715152) (lf 9731948680)) (node (lf 16308936883) (lf 810733698323644444) (lf 16308936883) (lf 16308936883)) (node (lf 1062970472097464460) (lf 109963377180726) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16309182643) (lf 6051207674188580175886) (lf 16309182643) (lf 16309182643))) (node (node (lf 1253401) (lf 13691805772) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 1008893184392364062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 828747553117241358) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 9076536757075279380502) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3539277) (lf 130857722298476) (lf 11208417415)) (node (lf 1026915284114751620) (lf 819734302253563920) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292319) (lf 12885426216) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 1071965573368102982) (lf 827427) (lf 827427))) (node (node (lf 95118293049477) (lf 79170071978000) (lf 8560181064089500958776) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 95667712540696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933166948361) (lf 7527136368864564609070) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638249672) (lf 8560117987306438590472) (lf 15638249672) (lf 15638249672))) (node (node (lf 15944596496389) (lf 878297596391964716) (lf 9076843038133824847960) (lf 15944596496389)) (node (lf 101716973740181) (lf 7084333436405832597532) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523155985) (lf 117660629778496) (lf 44535523155985) (lf 44535523155985)) (node (lf 135805995245751) (lf 7969732108252646506510) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119307280507029) (lf 6420151563962208682000) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339638497305) (lf 7084360459103108497438) (lf 31339638497305) (lf 31339638497305)) (node (lf 123159866687640) (lf 891797948303196180) (lf 123159866687640) (lf 123159866687640)) (node (lf 3293461) (lf 101166076067876) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p37582 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f41ec52e982da0752973d10522121cec8834d978b1216642c88d96a5cb4b948b6915d0f364412972d2e522c61e6488152e58f3a1e5c88552e382da0672970c0c10215475611191d50c4d4b7e3e18676a5bb11dc9155229894a18dc262467988b611ec24b4257a452095a33bc6790c2619da422c8cf10894b6e25286c509894b6617d830305a6042211fc221047d4b5e3288670a5ab030408452d3844e088408452d1818204da967c26905a600ba966c78b1d194abe03192ae875f0ebc14652cb88ee12428c1c0210d45449e36c84cd893e133288ad1270f321e5c88a5127a24e1e748c152c9893e01bc26752c786b61102962c78f0f1a443a961c433087e0be2960c05703314afe13386e70d454af609e87e0a57705d42e185a6a573147437b52b78dce01d414d4ea582a6055475252b58ed229da959c09710432084958c8d70fc5222e949888aa55f127c26692ad812e21a643488d50fc14aae00f8025026d4aa61688320a54f16142cc8a44a54b129428d804d09854a8e832878b20c549fe32c87c4870b1afc3928727070a15543d9927f25461dcc219843f1c6a1e4c17c83910e9a398a951c6bf252a38aa950c5190ded4a5636d86f88eb31d643b548db96d216145b745578de640ba1c2c6bf0e4a155c3dc8727070a0b4494a47d791b61f5c4548662a53f11ac245529d8892122a466c8df0f461f663ec88cca537236c3eb88cb25331bcc3d352978c5a1ea294ac76b0d261ce2258c49d09614a4e46a8868a4fb49f480d82a1201149f615c82ad1ff91ee630c86250ab50e162ab87b90d7e1c9c1c2927c84e3097413843858d7e0bcc2208759070a1db293ec2f908be1dca2abc7b70d7e1c942a7855724fa1dac34986f92519283619087389407283450181af13f14a4622887aaa51f1b6c37b528d9c4a1d34715528b9c6a38a43c88e2aa513127435384f909614a1e3f88822a50b1d3483452838e720b4422052818d7e1daa93fc6bf0a9615443db927d8c4e1d5c3b5527b8eae189a797cf2f02a605147b44f2f9e5e053479c527982da0662088c657090e1efa086c10d002a04428dcc47f237149de32987850f7949d610d8471034a0922939c21b08e60484125527188aa1c7c3d7526f915e22c442b526d8446095a44ac64f0f86126e23d87be834316e40cdc895103100360cd80170341001600680050a7a038224cc26500961b1c1c88280816f126c2168498816b02dc00980b48f9b1f8c3e5c0110f9a1f2a935c7090a6d173e2e7862689bf020426f4807919e201a26fc4a70ba21ba426f5269890a1f02933c6bb0979499635e86faa4c71aa413847ff84ce0f1c14e47d18fa21ffa930c2670dc20a6a92fc6b90df149761b18440a4b70d6c1ed516f80ae0672886d16f220644143c8910ca2df496c8ae879522dd496e3ce879322c9496601281d4a4af05b40ec5255894a099402c802ea4a7143c92252518d821544262524f85a20be2926cded0c4d492e3648059098121964528864a493235c410524787ce2b4a922c6df247d490e0b78440904f01541cc819c8fab1f5441348018faa2002066c2270199226e45d889aa483032409b44d9894e136291fc4a709b548f637286ed064548de25392368ee30e1436387590ee11f7e40e86650fbe22ca916c02503b920569168814a4771f6c40d5239853e1b9c37587c0a46f1bb426d52358dd60a72919c267053d48c60b981d2a45f05b40e948118c722042440c881245b239c453522b85a20c9a914c1730881489e3749225894e137a911d2110cc9488625386ed09bd4836110920ca43f099c376829ea43b117424b47f1918e1fc2905c2212415486e47388808ffb22ec3fe52198eaa1daa90bc6370ab5485646b885ea4271bb414e489191ce2242442c80b11511f6e3ed8884a42346b4454520f9122239c46c48958fb22252906c63b2417117411f520990ca2294412520788b6479a8cfc63b233d48161118227026d480e3b484510f5948063818726a3ff20fc46788dea3fb0b4419151fb8dba1bda380c7010f2e1e648164701a05e1e6c83446ff8dfe1a1c38051f9a06a41bc3ce9078a3ef0be4220826d06ae0dda8fac7dd11c547ce067871123cd23063ed88c0a39f114c8e751f1a35a47728f7c45b0921477622791dca3db104c8d151eb820208fa8f4c26904d611028f3c2d105fd47962998626a3c71e343c59068a3c301c40588015026d477e03c8136a39311a48e451dd8c6a1da43d651db88d246f28ecd1c3091520d642a880b91ba202a3e4c7c9106a0b3a8ebc13304b147560ba8256a3a712a42558626a3a30df48e351cf8c6a1c6c3d751cd86b6471a8e5c46d0ed2472624591c30f59471e168845f0881471610c86350461470e8d68854961310241fe8b08a38311840c8823ca37f08fc11d8461033946f61ac83b4a37718d43d651b9844606ec12b51b78db646d635c86f6a3671b142614829903e04f646a8828827704ec00e813c90b31f7c42c4839918620e28d8c16d005d46be1118258a35b237446d51ab80e204da8d4c853234f239c40a51a5819e0bfa305c60b0ae9468e22c8490a343117c17d519f84420414408c463047d1f763ee8810a33b16148cdc6430cc9466634c86910446095c0de81bb0f1108f6110823ca32f086431784490461465610d864508da0922334c5310ab1199e33486070ccd) (ReplayFast.packedGroup 6 0x133a145c25f0515216e24191d68997127c26540bf90b602fa424c85b1091207642d881c9027216c40947fb91621fea0b5c8b102d5221e45888ae90fb22c44434851916221f23e9c8510fa51fa642887e88fe722943f9487b918621ea43ac8cf10e920fe467883e8fd723743f547cf91ba1f3a43cc8dd10f120de47388369083239c420488d91762322427c8c711191fbe46b87ee8f8f23543e3468591721a12426c8b70d0918464518610906f227430847fb914218423f5c89f0c21167e447859e8857213c21547cf909a10aa167c837059d05ae3fd816a817f1fac05f40118f9e00423e3c7c700211f4e3e98010a6471afc99153eb8db201bc2b484cca7d31b9426b539580d24e529f3c63925ad4c161069304a68301bc9a043d589e60f521d2c4a707490a7e133829ea5e7099497952b784ce4ada95dc4ab2575449e0379126a4d712a493552738c9649ca9f2c47723dd49462529250a4cf129493347ff80fe1ffa408c221102105e6112817885bb09a416e429b84ce0a6a14cc267053114de25485368473088411c423b844208ea120c22104810a0e132828285030994140427d84ca09f213fc26504fd0a5e1338296897f129425f44c5894a131226ec4a709b90d9e13583668b4f12ac2d3427b84ca09ea12ac22304a9096e111825a84a7088c12951bb88ae46ea260c4a5098112f625284bc87af01fc1eb53ab8dd24eaa99fc07f267d49de2409276a43f020c90f524b894a492a9f1c06900de3de29f0c43b086e0f6a9efc02f0d2a0a6a9eec1b3005d4f6e093802e86070e1c22042fd85fa10c418153d98a2248fa9ebc07724494f36308842b279a22829eac2f708814f4e03b93d18dca48fa1f0c515094e171c1f0535f8d824d7a9e7c6510c05473623e91cca79b22c4427429d80ea099c95b86e706320c7414e438b891e0e2a9e5c36903394f2603a93509067214441953c78a66157a14ec29d278b0eec22053c3809a146c98a5235815a005409c43d784ce0f5c91a53c184ce0f2437582988e5f18ec397535184ce4d42980c6e926014ede24f93b6a77f49ec31381750b4d4886041922089671274259428d84be0a329dec143012d4eee35f9218a77300d40f78098a76f16bc267532584be4c929dac6cf266d4ece03e9224a6a31bac9a853b18e061c929d7c85f01314e8e10393a2a75b1b7c270923ea61f020498753ab894e02042e884dca7531b7c26dc4a700ee136a3fac8d50fe94dbe102936ea74f009409f53a584124e8e02480b2a6731aec99c53a189c21bda9cfc64f0ce94e7627086fea7371b8437b484b91ce212c21552a18d764a829ccc45f07454cde12f82ab266d4d5636e9354a72f147c37f409d8d6e02729cac6d10ade13329c9c6990e714e461d69340a71f129c36f851709b5484e1339212a71b07ec059538b809202b29c4d34d0ba54e1e35c9294898712942615385899a4e0e09287f910d94e0637c937f8d121ce29bec43b06414d569aa8788a6f71b7492f537988620c829bbc47507b210bc24853758dc24dce28e92fea6e3010c0b284b303622174401c8d5100519fe33f867b075a0a329afc4a500a64d7a1c5c38b083d4dbe2e5936d8796075a9b5c393083d0dfe1c5837f08810ebe12f83aea6d305940d8530f8dbe129c289930ea6cf1a5434b802ea6cb0ef42205363860a04e2994c49f07624c649a0886fa65221ba9b0c4a70d6e014c287935f8aaa13029aec5530a9a189a999c5cb03b10f560319332879f0f3c1ea8440a6b71b7c37c48b591ae22d434253598dbe143c97f53578a321bfa9aac68b0df14d4e35b86f8875f1b5c1d7409d8e061ca204dc4850881000604d800101394d461e4829ca69f1c0c39c525783fa495a99cc4a526714d3636e86f8a6434c84392534b8d6e4d0a958c80b102d217e958885ea69300e498f534784be1b5c1d8828ca673015c99c53458d724d0e37086f8a683097c36c828ca67f1b843ff533d84ce0a7299dc4870cae1ef299cc51909854cde184828aa66b0c1409f5333893e1b542d684cea663121c997c65724d946ce009802323654cb690a886aa6571e243718894a653229441853278c3a15622e2c5c50b86189a992c30b05154c8e39393218d321daa98fc49d0d6212ca2edc7350d4517662ec861b0bb548de0419236a63b1b14952531b894a46ca983c3b1260d4c6636a85b3099d4c5e04c87e7914a1f9a98ac20300e602ca1f0c6e900ee13721efc3df086a0f82989c04702ae4b82983c25f260d4c4623d91ec905b20b43fcc8c70ff14c3e2e484dca61b005c00981d2a617004c0ea530984be0abc14592bd01314c1e367806b0519135e25384d6900b22ec40253058a3e02d21d2c07d09b50e861d2842f07414c0e3268670a427020c90953018b8e135a97fc6bb0ded32c6225845519614bf630992fb89021ef20edc1db1f3a07bc81641db83da07cc7d241d783b6007c0eb52f9a5f24bec80482bb205d4bee15f82c71ffd4be67658ec1057a3af297bc26500a209ea1f4c3ff07d20fe458a52f58816101c58351bfa37e3e9481681e31f8d46fe8df8f9d03d63e5a8dfc1f103ca3f023b9c16d032d1dbe3b9868b0edd1cbe01280ef237d1cae39786890e554bce3648282a5e303040834259886610b43288258878b48a497643bf878a0efc220429f88fe120c14f52ef8c724bb63278670a5d7)) (q (ReplayFast.packedGroup 6 0x4d8aa12c03d05c609c2a11c04306db0db4139542180d60eb4146541f8d8e0a02a0ec35b08fa0f72a0dc6130bad5066343827ea82f117c8f3541581fa1572a09c1b702f1504603982010165503e025807527fd503635e827ea817186c3385409808a1ad4259836d280f219c3ea8272a80b01cc05642f185e209eaa01c57b141120ce41984cea8031ad4138920909654ffe37086bd27fb4cf414d8281239a09fa9fdc6c905014fe637092fea7ef012c13d53f5809a02c29f9c07501594fc603b851701614fbe03b938ea7db013428e80b098eb0f941ef83ad18e94f6e03880aca79f0644230863b04794f3602293cb04e5158e36782b3051515762ae86170ac50c3e09e93632682009418752c58db201bc185856725894efe02184aea6c71b64037813d26c60a2a9dbc31f24671b9c919537382da4f6c9745371863e2352996c06d276d4ca62088490a6130bbc3838fdca51314e4392523988ea124a807c6630fd622a2801c069272a0c349c14fd586b60e6a7c1c6eb05350b6616c86a2800b3e0c00290051faa4f2480890030a3e1b84803878d201d3f568028f83000a3ffc7ea851f0dc2401c3cd900fa4be403a7eacfff20121e4c7ea51eb861a299284dc6910e490e361c6848f083d40363858fdd81860b727c2c479092d3e0e8028fdd0e9a1d2c3a28f811f063f7c7c24fdda00a3f743a69097200a1d2c3a290991fbe426a7eed0051fba1d2c3a2900d1fbe402a85ac6db269d3f7600284e11fba40147af82ad20113f760028fdd200a400e3a690089fbf1adc94a4fdd8a2e400a7ecc6f314453f5e3798adc9fab404480987b30e8240327cdc48108813e1e40591969eff10c411f4f7d877a07627bdc6e524493d7e03391ea98e3121c464c657235d15ae31b8558861f0e9c0ec4005861e001403a80b50166011c0ae4565807e4a22002c6ff0ad63e040028f5f0aca0c3c638456ba00a00142b28f4711920c3c93e856a98e31bcc2b5cc710ad62b62464cfd90ad2232256ccad91916069c5ea4c7195b2322c0d48c709ec30c2414547fd80ea02ca187d005061e1d3485a430f8ffa3d1c18786ff041a401480185691ffe321c16190089ebb117411e48c99faa019c7ec8fdb055a4c22188c35d02f10c3e8028f61000a40141878f5f06224dc47be84eb1efe0824106931d26ea3d747bd8f8707423de41b883ad119223747ee48c98d764a3a188c07711920c42467c07501610c3e7a3830f041248e4802430f9e8e001480288cf041a4c741d0830f0d764dd47eb90031f363ffc7fe900f0ad20eb41b88fdd9a4e0f7c36e93729faf3f5c7ee878f0dfa1b747ef531994ea0ff4544531584ce1b9c99e802f24c70d840bc48cf9e8e401437f88ce91af235c85182ad212142d637f8f80a15b18ec11d50a18cf612c27b0cf472006138c80047fd8ffa3d82849d32d099d3ec632b82549b17187433847fd9e8e40147d88d8b0ffa01dc46493bf215a13e485b4fb19ec215948028f471f620824106931d0742400c2b48d3d1ffe3e6c1b8900e9f633d1c7d84fbf8ca209527d8d0050aca362e00290030ad2362c80190070b5e3efa7a3c07709b138fe03b88c88ad711fc12945658dfe0c3e802830f00ee498a188cf812652083498e8f7b0f323e1a187d00509b2498a116c533019908ae720862682cf14f42584005800a08ac0399315002e07640ea847f02ce011c02690051ec215a49f94005800a01cc46490028457059c039800511924c5402393ef2009059e039800511924c540268017200a1ff410181d503b211fc9e791ae800b4c5400b8073200a4fb49f881d503b202d498c800507ae0f1c0b3874d1f01059e2b490b3216a1e4c85040058282090c0248047009a00c48028f610ad215942b590b31c7e3d1c8558fb1212602ec24e928904be019c42e88610f8e1fd43f8816902ce0014091822d04560c3c18893cca6334fc40399315002e07640ea847f200a0134023931927e740148d786130c3a156c6c190010a7a3cca9f8d3ed200a4c54026804726324fbe05293ef15223d842b49002a7df3d840a38f32a63301cc98c53ed80e6136298cc4d9263242cc27c90aaa77f140c27b90aea62b01cc98a80b304023ffa9dac85309154e4603383090d9e0a2a9b8cf8109da3df2994cf7f0a063e0298ad31526514cde4379340a653401403984d9200e3d8491c90030ad2362c2d69011190e0f5c1548ffca51314f4944531989da138c85753098db20c24962c833224d130636084c0a4c740242769002a473401c2759002a3f3039c01751eba7d61b641848832a3b711fc8ebc651235d42c63e180b691cf18e411d48dd8ad2159c7c2482d824a20b414548cf919e42c427690b6906721c4419828a91af0b0c154909691ab1b9c14d47fd8ffa42c427190ac8ffb13dc27590aa80231ff400848cf8a0613ac85948c98dbe1372463c1e526e1230e8e993be8bb71b8c2ed48bb80c24c221c2c703070922e613392388e031c048fc48b780ba4ed2458c061266d19fe035867e915f01bc99448a5893e4c62451c06f272122863c592c4913f09749314231843208c2122c21b0489092e10d824a913b18ec8f5427584ba09d2139c25d04e508ce10c8232845f086411744af893a12ba25ac49d0969223e1f391da849b086c126424984360922123c21b048d0a3e12f828e8513097c14444cf893e) (q (ReplayFast.packedGroup 6 0x56feadf82a1056e36a2adfce390556369aaded5bd05720ab471c55bd9c860a8472a5335886610fc17f8227044a129401795bb2b7a4cd434b868f05720a8437d8e54ab7b089c11292551c2d4cd61138225094a25840174deb886610fc17f95bb044a089c6e78e571bd600bc1328e4505c639f615089609bd710cc21f82ff2b76395c6e78227044612942538e711cfa00fc36c806f266a391417186b5054209c46f5881ea66b1a3413f4deb827a3d8414593351bd556ee31282250c32089c133802f094a1a342b095bb1b9e56f413f8e44ab7b129473882e3131a3a2629e8e88ab77186431284a50ac256f4172898d2b7e56ec3469294ab7f1a3425285410e924a5473755bd8d1a1294ade82e7131a150413f8e3cab7b09fc6df55bb8e9237324bfc225044e25fc4be802eab730b946df55b7834e091aadac6ed01064ff213ec39104f956ce06e8232ab631c2431355af84d2099c19055ad8c5e535aad5c1c7039a00baad4c6050bb1569e25284a90ab156963159540ab4711fc32a81cf24d9568629585230dbe4892acfc62f2b0d567623f81bb04a5566e32a81bd04a9566632a81bd24d9565e23f81cb04a556563179587110a198aac9c5870c8618bcac388850cc9564608b85870496563e40a8666ab1b188430e85d6ab17092cac4c8150cc5561e22980d50465561689b8f1d09d24522ac1c7050a6d551631894b92a8956063ac839aaaff06441d0432980fa1772192c329086e0c92aabc4612aad49c631594e724e155f61a28c78aaf754a43d7555d8f0a5572691c3fd07e2348a9f0d3e1064555e60e08214aaef1af41415575890a1efaab9c639238155c607d823aaadf0d3c621556d8c9a17d4338556188f61f0cab0556b86b25452ab4c6eb0531559e0678238aacb18b4901556386ae1102548c5851521546631c845d047a11ec3e1864f2a321252ab0c45908261252aafc07b052d55760e183dcaab7193c33955598b0a2edaaabc191047153e60bd94f8aaab11dc8f655538c621eba3adc75b0b4d55463e1939eaa9f01fc14b554d8d8609f28ffd1ff06ed552e1ac83eb06ed55263b49290aa8f03ec90655458e3e18c43d855438c6249c2aa0c52d0a8d54fe32787c0a5d70a44975553d814a0582a9dc7190f5d4ca623a9328aa731da4a8b48d1910e2342a9bc073016154d623180f9047206240c7809f259e5422a99c6370ce154be07a952eaa630b442428326aa5f03a4017552d86b60e7aa95c6c1098554a63fd88e2911f1ddc4475527890a471aa92c7af2a4721442a1552181fa0582a8fc52d0a85547637987a4aa3718e4408823d009e03b40c4802eaa33082c339551786b254062289500aa2b11c432481af0eee09341da88451031544e3738298aa2318e411e550f80f60c9aa85c4632a155436148812d0641234e42c88d2aa1718e4a5b550981f208e417f82f9031e540aa83c64b02420932a82c2f92a071b0c140550186f220fc46f87aca9ff115c31a87110f5d53f60c8839ea9f7116ca6654f98ec60e7aa7bc0f9047153d632685f50ce553ce2968574a9e3362c2af54ef8de61e82a76c07b005d52be34594aea9d71da469f54e980e204faa73c8e329cb221c32f54bd82ba058417c80712979538e1c9876ea9c319448dc54c589065312a6fc5e30ccd537637484d6a9b7116c9c954d9819e1c4417f54d7830208c2a6ad1ad2405534e1d194d188760beaa67c43705f54e4e23d87c3092d4cae99586e32725533623b8496a99711dc19354c98c723d72a63c1a90769531609791d6a9871f0c23d921ca98304bc19354bf8dc20a62407c87b101d52f602580b2a9771ba426d485190a2238aa5cc8e110f6151aa5bc0f9047d52d617c94b385aa1c92a58c6bf0eda52be34c8724a34711d420691a2a95b015413d54ab8d7a09f2a54c6392415529e31c823ea94b020426c54a380c213cc36c809910d2133aa50c6b52849527e0fd92e8a93b28244ff812113f1526e35e9499809609faa4bce3f0a2e070c0594e3f8a2e38faa4ac1ed284620840005447808a511c904931e846f013c0cf8221046e189a8d8c0792361524e36c828aa92350940a792b2a91f1f9c000548d82de0d9a9dbc07b276d4e9e03c93a703b9522e01b814f256651aaa44c14f0001521e32787bca7a301f49e853afa75e4c7aa42c1611485520e0288160a6e301ec9b854818d264e4aa3fc03509fe12caa3ec6c900b209faa2fc6c928bd51ee41884e10fce025aa28c05528a14f3635a93cca8f319548d7547782be0432a3ac6bd25294ff6364805927f951ce14d91cd267951c644985b4a8df014c25f546d8a1a130aa35c6a9284951a636480590989519e23a91eca8cb0314935470b8e160b729dec03300ba4ef2a31c0550732507aa30c3910501517e02c84c2a8bb14e4258545b83e60002a2cc6b5096209c429c82df25c1515e02c93fea8ab015c98d53258da64c92a29c2e301c5514635e944f871e0a02a26c08324a5511e1b79446a89714e4a24c6b50961511e359827282cf1ad40b354458d7a1be2a21c6d1006605442b392aea88314c4387543f86b60f72a1ec097257a0a2aa1dc6df0a261bf2a1cc07f27fd50de1e1841ca86b1bb414d543180ba50c2a19c6bd268550c69ca886901290bc61c482f0a85f1f1c3f680e2a85b138c7af542b8a7a3212a14c04b0161509e03881570182) (ReplayFast.packedGroup 6 0x4cd499f80551cc237fc16081ed00014eb601995e3176b0d1404b49c98c4a089430c8227044637346d98e871cf600ccaf184ef00c64eb45da82e31c86099492a855b0a4a39bc4e4802f00aa380c69d87e3012e025415582c103be078472a96011cc934ee90a84ae976b37346d98e871cf6578c9d6806309de00cc31282250442186411395e71c86099492a855b0a4a39bc5da8cd1139200bc02a82771c0634ec0c080952c1b217c25755e7a75a018c2778033044e088c15b9443012e524474a87e30cf61fbc4118de92b9204fc18f8e54a75b018c2778033044a089c29e8e6f24aa390c15b94910cf615f49574e05abd238ac00486b71c0a1bb437c4e05a75a38146d88da30c4a089430c82272bce49542ad8dad0a7a3242af3c0092bce583438186b70c4a10fc219861905f24d648db560d9c0a36c4b03c7451b694eb67028da91b62368caf380090c4a10fc11284390c32089cadf92550ab636b429e8fdf064636d41858d0e9c0b18941128619044e578c70282ab2b7e370472892550ab6393429e816115313816af195e7001238146e08061275a581cafe80970fc204f49928fdf1ba14eb67028dc909f6581c6e24e05abce4eb4702560b8e8a39aa702d5e32bce0024b038fdf0066129c11282272c16099401780552c1a018404b87e30fc2485409e93251d1639cc702853d277d5836b058227044a129c132802f00aa00cc7288e4d1bf214f4b0687e3242a4efab06c001012607bc705930f1ca5582e019960b1ca2393471c94a12412059ab05c03300c2025c3f187e1249204f49928e47294239cab04ce511c9a38e429e82e319a1581e92995e7898e57a421f82250866089c6e68db31d0e3954019814f055601843a28e952bce39bc92a82f91c860b8c51b815b01a6524433d95c8abcf0184155814f006614f427d80970fc61f8490a813d096219ec458828b2bce37a2b02c1591471580e1608e64ac033a7470955ff8dba1f02ae6c3232b9957f601980391b8957ee36892aeabf30adc1608e3aabef4a1c07155f5806e00cc6df55f38d6e4a3a956c6c30e4d0f5603192ad07a93a6e3d98e9aabe357c428085071cd557c66d884f91b5957be0498e00abdb1d0c73f55eba55a5772af4c74d1c49579e18295ccabcb1d0c74555e382aa053c6e455e182c24812aefc0bb028a400e2b79002a8d70ae4a354df3897200ba6f8cdf30f6637c2aeec063099d5766112822100aa0662aebc703257d571611282210331509613b82f8a7374d4c004536780c60aec9b35369855e4d9e0f98098a36f156c3944e8d844a089c9b34e81887e10e411382230db61b84191813e9b9f1aec28c939a92a3054c29e8a5480130024716409380be07840494823817605140714009886610fc17f895100123694411804d1c3e1864312804d0ac20b9c2a08cda931f1d2c70048238c4a18646d1804d00961584722898f19b500260048dbc896b018c1138223027e0c7c6e082ab0db25722004c0090e9238aa069c4e10a0e4f4473d4009829e0b9c6e78951006210cc21f82ff0c4a088430c843d2b8a09b412e86af056e509440f88250fce46dc2af8009093e018ca48809309d213bc7358e8d00ae0e8c700837316e632cc069817d0f8d002631286190abe46dc15b86af284a20943f388230fe2207c12e86db029e0b9c0438031086610fc17f8e8109c20024049936902b64f4425a53698062088452a8a1511e614fc4c780d300ae1f1c0be8e008013002402e80e30a7e575a740c2b70d5e509441287e710461fc40a782e729224ef400480e30a7e263c6f28e770a1e4f4225ac433056e1abca12882510ca0b9c018843f05fe3a049508e690a8212d2740ce8104da10cc21e8e7909fe39a402b83a326d237fa8dbc2b70d5e509441187f1029e0b9c01895d901c60024a4884e1236d576eaed8e770a0a39e2aedc4ef09e63a12aecc2b70d5e00c429f898f2bb21384287949100c639daaecc53924cd575e6f293d11ced575625895d390be025aae2d5c52ba31d2c80255c5a8ea373aadcc22704460c7c09f536986e632da41dd24910753a761e3930c9d13089411181df03da078471d8e09078e074a738c6452b1537de02b8df69caf017c0f093689bd704fc9264dcf8e7e38ba4a8c433087e0bfc99a8deb086610fc17f82250872089cae28e45131225441918267005e373c72b873f1ba1395e2a095b89b9f12946e78e891ce125467228225044e25fc4a88e9d0616395c9efc26727bd25464bf8227044604fc11282272b9e099c01784a512a156e6252873f1ce5391672295b91b9d57166f58433087e0bfc3128225087218641138561094a00bc13383232b9a573c4bf8e452b8a373a722c2e305ce3912ae7d5cf061a0c2472c55cf8c4a187c30c86231bba0c2c92655cd844e088c09f55cb9c9a0c246f055c59b8236dc6df830905ca25fa99ac225044e57126f5cdeb086610fc17f8225044e4cd417282e72b8a36fa506c43f08722832ae4c227044604fc9028305028250f2ae3d2bd012d4cd66f58433087e0bfc3128619266a15844c78988ab8b09fc132868d005d570e236848a931308941138989131a00ba4c7c98f0a7e14ec6e2498f9b92150473549518446263c4c68951024237842a08db6ab770894113896112c600ba99ac433087e0bfcadd8225044e129492a802f266a2584ae0d5bd0a3a)))) (q (q (ReplayFast.packedGroup 6 0x189430c855b1b7a387c71584f91b7508ae312861f0c32188c6e382e3045515966d184b5886610fc42782f91c4a039400484390642262425a95cf216a56f42bc82e3125251ac412886512fa1594ae5497d809a56ea494cde9061239522bcce390612376a25ac989087210fc19088dd0866213c17c80e5044212d434b897d12520b8c06e8e4113424f643dc44b59c4a26240a98439087e0c8446e8433109e0be40728225044e26944cb84b509c200bc2bc95bd18760b8c71e84f91c8515e6312861f0c32188c2bc9245133d26961128227094a013401749979c4a26240a98439087e0c8446e8433109e0be40728625044a088430f86190c46089c2ad84b5005e265cade89a50a2e267e4cf8e4e934b56f4312861f0c32188c9229609133f0a8411549979bd631524c4c439087e0c8446e884f1c4a03946e38dc11b6e36fc150814d0612129c11282270af2259401745798c4a1864026855b1472029c62c8c550af2315a46ec84f1c4a10fc21c8dc5064223746e08db71b7e0a842b4830918b1237621c843f1b8a0c8431289970866213c17c8e2501ca186446e899f0ab637cc29e8989134a0b8c66880a712a126960a98e3927c6376c36c856901760c249c24989844a089c0178989134a275a4cfc439087e0c8446e8225044e0134746802f0d3a267c39c95ce934b0b8c2b48dda933f267cae0896491bb089411384e31be60134746802f0d3a1ce4ae7897d134a0b8c46e4df39c7a378472682e30ad20c246544dc5886610fc42782f91c4a039431286191b7a34ec6d18dc50ab636ec27684e31cdd36eeade8153044236ec6f5942b1c3d37ae0538a131486037451b4dbbab7a36ea6e2d5bd009a36ee70b82e32b75368e0048433087e213c17c80e50d6e3a0404e92b90f7134ee21f84392b9927263a68dcc932f10cc21f884f05f200243128619094a1a3434d91b6909f3894113822524aa189430c855b01ca36f4113822504ca012c01792551c3e14f44ef44b5894e388a072c43f0872089c1118e0501ca36c473b95e3096a3a2c42783231ca204fc185815b1bca15bc532484fabd238144e486e1096a10fc21c829b2bc20c9a25ac0092bd238147ef89c884fb0aac36c92ae81cb039413e884f0afa12d2257c4af1b8d213e11282272bea4954afe44b584fa381425a8dc709de578c0728539001257a44e486b7109e1b449d88dd0909f018c95784cd05560adc16088711b8236fc6e187e928a24cfc04a8db903c236ea25ad5e91c0a2724072853d096a00243a28fdf1ce512d613e80332bc6039429c95e91c0a2724004843f044a10cc113925505f202743a2858b1c8e39fc15b8063255e19eca48427d81ca14e4af48e051392002421f82250866089c6d1853d1b5a495417c809d2c0d039600495e91c0a27240728fdf2c0d039600495e91c0a272435b80e509c213bc3a2928f1cfd0396af180092bd238144e486b701ca371c13e82ab26863702257c5671ba109f60318225044e09f46df92552bfa371404b87e3242a12c43a2867b1ba24abc2b484b51b6d09f603180090d6e10fc219826d006e0be404b87e30fc2485494994491b8a1d146e8809d2c0237049f586d92b9236da072c27d01ca0adc219843f04da0be4112822712c231144b18c431be61ee2072c27d0066578caf48e0513920024312843f044a10cc30f86190c46089c07282f90456018c25782c12b7e57e4af38267267e4d444388e090bba39243f485b3012a265c66e8e89005e37dc3dc44af80c600ccaf186b72886025c72387e1013a4a4c3dc96012909039600495e91c0a272435b8625044a186411392550ab6039464882ab2686393a072c6250c32089c11292550ab609f401995e31c0a018c69d886b10da21c490a87ef109e1fa441180e5012e02541558dfb0ace12bc7398deb1bc137ee113822524aa0994111859b0c5e33646c18c2913b6148c322802f0bbe198c13b958b11523514210880b29ad34ee113822524aa09f4af195e91c0a27240048d3b0582189430c855b001257a470289c90d6e290c0ad8e810df137ae9b88e4c9a77018c113822524aa00cc69d8dfb269637ac89384cd214239326f5c5670ad23f7c312843f0c3e10e430c8623044e088c1918dea9bf7514403188670fd2025c04a82ab2696077c11282231bf207840f78e0b1ca64dbc0ea8e5d0b521b54aee4d3b80c6089c11292550066397c69d82ab1c963a7c3f180951bf621843f888231bbe4dc43a28e669bf7077c113822524aa397c11184b10cf65774aec85a91bf607540f08e0c9d3f48543f784b1104619ec6ef84cd26e2159c7334d3b844e089492a8e5f2c1a025a13ec033001257a470289c90d6e18941128619044e0b7c17193ad0fc61f8490a92931a76579c92a855b013a089c11292550e8a39cc733931f04fa3a7aaf3c6250c3e1864311822b1c76018ca42933f26a238244528e48a90b018cadf960e9a774eb43f092930fc60b8c16f8033001257a470289c90d6e0b04a4295e7288634ec723809d0f725804b07ce3927d61b64ae48ddaac03129436d8225044e099c01784b90ded34eea2182df006618941128619044e49542ad809d1a7639caaf3c2e3044a089c72092551a7639a2a42c2c12bc6381431282250c32089c0318e4124aa156ca4253ad85c60b7caf195e91c0a27249d6806300c2017c7278e411c1e) (ReplayFast.packedGroup 6 0x1b3434184f5255e15a49c88e5084bb1a9c25841ad8012016c2b286831b9a37a401992bf012e1f8409e81ad1c2601fc72a822b8db222c20d6cde91b9a002495f95df1d2a159402d86830066025c3f09293114a3a6c74c41238ff2002402d85650d0610fc21c8223258657d495980970fc61f8492492930456127c731830506420a4403f81231c8637346f48e1304ba524417180bb0f9619ec5e581ad099d048e24f85650012016c34195f5012e1f843fa92930d9a133c9a88ddb1b7e382405d8123035a06bc4b687c6a6a3002402d868329161d346e4422b9cf608ac44f8e40a5674acc27a92bf89de3a1a959ce7b2513141c73b50a18ade4aba731c0870aca1a0cb0292c30aca021c0ac8333146d06ae6f28e111b92394471d803301760c240d54e3ba77a36f23fcc009087201f421f80830642159404386830ff2573cb02486da4461eba3fcc439001201f421f80830642254471647e59ca20c246f246839c5a371495989890fca37e400480831b8a4acc3f28df9001247ec4c4807b00fe10fc30f84390c460b1473d8e131bd21fe43418e3b064e3a542ee8e99061a42823fcce7b0ad23a1a3fbd28901c51f9616282b71c851a0e3818dc5087a188c4c486e723f61ffc16282b71cf637a47098e43093e018c0a486c31bf200246e68023002600cc05d92bf050209fc1c7839105be380c3b081e102ca4f0418281250fee1fe43f787cb10da1f9441186831cc6025429c8e6f09c2492a8fdc2c52c0537169a8897d23f637e46d2800900fe020403c8fdf1b8a4e6c9c282ab1c9d4e6e1558ddca70b002403c843900fe10fc19085650ade573c0ac8a64a6a347ec6fc800912fa10fc21c822326a61b7c37086db010a0c8c6d14df980a237e28fdc97d269656fa71dc43f08724f04a8793509b4f369c8fd8e3a9b4f36ac6d38db2a6b71adc7ef9335a69a1f02966c0572b894ae63c283e2a56725f46d24e658dce4d3a71dce65057e38ea8fdc2c723f5369e15e82c71b4d47ee6d982bb1c85386e0fd80ac9bf31b0c17a827e92fb37e44be934b1c3125f64be82a91c3537e64be8e1b058638aa4bec97d041a37e48fd935126964a2a947d20524ab055c00451fb9bf225f44cb86ff01523a349a94df992fa028c03a89970d6e3f7c8fd84390c3e1f024bec43f087237e44be807100ea01dc03983211c16375c70782ad0612384c7ef8e150ade34524becdf9044a088c004804701663a344be928f1c0e07540e983cb24a94a3eade87ff1c120ae4709497d85ea25f292ac61f0c46145c28f85d29bf337e48dbc013008e0022257c225044e12ba744c225044e1a6c34e802e9bf33a248db807100ea01dcade93970346187c3118df8a36f3a240d1861f0c4602cc056800902ae46dcade85170a3e37e62ea95c51bf20a8400251b79d1a068c21f82250c3e10e4311822704ce4d4414d802f064e129c2ee800505723f7c71550a18b66345a744c6c31d1209fa74fc6e30e713a4e28e86fe9d130bd40048071087210fc03a83210aca3a4c7ef8e892b9e02845334e93801201d44cb4e89887e10cca5e80b49bf3188c30f81a30baa394c7278df90b5e079459e4e8190be4ee2736c6c728c106ae0d587e09ccf10fc2198221044e0424086805105f5398e27484cc9cbf08941138267010600ba72ec6b5008a392e95982709c9318941108619044e043408380530ab1383635e935a905b0a9404b468186261b4c2b6882c8357097c3fa813d05160a24091868103561f1a702c5f90bea135a6fdce8d247d034e27780d29bef004c09f4df380f604fa6f5ce8b264a39426e8c63508ae1eba6e2c2ab1cb136ee8d4848a9b47058409d4d83990e31540908bd493af26942b685691cfd27260419434937f18d43d749a58c4a187c30c86231bca49342b38de2934315a462c499f858a38aa4cbce2b055a38624c4c2ab058a39524bbc12d0e710046008818692a31b949a7484f83d216bca514565801236f40a2814f1bb201c46d244b5808a1ad44a894a081cb12d407284e709fa39e225ace691cde13c473640e581ca39ea257c68d0d1e00ba072c4e51d25002600484af0aca03947ef8e8681cb039425a82670aca0894113884f009600bc4bb82c31cc64d4424c92cd1d1d213e2b2843f08660be44279005057231224a8d2090961237627684f91cd115963a68009096a189430c80e504ce26942ad84af1fbe4dc42b28153087e089421982271cde14f446e84a7005e012c17c8e4305c6336a46ecde9134a39bc11282271cf6138c2b489db1b062a5c053802e8acb12bc004874d1fbe3732257c565095e3a2c3a18e86895f039425a8267134a00241128227095e1b0c02582811d1a00bc99e91a311ba387c29e8dbc91bb189430c855b12e60d3c4df44af81ca12d42b288dd0c4a186413389a50ab6002421f843305f2262425786ed1392265c4a880a7247d265eb058e72895f189430c855b095e336462389970a7a36fc15c8dcc932f39bc15c8e3c895f12bc4cb853d12a2029c66884e309f239ea4cbce690ace39ca4c4c225044e00bc346869b0e51237616f897d11ba213a4bec04b2669237646e8dcd0e82374246ec2e30e8a391a427cdc905c640122b2c4b50dc24e6a25ac4b51a7612d446e8433087e213c17c80e50aca56f44c48997045625f24cbc51127a126260728e25109e10cc21f82f90aca)) (q (ReplayFast.packedGroup 6 0x159402d87b902b601e43fc88310fce024c01980351b711fe69928deb09de393a049c7f909de37fc0498e0e8ff357bc70847b9844604ec53289d7134a15bc73b46cd9cfe13bc74541ab80fa4812091c1231b7a388a091c1ab12da00043418e2d094e397c9b087f90d9a48140a081231c3e129c72f8227044a00bc13287b9044200e404b87e3242a572433d84b10a72043c16f8e5d1c2d1ee63dc8e4c8d9b129c4b68e5f0d9a018402e8ddc8d9b10e4253896d1cbe10fc1908227044a1fe401782651d1206ac0008e2d26c21b7c34187390d991ee611082271c721ee44588e5c8ff306ac0008e2d26c2129c4b68e5f0d0610fc21c805b00fa0c843fc8df90d991fe636f934e8d9b1b343fc87451cd637ac01c95c68ff308841138e471ce600dc72e809705be1f8c087921528951ee671c8e4d006e574ca2441ab8ff21a0c4b68dbd001215940d587b900b638b400086b7010e371c01980970fc204f46e1807b1c9e4c949d88e7e9b87159421f84391bc6056c7ef8e7f13ae0c9c8f541ab80b6008c73b8e5f010201f40d547b98f7200046e593591b7a000471695f31b85372e3dc8dbd000238b42878fdf1b871d1473f4dbd92da000411282211b7a00cc01a8dd52bfa57d46dc933928a2372c6e1819f07321e6c6e94dd59b7a00dc70b8df91c5936f66f880010d0634ec031843f0872088c1918dbd0276050404b87e1027a37526decddf098e1b3495789a513ae36f472846cd82aa1b326f8ce2d1fbe00026f6c0232305379604381609bbf1b4436c8e589bab38bc9928e189b9b12c490482709b9315a44ba48b18a7222c26e0c6b7274136fe06981ed262e20924b6c0011a7625b26dbc5672bf534ee37088a492db36dc45b8013001238b400086b70d0625b4009800900a6393472784e90062396469d86d11bba05248504db7916e004c0048e2d00021adc3418db71b7e25b6381896c9b7f0a1401880131a7636f46f18de5258a37b26dec061050a052404b87e1027a4a4c9928deb27d639fa6dbc0130012014c6d1cda309d213ec73b4da39cd213bc735496d8e4a040c39348b780021b7c452d3531c59227e35a949481a71ad4a114001810e38b4069800109c24d7caf88e2a8f8f0994028802e8003000471543af8ad24aba12ed21528ba043a000c0d31c5a0884113874d000200c401c8037075e1f1c08740018e9a0004341825d113e016c03e88b71ca1227e12e874d0002227c72880610d9e229245bcde50292571c45b48a58d0638b421f843912a25724190489f8e9a57923fbc149012d09763a6800104ba579404195b90d9b05246f2425d8d0600042538e5f01a60144041874d010e38b411086cd0fc64854924825d2bca56e4802889f05be51da366c083012e1b34adc95e48d9b01746f2412380c23862000c0d31c5a048c0008031007200dc36685551c3d1b361108227021e0bd471e86c1098900063418e2d0442089c000874d0d9a0504084810704ba0b7c17a8867114a4012366c74d00021a0c7168e7700c6025c3f192150d9a097629c825d075d1b363418063012e1f8c92492151c5a1c0c1108227021e0b7c17a889f0fee38f43608724800338b438186830026013c4b680010a7203dc366921504ba1d341d7496d80a2013c009868305be03d43669249113e385a366c96d044a088c3f1886b012e02640a481df1c461b3426785a9240a07546ea81e11bad25b6113822300c6018402e8e4f1bc60c7c09a400180a2013c02986830442088c086814112da1f8c04b800100c6018402f81df1cd237fc7208e4f1c1e1a9ca4a8e9d1cc125b63418e2d249225b46fe8e3d0d5209cc39483730d7e39d24b6d2150fed22963ea889e8247048c0aa95e4835b004c902412381a606b4af686831c5a08841138063012e1f8c90a92490e8622943fb8e730246155444f88b185be043a452c0531ce61fde35384b28f8f0bd480243af8aaa39aa0d6ce2d006200e401b8743024708841138e731c8e155417a810e81a7048c0698009087e10e403d8323010e088c6d140d39c5a1c0c004812300f201ec3fc868301a606b41d78e7b1caa384c4578e9f1d310ebe3fc812301a6002402d80130aca1a0c1d788310fce025c0008033006a077cae28db8875f1a0c3fc812301a606b47168703001201e403d8e9f075e393c70793071d050ebe004812300f201ec341874d1ca238444578e8e835b002403d805b060a06b473d8e4f075e158a0d6c00900b615940d68dcd1caa00cc36c943c835b002402d85650e9a06b21d7c00900b6159441887e7012e00cc6de41ad9b92394401995c70ac5034e0698e8709ea39da091c7f9024606b473d8de30d06371c7169289277a1f8c3f7803301761b0c00480130aca1fdcaf641ad82461fe4004805b0aca1a0c0d684f50d9a0ebc3e38033012e4abc3f187e10fde4a4c45888a50e8637b2452c07f1bae1cc43a688a49163002403f8e2d0d86004c2b280bb0ad215bc4528e150fef1c0c13f82df0fed229602d88a51d163a3c3d98e908f8f1b3427a86831b6e38ec3f09293099a15a46e443af89ea1a0c1d780331b6e37047af8dc8875f021c00480850d9a13d402d85650d06189430f86190c46088c04b87e1027a4a4c26785a90f8e37749929341249a0e9c0eb8df1012e1f8409e83d5075e379c1028dde8f8f13d4004805b0aca1a0c04b87e1027a) (q (ReplayFast.packedGroup 6 0xba92ace83002601349128528a49b0c8c8c18326a3d718643128e490abd4746029852a85b347a416c8440a36f11b42348c14a3430144a06518380f64cf288ac23f047a013c9705021a036408c3c59020a22700a409c50a188820df417c4f7d86be11027b0c68b0d0e1e2274ecc5f193649cc5ef4e7388be39ca74dcc95114a2dba74cd26d235e01e409c4e95815a1492748c05309893a3e01281d89d170cfc6834e899d3e4cea742c3531d093a1e38c90849d0b0d446414e838a564f5c2904e7f80ea0a5a73dc2d108be00048e882f89cf3045c325824a9cef4cec74f81109ceb09dc17e4e7385f639be1be84409cd3195c24387c09cc70e3c17e4e618e6e1a8a72fc77d0d4539662038c6c9cab0364729c57f2a81394616a94409c9f21642454e4d8c92092a723c46d0495390e231810505fd390623f84409c7b06bc32482489c7718842ac4e398e32554a717c6352b0d385e16891a08d9712dc3654e15a39e18d48fa95869c271c6c8424e1186ae0e7a707c4610479382e15b94909c132834a9a4dff8c8656426fec06126d137ee279936687ab13cc1ea472f802a1cba6f8c4812ab937ae2bd95a49bd31924adb4de788c253f26f1c44f29ad059e01e81669bc30114a00459f808612ca10ec1731ef9019e0338f6082d708740b5421f8946167a05fc21f017d0b3e13082ce8f9309843e44daf88a636ba478c45711e1377e02294489bbb01bca494ddb89fe4d226ebc043263d3756039949e9ba7118ca5b4dcd80ae51b2178c05105e1372e15693909b93129c9804dc788f2475a6e1d1150f161e4c3c89112913b088444e485b8446216a2a8c6c30aa11f9636287e49b83129c72f4dbd80b24bca6dcc4792b3136d6315858d0cc936be31995b29b4718bc22785ed0cc62214ad64d83a4964d7c17c4d3b88ae18d440591ad046253e48dd4ad98c9e4bea452c63311492926231951a941b03e4aab49d78f8a04424d2c6410c5e198a0d0c1a10491004605d803b0021268632481a7049125d60dd847f07b124a61918327018253b247ac45f29a20e72478c635046522de3b48376916318ec11f48a581ae08ca2a8c05105ea0a0a1dcc54b0aa2189a1dbc3b9084a0eda14fc29f24d9158e03085628ff349249e647e580ae13123e3c51d27511ee6039816d03f60762340c225044e1f1a2bcc6bf26410396009923e812701e409f4001800236940728093087301c492a4093887210fc71680930af21ee403a832100ee1a0c3408e791bce394c18489a11d091a06716809301ca15e43dc807500e601dc0a0861f0c46024c2ea8439087e0c8427086831c5a1b349af86811cee1f9470885af18b91a0602d84e10d0638b427585031bc6371c7278e7b017657cc3408e7e8f7313848db80091d1a4d7c91f86cd9c3e38a42728e228af3039404986830af246dc11282270d9a00bc25388a512e91b3621c82672b5e259470c83091bb115e621f861f0872188c1118077014201d4039809f0642175462a8ad9116d03968db86831c5a0894110822701ca13843dc800925a6041c69d85390aaa0b7c2bc8267005e4a3c36688f08af31ee4004822325a21ee400491b71c5a34ec07284e125a615541138221020e0b7c29c8683087e089421c83210d9a1fe42bc88f511ee00ba3fcc68301ca138471691b70f72002496985390aaa089c110810705be275c4b68517134a39ba366c7f912da1b323dcc0e509c246dc04986831c5a187c311807700ea028c03880730baa1ee42b292d31a7615544eb80048f7310e421f8321044628e44fd8a231492069c45b40e58d06024c07280090aca10e403a843f00e20c8451c87b900ee24a44588a40916f382c1848dd691631f9427685031cf11ee607286831c5a57cc0048071087201d421f83212b9e22c2072d1b7012638b4110861f0c46089c0838d3b26be0b7c45b8e8d00b601dc03a807100e6175400289d701ca1b6c3dc49d7844e088408382df25a614e4341896d13ad22de71691b726be22dc058496d8d6a25b245bd1b725a638b41138221020e1c8416f805b00ee01d40388a0d0f710dce35a804506e5024e45b809300ee14548db8dfa939703f439248dd834a381a049c0011b4a024c6d18e2d236e360c004935f11ba388c71289cb0ad24a3c6ec49cb844a089c4e589cf005d237646e8e7709ce39aa6c1c0931b061d3473b4d8380e237643418da3012610e403a843f00e20c841118d831c5a139c2768e6b1b5b1b049524093812638aa6d1c0930d06089411384e1116e46dcaf48e7b1d0e368c6d68e5504ce00bc9478dc91bd136b66d18f5f251e37a26d1c07500e239547af8de89a77088411382f5020d275e7348e6b1c9a3d7c6f049a58e9a39aa4b6c0451b9922de0008da486e74c7c1b99406914b389471185691bb1024e00086ff0a3e14643418d3b01261b6c45248b18aca28e23dcc683116238b41108227020e0bd43dc48b18c4a187c30c86231cb239cc7458e7f285a49323dcd5cf087e10e419187b90d9a1fe4091881f027a4c946f5814d1bb91fe6735814d1bc11b36802814d1bb5048e02286b504e1024e6d78db11b6a36b46d484e32589000671681230002024c3708dc0812738b4000812309c257cc09188b72bb61fe4366830b01251fe672784ef1ca1024e7168123116e1b3421f84390646138400080870d06368c9af93390012) (ReplayFast.packedGroup 6 0xa02b32c6b90df21a4c3b656638e2215723f9d65123b90dc640591ad238a0dc48dd42cf8fe60b3ab30c6e12305597e63b91f3102e585c64d565d88d2122a8f9c4570c6a202c8d691f286eb2034409883f11ca0dd43d7826d0e220beab2dd46d23ea38e271ec4711c7947ce47891f30f5d5966ab495130f81595e0d98366acab01649fd56538592212a249c4770925594647187dd1bc5593e00b801f0159593617f82fb2c970144a0f55efabde40bab24c61d0ab5591e028804f0735398639a8e60ab7758fcadd810aac8b4b4403e80710a49590e0098198ac830c9c191807b25a158fe00e8013021558f6014801b020d58ee2418496ac73588c025839aac6f13846ef4295852a584ab1ac6b90ed658ce34986f8ac6338545b7562f8d7a1ae41d0562d8352069461c562b82f60902b14c6990d221e22b10c7b32c41589e13482670645589632987c0ac470e6cb00827eac430c641ed561f8d221c9ab0ec1cb038a00bab0dd6112c3301fc190561788e239e2b0ac04f00a20e82b09c35106963132b08c3270642583e373933cac1b3b2c75f82a71d79582e0098138ac13195c74c5607802a02b2385c0c70e15531e3bb94c6ac0b168c31356039032201c0fa528988c2088431d93cf113a1cbc9448e0eac030e6c363839e9c830d6c72055ff80920662307c07903a507e6205808b03f1096e32a825a8b73191c90d88910aea183c2dc51c3a38646eaafec53b1bbd57ee23c91aeabf3102c0fb55c98caa073c12d47cd8f9a0262773c47923d93b5e7738ed7057a3bba745d5c91d163b02afac65723a557ce36d95fea79b20d424541a18c92068273dd3cd1cf6320aaf7c2a7202957b6038807506414bae0df92eaa75b4eb4641840b1651578622f837d2bd9557622f82772ab9564622f82772b7939ee1fa840b163d0a5614a84851cf551b622b88a49d170b1415590ca9cf70d4c14a847b1d15265e22b91c4852b3a1414a95f3132e099caf082d108be579473d86950dce510449482f9071e08e273dd5f32bc20b4414a9591081a265c8c1899fa67a01d46cb8ec702923da214ad5ef2be6265caf0845f0282267c373829525ba4b448f387111cf5267eaf095ef028257cc206899705a24cf4926802300ea57d4a36929529ae267c6d255efabc257bc4cb51fb8ffe460c1294daba3f636cc1618daaabdf088c16894d1239a51cc8c1807f1f6148162738f12932f57cc20684132bde5784168832123fa117c0a087350e6e481401180792bf2265c13c927d26a60bea4cbd1fd252a265c97d55f997be31dc5718c9b034a16247e255f58026007422f827905f60be43918108a8db2f7c63b8b6f193611c422b8e7928da205a902c2d108be04dc90292d100520be413c94d69def3bdc1568f2cabdf57ccaf082d1064204c4099822323fa117ca689441238e47a4739837d26a649f44bc95ef2bca00baaf9d3e52bc157c61ad83d8abdf0b4422f897916de535c9808e9aa51f115c947547788ae18d4a3b55ed85da1102af0c33f2bc157a61508ebcabcf49b403c91aeabcb117c0ca80ff0471578e05695db009208e2af0c35118bd577e1859088abb7011c05655d980e6074a99ad2952669574e21d82f8ab9f01c40588015026950169869404ab9b169c31355cbab960aec1578ffcab973afc1518ebcab93572415882af1d95572680d82c71d7d5696835906d0e7641a2a45c2872b493a6e22b82291d3647d4a4555c78706110291ac0712469571622f8277032a0e6aae0c07303b151ae22b946aab7b011c17c48f584f223d2addc01703b156e603a8f82ab6f0c9c19086e72b6701d499e55a587ea4052919c0752465535e24294d6ab23117c9598105071e0be2ac3c483238d557607f82f8aaa755a490f829700fe1762a9bc46907de122a947d1c5237605ec94755358f8a40e2a8dc35d02da0e6aa87c43b074553f622587aca9f31e143e054ed837a084aa6cc73724d1535e39b873525f54e6e37887a692eb1204207835b037625d41ee86eb273553462428737064652f63758e689173121c32b88b8a96f01c403c8210a93f0814936549588da39e2a49c1c109a61762a48c26b260d522e71c8c94a90b150487954778f5e47d4478546da35a202c31a88f10f5e033c3889416a8d746b4405845f0c6a34ec47887af08765362a30c2d5088151760dc93dca89701c405852b3820a4aca464c48702262322a24c2172a6e084aa21c47304955106112835d238d50ae31a8457285608c29a8c13326a150d63e2933a9cab550c4288e549c9b04542398e4ca73725d40dd939b053550b642488e4a85747d48dd5423a35e030474c540780fe0a6aa00c65723714fae31e8626a7c746bc0638e98a7b31dac1cf53d7831a065401753cd88120fc458f53bd88da10246dd89a0a75b101c2048ae29cab18c438f8e54a7531c0c17d53a18a663a629cdc07b1f6122e645c807b11914dfe343937ea72306a40fa5385819e23c29b4c44105aa1ce216cc43b086210fc16c5367968206bc5665361887610c41ce5351826200ba990c18b005d35a693691d503b1305658f8d69034e305298bc35f0ec1337e38d8cde978318c431a8bc0a60f0d7401753018e4609e417d52fb88be471c8f4835f0d454bce24288c8a5a7115431a8e2f258747d43d752bfa34e092a959c63b04814a3e3b183a29cbf1e0c72f5289831a))))) (q (q (q (ReplayFast.packedGroup 6 0x1aecb8e573b822a5b228fad1f52a85268623689a0a34b34ec478843b23494a76236929c94d329a45135443822a510a26ec08109b95ce600e8013020d428e8518664adf31914404880b234e22a4125814d0cc93a462aa8e909d4f0f5c2e9470fadf23a9c0aa8f6885b70b6c38757379912178464e56f7ad9a3c2cb7b8f22ae6b114c1185733886a10b41ce5731804a005c085572f8a823ce2b96c17103315cae15082b71dd50c561438314ae370994b8d57298a4a129425b86a2ae4f11649655725818e1102b91c43b06b64932b90c501226939061118e40ae3f34ec454571d80a6130ab66d6cd227a13a48a9571b84d20beab7bc4e71e295b3627a850122595afeb6696bf069a5bdab5fd6bf14455c663888000a827168ca0957178bd62e02b8ac62b15314f662d293d8ae27550c51257118d721af41ce570f8d76130ab86cb250bca35fa61ac5e318695c2e2309491073e0e7413293d6ae1318ec2ac57078896570ab82c1a321295c0e06b8b44ae0319143ef8246adff2f9c6d78b4c97db2fb438f8c2cadfb03dc01756fb8d865262a09c35d282556263229589048d29a652f8e3d14d15be60a4814d1d8d5bde51283412d995bd67348487275649b2b79c3a1073e117c13f5285a50a416aa42d485220d4c860279320ade3451c8ae84f51e355bbe24087c0a9a7117ca6956ed8d8212f2748c6c11d215bae21a842d07455ba602483a286630cc420383f117a1488e3229222a85310b41cd4f9b8bda3e6a865c0772851428e40a8248a12b1914ac48248a123036406a8b509f37178c59e4e6f871239ba776c35b1f353b667b092189daf2b541f88ad6858f3bb41638ed9054e0afc76b42c79dda0b1c1588ed69db33b6415990909ddb3bb484a82a305763b5a84ad0cb054a3bfa776d0a3212e0abc76e4edbadd23b6c15382bf1dd93b6e76d82b321295ba685b8f23054a437ab73c5cb24d95b967508f39029e3b1a750c15302aa3a82b71c43b08620e8ab70c5e31afd543e26e86930b4d4b6635e86b925b20bf417d804f2a1d5b7e0de85f70ba957c603c807b2be15afe1a38bca865b5afc19656dd88c20884983d1e9260e1102b6dc07702bd5b0e1868309203d5af62f58a92865b5b0cb5e832d18815b0e6528c5306862982b5fd6c32d7d5b6634986870ed55b5e2f68ac88eb31d64abf56d5adae5b5419d834d17995b5e5138a2d066a288ab6acbf1066e2f4a458c0fb11615b4e8d69542ada3191423696cf8cca205412556cd97a62f9c1a18a2cad9717b459256c988e639c2198cbd307ea3032196c32d066228faac5c64508da562ab63cfc71d9207847d25601880a0fbc51e4755873e1d549ecd60127b15b164438666ad7f5afc525834114715b0e1a3833b069a30eab60c5ed0f4916d632085b49d1f007474755458e3e1154aa256bf865e0cd451b56bd866e0cb4528424d8c9206bc12656bb85fe0154a8156b9a8fa553497b855cad3f104405b49bf88ae202c8d688f1137e033cb4f56518c6a59448e743759d0a11ec90e8374ad6f4bdca568238a6cf11041dd8320982b4d9c60a56b58e6e1e22729c7691aa536fe01c8dbe9043026441082709bdb394c6f686a2ac5b01e40ea4135826a183a9b3d62d26cd5aa607f818f04710f461e896a89d473a8c7a981ef1e61581e0389607026d582e00a960aad67080493656b1802a004c09b56afac9e5702b56c04b015904d6012801f026937b66f6802902695aae3299574ad5305cc3aec75d06cd0dd61a88374ad4f086410d8b58acf318ec0c79678a567118c95943b3834a0ecab52d5ed01595a8e37f907cad4301fc918568983022f1ab43cf3525ee3ffab18c71b2c610de62228378acf3040411d565f88961eba9d0c61d274158c63b487aa8f6311443d853dda35a38e2948d177296245e266fc71919bd0dd61ba8e84a3ef113cb3c4e9d85f21c0c3618724916f09b445b4e9b8de24172729c027004204d23f9c025003e04e21bad6310fe6116c1ba8b6f17be597c5b78635052a31b423d968886eb58c43f982d108f6116c14a82230cae47a45b78c6d12f20dd463b876907d63a6c8fb93e510b649b408180f127ba106a1bac29518da2dbc23d963108b61fcc168822308820d5c32b91b92d0e2b8c1f2818106e921464288e528fe71fcc74e8b6e8fe7317c3f98c7708de0a546368c7706b2195c5b7863508f649b40d1876907d64774a8088d90302210457183b51b721ddc65047f38cae2dbc31a829518da46e43f951f788a247dc17f883f0e22237c948569f8e220bf29c8c5e92721596e22b965aad3b47cc42a569b8ebe168c1b3567bad3659ec69c569b87fa0fac6ae569986b20ddab4bc47d23f95a562d28760ad273cd40a9902aad230094084568f818e0bfab46c4511c715a2e1fd93cd1bc50dc61b88e4ead135a1c20887f38fe62b8ab43d1ef2c615a16296857f0ae947161b083dc86eb113c31a837523895a0e31a87f2ad03069c0fa48bb89e61b6445d567f822e37a2b3ec6331ca553e624094f8acf70fc469655c988fe5722b10c43b2c410ece2388841234e0ecc122828502260c82b3cd1f110aa59de1fe848a86e3115c1b8470b86361c2ab3ac04f25e159ce088933b23323a7ab18d63118993a7614a8c6d23ba23648d38e9cace31b0cb33566f85220c82b36c2d123ce0becb35c0512cd31af414056678096) (ReplayFast.packedGroup 6 0x5f9e321864512b5198633088852b595f96110863b23a55f8e240865724da4cec1e580b6a2531da489457e1902a5d62befc47b08815f762be852d29715f66016801b08c65f62bedc0fb0ab55f6607c97d7833a08e2aa0c57d2a815f5624291fca473103491c57d388b25f0abe8c7391cd14cce016802307964ccabe7c6950d3e1e24be6c4872b315f2e32b8626af9308142ee55718c7655c2be3c4e91d955f1684e82ab1dc54f769ee88a8af870d6c206839eaa6f112ca9b57c186b6103423a83d8af7f15ec93857bd910a199abddc6f32d81251e4848947034e24724a2c6cd12895ee61d1820b07395a163668936ab973b541529024a02b5a1490d88088ce7572c80a461f8c3e19cabdbc13725b925e61108978af6b467c39351898f86556a4c6c7190e3626328bad1750e9a4622bd9d7951f8d5dee32685d4ad9b1c9417e54a18ca61752a3cc47928f10d56171835529414aa623b92a890771abcbbd406785ca019a1aac83b06a944beb6684f30a1213fc89757a589ca13c4786579f89fa3c5a851c64508e2428a49fc6cd127d5b7e37c8520aa47120c8d752058b0a24fa483c6cd0d361a3448386370c721c9449d871920be41662be893e920f1b3448397a09c4718dcad349798c725e82483c22112891b3625384a5120e25e4a9190590d9a388c2718918a0b3416425484ab23ea19ac3368626a3eb129c8fa9792a0b3548c2539059240a139448c9072aa475e9425384a5209240ec70f84eb2f6a40fa4bcc90709c2129c252952323ea5b7c81d904109ea13c4761903f12f2199c45491ad23765e7c1068799204d5e7e011801b016525e6b6f84a5094e40ec48391f5208213c481f84f51d861384011801b016612941069027058625e2b6fc9072a4647d4b6f977389ce4172b6fc90723ea138425380230036413c28084fd1d8a4134b6f978920515b7e346869f0ed6241c25391f5209e1e6482a5523920e548cb31c4a7094a598c81d84ed2081598e27184f9209d548e8fa8906a40b129c252904909c641628fac4e10d2a1a3437b50938a0248124f5c3fd2b8527968fa8dae8f9f098413187ce93bf11ccbb949d38c6a548c6e84907922627dc4f2890712333894bda9066920f08a4016801b13a6241c25384a50a4602ac0cc85212dbe279482d89190d2a129c7d1904b03e207948158fc526a64cfc82f90170d5a01bc36c85e92126167a483d79f13be596c483491393ca274c31a891313d6277c252966293d75b7c4f588a9101646b447885411ba127ae4f289d30c6a244e33386650c7e19143208643094e12ac4ad89eb0bda244ab6fc9e52f49244eb6f8912af5b05ec4cb57a5894a40f24f2c9d32f4a5eccbd689e513ed5ed6336866b23a55ece29c97af11c61f74478853f0d361a34252872520855ebe22b8e3893cb5ea431a97af11522792bd8c459092d5ebe40591ad094a5ebabd2c9d32f5218d425297a52f5a27dc4f288a9101646b4bd7c8f11ba2033c388855d13b527962ef86630c862792bd6c9df2f3f18dcbcf57ab8a7e410abd4c4a7094a1484bd3c6950d1a1be24edc5850b1a276abd2c53d0a7651da4e7c585139d5e8e3b1817b28555e8632791d293ab5e84bcf863713aa190c4e757a18c6a1294bcf863713aa598c331579f89521294ad3855b0e22033ca3b51d1808e4742410c6af10414f161e093c48e0f1c0c3838326af3b06045b553a380ea4e8a725c063006e392abcdc2012b815e6680382b71d915e5e22a871b0c5a1eba25ac53d09695e4ebc9906920b613b48265795af2a3f0c2d89056af2b16bc2d68fd0a497492c07e947caf275e4c82e84f120955e4e28184eb209d5e4615c82b5205d5e3e15a9104af1b1bcc3788c8cab6b01646e095b4af1722a48ce51d988ae47646e85789841a02ca70dc0731c3550f6155814f00c250f2bc3c063006a07b404c544f80aa513abc2c86909950e661cc8550af07508cb72578182da07fc0ec577f8102172428684d8aefb00cc0a8809682471724a5240678db20a84033882902455dee1728270853f0f1c14f57798b1a1c64436577788ba08e2bbad60d057e0acc7fe57738b320454bb7577188aa1c6c436576f8c8a18b4b67576d8c8a21b2bb5c45b23e55da608b85872da15d9e1f8965caecb194423c926caec700e435684b290430b9415b8820ac970e44b25536988be471c9b4538d80e601249c6576181f615721b7c03d06de09d2057c071015d20b601b882caebf01841558096a5931b6496450159ffe40541528ec0aebb011413a4a8f8b261664547575b80ea0a6ab21c01f2c855d662f68666aeaf06942389094aeab18d432f92112375598e454880b235a23c46e880cf2cc55d4e4cb92b104915d46241865718e249b40d99350ae9f122c9378666ae9b1b7c26b574b8e861e92b3bc4452ced5d2632085e30cc55d1e03d92609bf700dc6fd472f84421cba126c47104992f063168bc0ad2b116c7c255ad889e56b21b2c3652d295d1621f80010e2210cc17f5627806e4012187c079061d516602294589253589c494557b889655eaa84c4632a1131d60d18c74a6e701e49b948c7893a231a436c62d10d94f3622493ccae870ae415090d891eb1ae447a4f0b9e1613e479157418bda2aeab9fc4550f5917862f089d293e30074009810e8bc317844f8573d9b5e32f29e6d3cd0465504e0c59412ae3b)) (q (ReplayFast.packedGroup 6 0x129e2cc8666894b3e1c45443cf888a0fec245410b89065302014c655126d006e483801b0f8a042c34a868d0df200a4845429d857636fa016c2c520f900a63a1907c8047194c2e9401b8046006c014402392a618b44fb401b88f60a74011869b0d2a1a3400d802d23da1be4140927d124603e4aa396cc805311ec4a989f700520f3c32284a512390f3e23d8029094a0f3c48e44a5853a008c34d868d01f2551c8fa97d92eee1c9473143cf879e254c4fb8665114e469c23d8029021624242f69757094e044c25286530f821e143668932894f0a7408592dd2fed1296b8086cd128d0f3e011895313ee276caa388fa805311e414e802308b612444a989f702165ff47348657095649b499983cf00461a6c34695470e4a00a21e7c10b127e24b448487330bda41b2014c479053a008c22d84910d1a03e4bbb944f05f9008e01184a708f21a6c34680290e4a0f3c25286131d311296afa84a6879f0a7422d856e8047008c14e919f0949008e1e784a7053a467c22d869b0d1a008c0148c7102721c942b7d0c327c9129e085829d0052008c09b92dd12a627dcbfc84a71ed241842b7904a879f1a7c638810b0d3e088c73483cf0046444a1e7c29d08b6042c34a802305a23a541e7933c8d3f0a74085802300525edc4a9869f13ee24b4484891d127e17b42398dfe927711d449d495b881a496a476c5ed12c51a7e34f802d853a042c34a802d08ee0b44711924c805b00b4011801b00524f7a34fc4ab02160a7474a892d02160a7474a869b0d2a1a3434f8ded11da042c9028f7091db23b408a895aa40b1ccc49f4e9588ee47f2189d02321120c4c7ba4ddf81f20be25dac1a521452756bcb898d91c6221cbac493b881a50fa48cc8a9235a5e5a474c4550e365db246bc8d7214a0b0476f48d7856a0adc78046fbab96404a37bc8d7056a57ba2f0c4132afd12ae0858e690cae5f3a254d2030bc6539a252c6cd11d10a7625585e1094a129c14e80ab2f4e149214ec6f70d361a3425484a5053912ae37b869b0d1a12a425284ab053b0a74b1e44ab8df61bdcaa384aa8df71bdc4a989f70df6246449d97f89233254c4fb86fb11f71b3490246fb8bc23a5437b89190bc2138429c810b0d1a129c00d84a5207a412c830898d0282377c022885d10ce4a4c3f493951ed2055c76380631769178637b86fb13aa598cb1e97e512a627dc47d905b0ca61782b31d5472d09275637b869b0d1a12a425289d50e4e15624eac6fb0dee18ec4ea46fb8d2a1a3437d96629233129448c855cab4f17b4331552388ba4ca291cc2b52009263613f90048def5e9c34d868d0e521bdc085898d22e745cc3a19168934f0ad477e46f78dee254e0858894920703f42ad48f7af6a1c92476c8ed11ee045c4a948ed82420464476456f8ade256c4d381151205474eb9590049ddf0adc15082b91ddd430e23c82230d1a006c16882fb1ce60a0282cc45b3005388e20893e4939f044c73849798c2617724b9c459247125b686182ad213d258ebde95ac928b0b944b64937825e548a493c53d0a763cfa085c6cd124e27dc08597f9124e27dc0858937240a24ee25484a52dbd24de49389f713b6042a493c10b12f2249c36690591275249e711869b0d1a1c44392863700025e8237bc9db13ed042e4a2810b124e1bdc25484a52e122634842410b924e042c37b89cf0f6e24dc33687c4926f474c71695a71319249e37b89198d361a34393410ba0ce1bdc08587c30d1a1a7c3b5869b0e4e27dc3d989cf0bbe1cc448c871b095524668418667115a23043a7878b210112ae366892682171bdc34d868d09521294085829d8e4e5c22085c979139e042c30285fb08ba1a6c34a87390ca6273c25384ab299a4b2c3d997c8821711ec8fa84a7094a25e44fb86950d1a042c11089cf0df2149422e829d00361bdc13f9005126e177cbf397431231042e37b89cf003600a4085845d0d2a1a3425384a50df23a542928209047124664b1927112e51bde37b89192f521a6c3468725139e25e4231847b0d361a5439c822105a21104c0286050d1a5ffc74a5805805a1a7c99491ed06cd5ffe23180f904720bf4a2791f492331bdc4bc89128def246437b89138f8a419a37bd7ff090a2464c0286950d1a129c25286f712261be4292491388b60b44346801b1226055c21c82f927ca39bc140491388b63894c0146f793ee1a5434686f72cc6244abffc69b0d2a1ce249bc69b0d2a5ffa489c913126d248e3668922923324644e74e958d2a1a3425380230036129474a58058d9a23a41a88922ae5f40f4b97905e9d2b1be474a5803a5520a749f25801884238e2bedc45305ce08cabd4c4a9094a18ec082855aac7b1a6c34684a52c7a1c9c2ae56df8c765f6a8fac45d0921273ebd486950d1a129c25296df120e27dc8fa89ceaf531a54346905b2f521bdc82e90670f221ecc8324833a02e1b64037883290df21bc96457ff8e725ff60978c70aee7112c71c46618c5e19828d4c9a12352570ab31d663094e129481e9773209524263668908aff7069c7e257f98b0a166448149d58bbe275449b57f7927e49cc496c6cd125923ee2cc859311f52a3e2c68a8eafeb13d478457f390f622b2bf8c0cf1bd55fbe440865ea4df49bc24557ed8c865fae2bd8664af9f46e4be755f5844657d2bc7c2b92f1d2476366891cafd3197ca6ad4d51151) (q (ReplayFast.packedGroup 6 0x9a447789610d1e117c00c48ef869e0d4c477496188c6377a34ec021130a0d3c4b0468f8d3a1a3c134826505f2272cb8d49ad807a57dc1384999ad863dc41858f6292bb0a8415c90ec929b191401385990fbd247e23b971891f3193c3df46a18bea53b234bc20508390e6e09087330afa3e4a180c201041a175a015c45f073500664d68019123e27ccbe283fd0c5e11248ee8f3312fe238c4ae8469110e26d4ba4894d13d90066180891f0d2e0c04347801900561a84135826503321dac1d1845f11f1264e224897e92d31f64a7743018602247a4a5c78926750c0618088f98692264a180c9690c6a1124134826511f225fc9e691d90ed2033c388830108be26b247cc46d11f20d3c4a548f988d611a4a708c71133204bc1a988f892d30f9420383fd069225844b4845f21891a5ebe286972855187e30c861ea18b09ac132839d2f460e6a84fc2a1057243a248fc34f123d3cce3168ee588960ff48e54e7d8c5a260472dd2112e9137be2f9867685cf5fdc79f82e705ca3cca4c1c64524e9260631694fc92ff470c24547a38bd21ddc3d1494d88fe099c13581cf257125063218662922b1914317848b279a214c06791a70496044c0ad490ba35a5592469c6450bda1db631686628d2f24544a089ac85c30b8442541098916234c3d2410788aa5de2013c6452885008623d8107021209a4010802b04d6009c20991a308b2242c4c18441044625340e988dc804f0424772868f04ce006413480210d4209ac34b84410012009c3b68157064225fc4c08e5b061237ba34bc48f0d1e099c35082650eda26048778e7d2189042634b868f020e1be413382650211041e38d81069dcb041cbba980508b23b9434782670d4209943b691e912c20b948624ee584ce09944c097f905ca3b94155909eb00b125cbbac10704d209acc02844104ca099cadf9774b00b123cbba826504ce1bdc34b868f0df15f163b489acaeeb1c6c4b051e9aeea5f12083c001020e47a2c01d0bf055a4272083c1070e4f1a5c347826704ca1be493e410792c2117422c8443123e25a431a8107102623943b487b0820f18d434e868f04ca08cc39397f6804f006401080270442041c004571984d209ac22d971b2e321102bbac2b705423bd24a0c181128153c631b94f0ac1b5dd4b06901b054a4022bffc62d2e9126063b48980aff31da44b4414382863b52bfbc2e705c6402abf9cecf0ace3b12bf3c47d05a20c9c110846308820d841b1890701da03fc01757e58afa53ca8c0d35118e1449636f93b29523164c5485111a30244443c69124a3031e3c3ca9180afb31c6c38c8a54af9f16642c28a08af9316142c68b30af7b0c9c9ca832090db161443657b7a4263a52bdaca7f0af629f2bd4c29515293c1ebd28f06af4f1a8cabf86db0a41042637b8960803b00740098108a37b06bc1f5877708e246f26ddcdbb04915c2e00e80132e150e7e1ad840f073d5e8631980d7279940b681b902d0f2240babcec65129815df624191d6a02b4054452575f834e179484a5751890604bc129572b890658f2b85c65127f604ac12a57098bca198ab80c12700355b7e22e8639294e5b7c11e56fd8f021dec35156f98bca2692b6fd7652bde371a483c2d1120d5b76168922b120f0c848f3890705f15a2e32787c308f61ef2b42d1a7232959bebf98542acc7111431a968aac7b19448eb801b24d9580eb018248a353102422591a8ac3b469c939555b8c72556aafac4fb10bd57ae1e38e7e85e70bb41798440abbb00dc0aa84ef2bd521a636c95dd10d25d7aaf8c0a9014600ba992c2ab2649575601c84fb00c25752af7c0c1009e006aa2dc4ff28b5575e8d795cb885a08faad5d47d2df615723fbc05d0fed567603e84d8aaff1c0c37286a2aa5f41947ba814b1da5539ebb7842110d9535e46c88e3234e1f741258011932e004447851d5890e4752a60c6370ce952ee0da81bf126552467768788a3631c1406285368037006c8d8547f80365d42a2ec01b2e1550f600d9490a60f006c983541780365b72990c01b26414f5e00d93d6a7ff006cb0e53fb80365172730c01b1cc14a2600d9288a6a3006c9a853df8036535a97dc01b25f50b6600d82d89cbf006c72f4929803624a2340c01b0d014e5600d95d69493006c5245373803656aa999c01b2a5d382600d8e08a62b006c9b9530b80364c522edc01b0bb54b3e00d92ce8d47006c351402f803600ba902c4fb2bf947e682790550f3240a28cdd0750e7a41721d7c14b075d457e02a93fe9d033a04a3f5113aa56157c25f50c3809a12fa14bcf8307ba0a5a845d4bb0ba93e1e38d8719196522ee0f988ba9eaf01249714f538d6e1c9a7a7c0752749398e37095b290bf059c42f977c905b01844164e4b89de392a6ffc30b006650f26f6c17123aa10b411e4dbf8b0e466a4fbc46d089218bcb7c823293b7006c23e82d106b64734a2082272e8a591c01795f12cdd254e23d9624928f10ec218839a927f0164a3e941727f524ce00d80eb2df924b600d80f323f1248e4918ad707fa2b4a491c4030812318a48ed79d18d12426b868d80920f006c36195d691f7006c34080088d9b005c98545418d9a15047a9853b1e9d150629f854122691b368af8f570a7a44fa34fc69f1d960aac80d469f858a0ab475f469b88da425234ac5b320991a3642c856f88925d9a255c12f2b39) (ReplayFast.packedGroup 6 0xd8401792611c6a503c8088e0b20e2000c82388cf0252475402084c709ca17646458d4104de3352001c0371da64d9c83d800326ea408a001c0e100064d9c83d933920e200dc769851d271a5e542ec8fd10ac64044a289037055226d2070c0370f8e3b4a01bd36720f609447e8803720ae0204929403780064d9c83d80372022514481b8e3500ae09447e8943920460abc030825f267241c40f9826502f638cc24f84f304563dd4af7801b1e8602e401994890f9a22eca5187e30fc216ac3f7813d26820eac1d4816b28d214e4832815101c2038c22982cb085508ae01b901126ce41ec71a800300ae09447e8943920464ce483884f328a240dc15781f304560524a47883084a3000c9b3907b267241c401b901128a240dc0f980870346085412885d92f2a0b04570425180064d9c83d9339006e4044a289071206e143ca2a81258f36423201bd36720f64b1415b800326ce41ec99c907109e6018c26380370ac6408c0928fd12f2a07a404c87e30fc24924949932d09961b4484482511eea15a48324251863e42d441d9082824b158c811826700064d9c83d933920e2018c4a88539006e021c02b816d267e01fc81b802f1bf602e43f187e10fde49243fa90651b9e3dd4a97856904a2049433d833304e1373e13395ef1e863a94a29495180064d9c83d8057109f1aec262482d8ac64042410c56320451ff610687fc8dfb4c8c84143af809a130a1b6c139049e5c92001c003272109f618f8e64808348dc82b4003a58a41940208f7500d21aec7d6814d0ad2000c36d86fd098e38d4270851d0a323b4c838803504fa07bc81180950fc61f849249293099a132c33d979500fe4cfca2b903720220ad41b6400380823dd40a68fad21120ebc270851d0a32400c7699071000607bca1843af80823dd40a6856927f23dd4844830d20460c942b18a652022057c0ae851d2495094627783ae80833eb4020807900e201f403d8fd11da6415c8118563202200d4155884f20e21464a2f404180824d5c8384041a4a6415c02090111d263b4c71a945720460aac7d681ef006a018442794a309e63f442d480990fc204f472890890556018404c87e1027a4d041d38ddd060a4e9c128824f216a016409e8ddd060a5034b34845f10424d8ca11968e9043117c0b0812705d64c1a020c04120c91abe9a2908c8083158c81180411b9e41c2020cfad0ac6408c357804110424fd47694821856e05542828a4080833eb402084e10a3a143c7699057056e05546db937121111abe02086bb02821abc83893f909c214742878ed302c2415c15b81ef00c636dc410908921061c0c2aa87248d5f050428c93751da6058415b935f289a420c82b86af05ca392a3e3c7c72721158e2b18ed3105a415c03b90650e9a4e3c83d4563a5fe411c7af856320f64bfc82386b500c20a848328155257a575472e90890a7214ec16f809d2105158e97f9047105a415c3a485630e86420c182895121114bfe9c8882d258b4d6482b456380c20a842808563027a4bfa7afc4fb20c920b64168f5f1da613bc8324f5f905a3d7c82384e320c93d7e41684e127220134b87482d905a3d7c769482da0ca00dc9c886d900de0a849628155211220b436d87e30fc2492409e883b0516420c182934ea72341ec9b3c74d20c93d7e7af9064a5ff00dc35487e1103e025c1a582709ebf3d7c3a6907a9ebf0a847af8f7500e24bfc7a18047284e055c40f885d28b24fb482352ff85424b1484484b5208e14743a6907b0db60a8425a92ff208d4af60aa882d10bf4af4728429d90be0a747a195ef1f594ae6318852d0c2123363168769119a480a8e1c25504a6184cae5400b8072058c00587f90fc602624f5c03909fe4eba4bfc017002607624b5c04b0ff9259e11293332e891eaead688852df1047ebfe811e8887190c3208c98823f4ae45ed847d2b5e0b44190829123aa27acba2844108865f9c8e187ab18ce2d7c31a864b12d6259c236897f11b2238c47291a70fba216412582490462122c08f816503c6535a4bfce391ba24d9c63247ab88da1da41fe95c312fe21548d68e390f562d9c9b3c711264b0bf4b2a855ca57311f4ad782d106420a448ea89eb2e8a110422d8c7e93d711f4ad782d106420a448ea9333044a110422d844301ea03a407e80cf2fce470c4f592b927fe3ec295ccb4325722f5a4f5c9eb0e323242985c1b5261527ae992947716ce2d7c71c88e510b227aa992cc7b16c64ae638c9476a4df5e3c80251d588fa10bc1b0836326665b728e5d25d2db9470e22f89daa363205c8d391ad114e597c3a58664a1df11244298855234e202c8ca81e5046143162409620a1272834a844f938cae47527b8c2232b0d3d8e27997a49e9f13e4849436f8d660dba728c0612649386e0248e1a8927116c249495b88ea256a705c51f1e9d377e35a975c85b310dc16c4d698a9e46c263ac6bd2ccd27ce3908e5093db579c6b449cb88fa4d9a4e1ce8f2b7526d61428c74933b10d4b91444d889a58c24c2c3f7298d25961fb9390913f00f470542bb8576227a48fc6572de923d635b88f491df194cb7e87bc8ec30d8c3b0469d8f8a49da347d32f2e0231c2135d26f0cc509a6b0e88a680331a7400c845b2e361c44000826904d65f7a00cc0190d1e0cf41a789648d1f00644ce833912dd006600c89c3123e1a7200cc69d04ca)))) (q (q (ReplayFast.packedGroup 6 0x1b4c6ff425180b239b2115c239047610b40f9c61324d900663938018836318b42f586430b025fa2010c6392ad900660d8896f00420b7c00c41b1869200620b5c4611161059e37990e51e4a0a9485e41518b0a5db20a3c8872339050e4938f36826b1c648ec4125ae5e249cbd540e18c5a36fa04ec5992ee1026622f8eec80d3121447c405f9eee050c7a2405da4263a9a020c5f3260500de13b943c8017138c0b34003a722002c811882d006e3b4c001939720e1000e0018fad28a20102001d065288a1b6c84480371da64fbc82b939d0016408c00190470ace449c435921500ba4efa020d03728c6049201bc003208e3d7c00590230006411c02f8041006e3eb40349475202101a603086b5054a3a0201bc04100be00dc81b800b20465144808938700d23f7c8414069854a000c82386b500c200e48468ddb13d6378443381df03d20ba43ea8fd11e8609cc0b6804f2795010600590230556422402f8037206e002c811806100824044a288fad10be4ee202fc00b204620b483886bd2876415c01b903728a23eb435e800b2046000c8239065252a42242b3912710d61cf490a86f92106375c3499281211900de005902300c2000c8238039055e0104808805f006e20ac41892150fce02640ef81ed03ce3eb47e8816d104e4d24846405f80824044001904709c213a482b86df24c900de0059023055e01840019047007200dc42e886725261fa46fe8099012e41c40ef81e7028203847e8930f20ae4b242d4830e806f0104808800b20460abc0308003208e00e401b905700d23f4498790711bb64194846809d0cf61ab4145805f2105027600190470962167c29d853d1f5a420c1cc8f4280d3002c81182af00c2000c8238039075a508433f82890da612c41829089216a420c29d9064806f0104808800b20460abc0308003208e00e471a88a31bba4d047e88305074e01a443887e9006e026404b8fad03be050402a816d033a0e0c1ca809d01c3021ca97409d80f20db409a40698016408c1579341074e377418288a31fa24b242d48069210642d41898e69274d01a60019763208d017e182800b204642d4aef40418016208201bc4e92f0d002e832803700be010481b8ed300163eb4001904709f60aeca19901080bf41940aa8ed2808300dc769933f1fa2017c001904709f601040058fad008602543f192151bae1aba020c0371da6002c7d681ed03c240dc99f8fd0806f000c823800b1f5a010c71a940f202200dc0208f751e8641940a38003208e14f405d86b505c6208c0ae89ad0fe20ad4430903702ce4c1427b907080834dc4844874520c900de00190471c6a503c80886b500ea498437095b308fa0e9c0058fad008e00dc9b8831702ae24a49f888cf015a415c270851f036a41c47e8806d00d100de7ba804700ea41940208037271e415a01bcfd100ca000c8238e35281e404435a86e12b660e9c03a800b1f5a131c271806920e2147cbc48037016501a6bca88c6806f38d4a07901100163eb43709037042600dc28f91b5211901060238003208e38d4a0790110dc256cc03a800b1f5a4cfc81b949720ae138c0019047056a502201bc003208e138c15a837280171b841338e35001616a401b8ed31c1601d4ad980491c7e41c4930847d2f2a05b40fd8e1b1baa0f340179315235e0b5c30e8441019a08d493c4037a0ca000c8238e35010e00e427d80371fa2017c020901128a2457ca31903700f642340f3952f0d6202543f192150962017629d853d210637e47a14041856e002c83280371fa2017c001904709f600e42d480411eea4dc484481551b6e488482b40418006411c27d80390dc2052c04b87e3242a48149a99082806f002c2d486e100fe00dc9129056806f38d403f915f20224cfc81b82c102da000c823906509f600e40438267098e018cafa829d1e863dd4a97804f006e025c29187e303fe1fe2005c003208e002ca28901120ca0174ba3926113923dd402d807520ae15a476984e9099621ac90a9205008101768328003208e002ca289011008a4cfc7e8805d1da64e8c270851720ae01b40348f750ad2132c4359215263e1aba034d3710e8a422202ed0650006411c005945120221ad4022933f1fa21b8471a805f09f601747ba9183062e4f1415b889f02aa025c72e8f430fc60b7c060804f046a097202ec003208e419427d933f1fa2017c04386b5008a044c0a5815f056e1fdc72e87e305be0b9490a90830962291429c856d013a422201bd0650296044c001904709f6021c0af8a4080171bfc01b8ed3206e099c00190471c6a138403490570a26020c909907120ca457c1d382c103e6404402e84b502aa3d0ca2d95ef009e1f847e882151006017c00581b080bb000c8239447211a3b4c8328f752a5e0174a2d8e5d0fc60b7c90a92050df901a601b8ed300c640dc71a82c100d201ec9b8915f2112404436895dd20c901a681b80371da60b042708f751da6018c001904700724194a9785692f0a025a01bc26700ea01249308305006e4e340b68e1b09c2145c01781410252419482b80b91eea01a42b49383099500de03a92610dc256cc23e8e35281e4044024903704ce000c8238fd1283a0f741b0802f006e138428b906520ae01b40708f7501823d0c15a84b481c3000c8238569099621ac90a95fd00834d2c84140378092099c03a86e12b66) (q (ReplayFast.packedGroup 6 0x1e3e3208549093a12843c789bd0b1e197c93888a9130e268e43c84632ace15123c7c6410946127c3b6890d114e22a444891ad0b6a1e3c4c048ef90e62564bbb854911dd24062bd890091df1904067849d0946127c250890513ba163c2a28877112220dc2db821b034623ba4acc50b13ea063c2a4849d0946127c2508641201e389c70e89a31c41255623182388a93142c316863113c106fe0da81bf085508ae2fe8967135208ac3168872845708ac0c4818f0a91253e4d691c28a93257c4d68c708457142c251849f13ea257c4ee86410a9208e41158463034626542db920f2a85152606780f301ce03e44aa849d0942253c2a489589347143425f49678bfa142c31d896701f655c4b3c8189028627d44d1895e828708fc21689ad04a6575c0dc8143062526b60958127005d259e4b385fc9317086c4c54967920a26a431d895f233e59e44ca8347138a259c90549a9934621ca0cdc4a3093e066a4d1c21b0c82262e25084a30c5a403a4b7c48305d2094a4b3c0ef12ab0c4c99849438256565a49cc4a30942086c807490d889624322fec8730c8216a425184a10c5a17f480749338c5a396c901490d894612841358427201d23be42f895e918f15ec4f148738a1627d20a1c61d028517f6285849d093e389c71085fd1c39217e23c81f31eb917f628685fc8a17142c42f45438946127c463450bad161dd443989430c6a11ec10c88ef2ac226bc2a189d10a1627bc251849f0ede179c3b4890d12be1924463490d8a1627bc2a189d10bce193c24f891f29c245544db949f07d64402477c7c30a86142c45dc6010ced21ce28585430f865464300955a8a1722ec285887312be22ec2fa89170a16127cb4587c324ee172c2e389b7034a3f0a439d7650b965a2a2ddc6372aa1142e28585bb0a8626e42c189c08a1716ec4e085bb0a16255445d85431372121c48f86f112cd142e2dd88bb0bbe17d4486854313721934325849f0942142c43991a7243649d42b889b10e6253e245dd2df10bf16ec4e247eb8946127c42f45bb8b761fac45d8353069223f4a85898a8b771fac45d85bb06a623f22ddc7eb117616ec4ac94c5067a268a2ddc7eb117624e431a85ba8fd7193c31b87eb0bbe19c23f5c93311de1faa499c9330de2193c2a18487123e25ba4b3c64f093a127c89589672291247e63893d1123d25be24e849f209a40ec8278967abe64a823f5c9331286257c31a87eb13c525469e7891691df467c47749338a862742285c49d093e1bc42c1850a8fd7086c25184a10fd6192cabd419b835e38f40cd85b6925b014c98d4927a7a217622c0c463102203b411e80ff0b01231e4119470917722ec24e84a1118d2446378850a91f318e4231881101da08f407f88eb890e15b245dc5430b1615f44e645bb8a8616ec38c89c713b21fae10d84a3093e128432585830fd6220c39f85708b77086c25184a12af6192c4e689d9093a12842c589d28a87150c4af88bb0c9e24dc47585ba91df0d244ca48eb867a26a2463c44b0c62231a467c63908c62044357823c8847108c4c248c78e32549245dc5bb06a62412449c35b081e37c242fc823112616da2ddc85f0c6a231c4e2976503460864251849f13c61f0cb4586771bde1dd42ef89ef0b76191c45d48c78a86257a42fc543138a231c24e84a110be23ac48d86392a16482caa3894f019e25643188549aa861c7c470887b0a91217e42f89c4918f271446395510c72250a463d68b0eea1f0c2a195510cee18dc2ef85f3118e068c998895e918f128c24f89dd13de16ec449880b28d922ee411889290bf12d44a1485d8ca218e433a45438a86217433b460788125c1a2a1c5430436128c250885f0c6a115c303846d117620dc3f5880910a6205c4cb95c303c6092242fc85f1177192c4f1486b8c7219c242fc85d10d64bbc42f489f88da112c12591a708124ed2337c6370cdd150e2a1889e914718dc976489f90ba19dc303c7c31389150e225885d093a1284435863f0c0e192ca99891113b238e438c88e110f615242a180cf0b222404438c0ab02c121ae42e821b0c9e54cc25184a113ba18c438c957a90c31e142ec485f8f8624d242ec5f9122e17cc42f89ef0bbe192442e8899103a268443086292aa22712430c6490436208a42fc5f310be192c32489e890bf224c2ef89ef10bb128c24f81a70b6d20ee22c92c690630bac737482d8dc209c2413c5ed1645205608b8247102a537a411c4a109461faa410c3f107ee0fac5834803889647220a1c42b1efe0332092c12502851fde0c4842a8feb19443f8c36d24d91fbe1b487690ede40d23f4c2211bda189a3f3c97f28211f36bd48d428f8f118c11f47279a7e2cb40c08bb88e0b055caed46fd8d7e1c1413846d3857209ca00cc01912cd1ac600c88ee8d1f006434746af803257ba351c0192e1519fe00c95f08cf70064a5d45db803255fa2d5c0192df9167e00c97a68b030064b95456d803258f22b1c0192fcd132e00c9180896b0064b6f44538032276a215c01912590eae00c89328037006400d43a9803251fa1ccc0192e510e5600c9320870700649eb436d80324ffa189c01927f50c3e00c8e6085e7006494442e980324d42165c0191cbd0aee00c9372855f0064999429d80322922145c01926290a2600c85da84e30064351402f803200ba133c2f304fd0996035934684bb) (ReplayFast.packedGroup 6 0x15fe1a8834b18950386550893d0afe27bc4958aa111022404aaa845b01c12406aaa847708b64ca4248822305a2195c99894d108825acc0d987ff06ce1a2c37c862d13ea1a7c8f9978b19312206550833f13ed15fe4408d9f154224ac4f7919f1b3a15fc19f89011a3d2206550892b13de16644408901aaaa274c3b790629103240444089ee92032a848cf89d90b3224043228665114e469ca2189f786a231724fac62d178a24349088dbe93df2a841a98d7e93d3113c11943a9939a0ea24f1c6c52b01278600e92d093bb52c4b2649db8bf254ca4ecc6311b31274e3b48d5093a312e42ae49cd88c65aa24e3d679075127160cd920c82a719140a940e18b3218b44e291f3115203843328645186127163168b57244624324e0c62d0cca4844aa149bd901646924dcd2b12b3d1f7e33989b91d15009e32287df004d220622d8881125526e635e933491034cc40d984790cae579c6389401044626bc44092cf28461104bbb948d0eba26de34986992fa126d60c8821293631c6438d8cdc935f063c07f9776935302d4163495982f200ba426c88d1099160631c858080230b2c99d4007800e00423e9c0070fa522d600388b48d0b001c342484d800e21323e5c0070f9524ae4ac892a930f118c44c492b930e35fc49285bb1255268e23b845b05a24d949f24125824a5cba4cac64b022e4052495c92b124a1f0c5508679021a3d1406a8ce6925724ac5504987924a530c4c3498b8a421ba4741498795420d4464049678c6a378a4afcb1107f22b824acc35315412546a2091cd03b125263218bc48a93190c2f68548924b2a84492893d86a2328249cc76f20dd24d63218b3892633e6c497c5ff20b524ae1a88b6c924b2a847cd85ff0b32416a490c5ed0806233248dcf7d2921245e228977882a7190c618414593ee05140a996d0921b480c5cc4905a3e622a2480c33f17f523f65d38de31a5523ce2f6975691df18b4a6a88d2918f120cbbe926d03660ba244cc639294e08f4027889788fe1fd406091d691035794aab80c1062521ce3258733024249cc91d97e4909317fc839482388b63bb420682cb04f24d82401d1ad08991fee204826a8fdf46743f5d1f111511f6e22c835b081a5c7a3e8c5852ee11e3e2258113257e1db2346c80b235a1a323c6c4730b0a0484bb7476d90a6229c46c848b0eda1e6c4c0468d800e115c31a8997046638e40b2803b285d127e68d83351939001e43980070fb621cc003849f090e1e3a308c6e90f19127e24f895e89471a3445944a18c865de2003c873000e18bc25184a10432403c32189e28a871e1449d449f800e21cc317854310e61914003862f0432128c25084570c22208c40988a904661994067849f10e616642c9890510e2274224fc49f10e51e3eacc849e8f1b489426f868f80fa3ec233ec9ad235d196e224965c8bfb11240d786491b751516240877d0f81142e2d09316893b088c31340078a16001c4fa422b88f219542fe9478800f18b4003893d0b0a001c24e919d0e621ccc45388a91256486c8d684850456044c2a245e1888a5d9a2a2c0072f2e48ac492449d8b0a12720cdc0ef020200ba003c19b000e127e2f68916893b4674440849e830b1da4401400f890e1a3a003c62d03361274250878f0fde555c067800711c221ec4638544800f066c3f7819108c2196c1cf89b72aae1e3c29c81df0c5a088400394690bc20e844e283e50896597442b89e3110e5fb2003c3690336127400780070cfa3e7c82281850fa220943c6879b2092550c0019027132a09d43da88312001196e0cd87ef2aae033c3c78539093a1d8c3f58e1d0cb6260498889c48cb718b424e84a309422364470883710f6196c2a247ef8ede18b425184a1135e1f6c90187692f9a238c718895f0c8a1fea3f5c05325b51e3e3ed97cd0f1e19144af478faf9a077c31684a3094227744a889af12be1e3c90147db8bc627ba0a1d57101f618ecb3c818902850f9e1f388028f1f086ca9444298322504caab842b0382027c108442788c653da0cdc427033610a22fec6af24d910a621489ee8b6f190cbdf454987ee11a4135442990e610a4439854912be2414be69331039e07340e38c71085626b431685b72eee08e42308419122e26bc20187ee8b6f05ec0ca8917136e26bc20195388a9321cc2a4895e8b6b5b1447145498c5a152490188e3110e129a2a4d7cd090e194c316849d0942579c2cc8917135e0bcc4ee97590e3259ba24fc49f0942190c2b843118b46071c0c68310884f15242858949084e246c2a1c645127110a6322898a884f24f4213850b0b0a2522213c50b1292199c453921b18e2044c49e822b893e128432185728337142c251849f0bfa08ac4a486410336246c32b93312372068c49885b70b6a2264213842910921ddc1da83f51241066e115819b126a11ec10d878f0a16252432085fd094612842da81a3035e24c42088543106e1dd446c943f240624ba2dac22b0f1e142c4a486410fd5066e115850b129219043ed819b12621e3c240846d0946127c84a8663121a068c45383e5112216d43ba88ee8fb708ac48d850b0456252432084a3093e12849988c71127a068c08985b7112e1f6c2c2857291df50fc1fe892e8f1f08ac2a4c50b0c5a2522115c5fd12ce08ac2a4895911de21cc320878f11fa240424e84a10cbe49c445489a311e5))) (q (ReplayFast.packedGroup 6 0x260c628486f8bda2b7a013c0b9004e04ec32a84791b7248d4bc140278172009c2cc886e990f184c993486f88b63cbc3878047190e405c154902b091a21ba643c0751cfe4ca4056486f9c4a0a84156900520ba1af44188280804f166405c94790c5a321c22d85a91ed23cbc3878027265239fc80b830924e1009e27080272bb6416c03a80770a3e405c825905d10de372a944ce8b139214a2943c43b02f24b3a941c6150c2617527bad34f1ee949c662c81171799009e2f68026a4cb194ca7c5253a8ca490c31e85c4a48714a429186bb252948ee35d934ca41f3b1c1559016990f02e4643813b08f219549079782a45711e46dc95a32447106c2484c8781721c3c05a8db90dfe166482e83510de23154643878d17a9483eae78db9016948363a190609eeb3dd439c4b7ba4062dea3b0c5a10ec1482e17f908d0e491d863bf8760a24f3dcc0a48ed09a8f480c6a341d3a61a00740e945cf8caa088c734863d0b9d3d667ac82c1224d481683482ad2031074eb4881d2a3ff013496d51d5a00a475415e82a321b1475688282a721914726168845b2a0a481a0edc1db1d5e3b040f88ec8897712ec8af509b8d0e426a8e1c62320ad46d69e897b6a34b0b44af680b1009656f2383c47705a2116c903908d0e0e1c928b9d17322d71cfc3a4916aa3030894921515fa96a0bf2895c11502322b1a893c2a91dd5445e7d98f1b03c23fba013cad1004e2ae2880c2f9289e423617f86c305f1422692e8dfaa0f7190c48b5057ad361102822c02f110203324ecc2d313b11ec68ff87b09c4f142427e8f088173389c545907b24fe02e482b8e370ca64114aba507b9c4e2a2c7139071867e340a832c1211e85415e93f8e271a56419a134c2692339411e09d8f692047411c8118c1aa08f045c08c8bf09fa3148402685289c4f49fc71396ab1c4e49fc05c8e371fa241169ef82d108be4c0271dc6151c75389e1a98e26a0235af4548905a9fa30d4c32c87c51cca419a2bbc7b30aed3eb601b82f8941711a42358cf88fd70aec99845958c0a416a2bbc9f30b5506f6321852d0af615ca05cc7eb017206f445988591fa106f63f59011153902e605c85950fd62a743218655141617dc0de9011114e22cc90d88591f5a31c40898576a02318b48ce4dbfa42246722bbc5850aed1fae80883531af2411431787eb1b7d411605c903786a62eba808c3531a6915de3c294f90aee176279bc78507bd15de39884c70aed16562ca8a8b0b2a2a4405c85950c5a3cdc322846d0cca22cc42c96770c5a19142368a71143217ac224826b080e28ea79bc5951466165405c96bd0cce22cc42c95a31f59165605c8f372022161c2ca8d6d18462edc0a2c62f0289408e08a8d00a02b040c6ed4f378b325f34ad18f36a02319644894e51883e40e2505c00d1416568c20c8e511f39403e0068a0b1f5d400e0819324a00301342604fd1951629dc7af8a329f5b2a2c510856f15013e7e7cf8fad09ce5f1a7d6d04f0a023b127cfd03b208213d47614f7f844a58126edcddb01e200ba505ca211416060453b4e658b0a163454b4e27951638765338335148d1db6225876c9b3b19143218a30951f29849398a88817302e4713919f151e17dc7328e1d1b3a004c26980a3109f14a442785229c3b17dca0986530c2a17542698e1c9eeb0b5417f4e65a826070470e4e2781725f347328e271465026e168809a9ebf11b4b3b424188c62204967818f04812a3e32c919f151e244a7accefd0556432206fc687098902e673280b9233e037a718c41d2e65037e6ff86590f8a28cc06f891324ee38c40d297b49c671f1483940b981724cc24aac77b1e9e0d9ca3085aa86df190cbf241cf85fe0bf402a92ce8173068c7328dff0172467c06fd7150cb21f145199277212a11b471940b98cb202e42e59434817325540e681cf1bae071c2438e651bfe118c11082290cb20b7c7af819507064b3c05c837f0882571c1c387c51eb2445c85d9185007a037c943836e9ebf106472887c5222d3d3e3438f4e92ab375c4aa4f4f8d161a241b392829e8b2a3c82d4f438c8a5b3a4efcc5b13be2f6a79bce51083240aa769c7091d03032429b4e5fa4ee3a04728ce5f104320847284ea79d3e1efa72fc8211cbd3a960e881c9005d3a0693b8419207139b63228c289ccb19642cc89129cc3196434e4e5f88122c161fe8b049cb74dc46fe4e51962a100c6904e4b8ed234d271fc3f718dd38d61b38693267938ce5168a8714f62a242bd90a29c63500c5034e2795163ccc53b4d9d88c60644a098d9c9c431854a0d4e1d9102555a705c60520e537fe2f68a0a9bfb0d6c1f14dfb8e461c841384ddb9bb600ba6f6d6692caa149a6f0d5851e9e5fd48954dd781da375a6edd2cf0459375e07f82ba9b9f185c0664db7a46e4f448fe4d9f81da30c60e08c309b3b0904440c0ed11012cde2f68b368f8f118c30a85a30f8e08f407f819c9a83195424191af24da071c1744d2b8b0e163c6b94d1f8bee524a66ad5132ad2254a64ec7310eea254a645d35b2cd930c60db802e93ef17dc4fb4bfb88024a6a524d2cf088127de017867f2af127d62bd8a8893df0be417e86b72965276607680cd0c2e1f1a4afc01f0026067249ec30f2c8124ae7cd8da0920310244af48499f362122440c0ff005d15fe39997e481c32a842bf80e129b627ba070caa101c2) (q (ReplayFast.packedGroup 6 0x2e76322862d0cca22cc42c9707080e2b42505c34f18a121361a78ad08173087c05c87791099266ebbc864317ed21361a78bcc8ef30cf410f475385a60b5429b4717aa8632f238acb2124ea35522e6c45f083a26f210fc0b9043e33fc6808bf10c8a18ac33288a72436194c57c91a724ea33d4a7c87310a5a15c42f6878511561f6445688c10b521cc457c899b00061b54629840b0de61e9c3a787530e2e1c544268778843f02e42e6821f1ae63064bf09272843f02e4315891f0cca229c8d3871f24e6087a48fc6430c8a306a38fc33917a518360af90612466405a2e6cb2116462b0c315847320c916864e095430e3e1834a5c433b964227045754169ae7a2e7205cc1691a1e0cf405c416982d202e448f833b0b9a168465483472a862994472831110b2568c5058cea8b4318ac32197eb114e22cc90d88590b4227046e745cd95ca173457e433b82d202e448f846b1b3a0cec1978aee867718ac32197eb114e22cc90d88590b420cbc57485e106762b9c18889fc82d302e40b4891e99d70f3ca9b8cea9b9f54dc651491f923e0cf468a4d9d88962e3e2f684092e9d27d6bd78aa6923f18ac32197eb114e486c2d088b310b222a48d685a9067a209cbd7953716f9209e06d8aa6830f2b946d78aa68173247c0c38d73104e199c45491ad2a86559466480b91a6505a6111865902d1247e0c38d73175a209c464c66708ae4f720c3c18719fe0ce463d41878c5a061a400d565171d1fae07a80e90fd5168632a94f92b921cc44fa41878c8619643e281112fd61cc40c3421f867231f20c3c8a72436232448f40b9862202e20b4c5a10171036e10c852d0c8618acbf588a7115220dc40591ad11e2265c90191bb01b605a40c387651002087a49ec2bb24d9168699881c70caa121c18895a308c61f1449e43118caa0c442d080f301ce26b415d82548b4319541888195129e0aec4d685a093eb044c48f419588c2065411c488d93ea2a1a2e6c643138116868d784371b9e575a16dc53505b50dce32a84d10b9a17443138e690e121ce21b1d62f0df10a3e0a78ec0804f02e4876802729f501ae32994f90f0a0a3a013c0b921da0dcc71180b921da0dccaaa8db908ee0b4422d8653004e0d8cb5892ab239203c4b208c310f6601ac2d0888c804f009c05c845b21da555416889dd1cca4ad483145598002399cba24373804e0dcc6ce80b921da494c71a8dff0c5a291c33188ad11824a6c6f086190c4a0004714928d0e2214642ac4de188ee5c9c20682d11ce6378439193df12a54a6e05c90ed08ee5c9c20682d1004e39947128e6f1ce63784802871112a60ae442dc7310e9d0dce05c90ed24a65c9c206847705a2009c22d86551a82216c1b994d12b224cf4732920f148d494e01392318ede2a7495a858520c526f68d689bc94bb559452e5177a5361a7a880cdc322f9438e95a906ea177438c15090baa1db009c523833914cd416622b9778a0af27249e083c70bb14056ba19004a02301342624e358cb218148084df1a0320aac7644dd9a0ba0ab480b4db7a032481415095f3288a401a4ded4ff137929263ae8a488daf1b5c39c4d838e660dba4d1c2c5055643b2082d2b3020a44024cfd2130dc214924aac74922ed24f63de89550f7d247e32194f2920f4b3c17c48af8d7e0e8a36bc2d52751009e0138679017101ae16887b306ce22343118440804f02e4013806b0dae0d8c6dc82d108b622bc74a807b25a242342bb8952915f009c05c806b0dae0d8c18f95551b7211dc168845b0ca61eccb5891c901e230c4446862320ae10441ef488d8bba175c2fb8db686c74aa496e847708b6223420882911be20d8c1b09015120d223623b92dd25521b9c168888d1bf61684b08921303821d42446d2dd2552555423b82d108b6481c17d810301e230c4b0892130502007c3a886231e9d1b5e01386d70172388c03546d78172009c95f806b2aaa36e423b82d108b6196482b86d72d62472496a80ed2c824b44618807d0ea3194c3d985dc8daf4b7495486e7133d158e95482910ac50e062f6862d2ead06ae00b8e3480d702e4013847708b6194c0d591a319164a3405c802703561964035865329f2468c23b845b27ca322cad182d124ba4af44e5830f096e591484641ab80d6194c05c802708ee0b4422d93e506e60e041138623044a1594b2081030f6600bcaf68da5029237640d580790bb90e0622d847727ca0dcc16883811ce639bc7be8723127a0be21c0c41b27c90dce16882231a82040c850841a80d702e4329802708ee0b4422d86590b324afc03594f90f0a20ec92e830f211a4f9448f95a3257a268c00193c525a201f42708fc51916405caf6904b0d3e22ba147c31f07bd01ae05c845b004e4afc04d85990cb20b4418285a927ca0dcc48f92ab1b063f146f0800312a60c7c80b806b07621b5c147882f111a1de43a8875306ce0e048314de188ee1ecc3c0924c9b0701e4918491fa5ba41643874373a7ca116c04d865308ee0b4493694d11a824b147398e6f06fe57941c0899d2b2247ec3d982f9200a3e8c831920f00060dcc9a992530b92478a1b9c91f0dfe360c6f0837320794b1622d922aa57f00042b28e678e22399a95ed3e505a2116c1df89a313964f14ad493d11d294ac69018c06a54304645ec529bad5a49f2938c78512b521860e188609e5f1d5449d4dcb979a) (ReplayFast.packedGroup 6 0x151e50880dd144905a63158b4502d2163433386650c864b22144c46301f2479c5f2872482d322cc42c88a9235a33bc9298b4502d2151c05c84850ca619643e296ab0f7a1dec14485b717cb118c16880f92119258616889608b6f48aca9b8be50b6e3042677c547168a30725bac129025a00ba5a2c62b0c8a569c5a288a9235a18ac5ce4b458a8e494c32288a7234e49d46ac480988fa088423182d101f2472a10fc449043e43b4ae1880903d65a1210fd197089243b40f895c282d3151c935925302d233bc45488b310162164b7f8349168a15bc5f241698c8a368c322862b114e22a445991a7101621642f6927502d21a6c1a4821f16e949ae2a386591cba02e2824c41d066240e272fc6591cbb1f14242865305a20b7c0a08e371cbe55d422f944127be423413c82af05f6404c02d95ed0d6e1b0476a907d20920adc2808e5ca4a7151c730522baa865d0261ec0470165273e49183ff25e9151e4e78c3d017248acb6b847723ea0884315858d0e3230bc321852d0cbe22a443c8547019e5ddc1bf82d7070604b40ae522b987a5b5c315858d185e190c32f88a9235a4ac261ec6450172273c3158c3d214248acbab92750c7a5b4c40b522b8b1a270466150a185a236dc06d4c3d88ba468c93287311b961cacb5b90a11f0e402c46988a9115a46b44608c3d057216343a750a18c8a245a6e5d1a305a2036a6dbc0f91ccd368e31595a6995306942388ca8919317b42c688c893eb1034b9349cf8172273c67788a71152469c8d695432aca5ebc5a28b730c8a49d48d18b74939f17b49f2867905a2116c23b8cef114e22a48d38879235a47ccab289cf2346399ca2080cf01ea0abc494812d255201fc04187510c4627d4739864524ea1c446f58ba2939f18ac5a4864524ea38e438c8b8d084200044e789ca99df17b4648c58d0ccd1d4e157908c8b9f51e423d865324da071c4d6845b0fd648ac13b82f922be1d4c3438f750b9d30ee315847b18760ccc5f54c3b81f247d4bbb8c13180e0f940bd953881b7117407c89612d765dda05cc0db0172009c61d8ca714c62bec4eac59913a916d62cc85b52f2d26fe3698a548173036c05c8c3b15f6343432185852eb2229c45491a7235a324467b89bf24ea2fd24dfc47b0ca649b4a3c81c7135a46b4ab286d319da329c1888277137e2e0a648c78524ca55949388cec9877036c19c8c909337161461448699b462d422cacced1bc62e0a06dc58d0b2a036c2d0c0d906e718ac2d040db8b2a036c1b945958b2a036c0138a4b104f0d4461d459581b60cfc2ca463d8bda2bc22cac30906e7550c47188871bfe199a184c02714b107469718238837b0364b8140db817206f40e880db08ba0dcc5fc41bd8b2a02e40e880db061211e432a926d28f2049c15d80a72b46088c27081410b52196445c88270c7a33bc2f6803128f2044c2d486671d9240646f888a710d2316490d81bc86132d1c22b899a81b702e406d845d06120dce188922a86130744183c33917b5036e0e880b9060e036ca3c8113166e190c8508733114e486c1b740db8b5217b455280db25910c1e18481d10b2a13840a080b90b521964329847b060e088ca3c8127117249b415d8031014e18f41b98cef20323b24434904c99df172c2e2926b12a527d6bd78b54860f11ec3298667115246b494d8cd51b6e33bc183430983a218ac05c95a324ca5b5c33388a71152468c90d91ad257e1cc4184836e861b494c71c41d1861a07442f68afe83a30c3431586450cca229c8d382430b2a02e40e8865308f633544fa8db71bb233be28f920e93eb372c568460d8c8a27d493a97af16f9074605c830d24ca1cc431586450cca22a48d688a724361834296836f0ae2044c2638cef03a2072496a842b02b94b563c29265017249c48d74cefa4ee1e14932893b0ea246bc30a85a308ba08fc7ae895f0855183648b91a319dd0c3631584731e864b54186860ca5df106c8fa52d58c5611cc7a192650613044c0af8309256e405a964c5ed158d209e4138afc8c1b044c30652bfa4063012929c45724a5165687785948e1b1c3429b4307915246b43158dd9202e4a6c95f830706123d0a95fc8a9235a229c8d38dcb13e949c623d840d24e250fc95ec6e7280d4a6ebd78b42987b550c61e525388a22d22306c3090c1948ce1859016a35f18acbd78b7a8b2b19642ca470d8e1a11028b5c643214143be2f685eb16591296b73907283c7078c252488d9a562232082c4630209411696790448357004c0d545fd88e217f23f3c2010fcd099e3618266a1db18bc87750a18c565faa381c5990e05415e82b95529ccb1d2c8b54a918b322a424dac5991cc91f4620989b48da7190c3e846a98d521b4a41dc47510751fd623f87f4879b0f34b505065804e0382382c0710e093d5e0a092be9ccf4f9416884772e8a116c85047038c8a539a2cfc7030b3d36ee2368dba9c6b07ec7ab47a387ee1e8a229c45f08a5388e235846919ed3786235846d17e932f62b78aa494ab009c52a4c518bda1024236862d1b9d02e665e80b918a20cf46864dcf889609aa6cec44b0c5a1fee2f687fa940f2cc42c38a068173161405c4ceb8c5e11241354cbd8b1a02e232dc3ef0cb532a60c0975298a302e45f8c5850b1a35ca5cec7192cbd1de6317862b1705087e224919703c6570a05cc21f01721de45ce846d1b39)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54a486cda3115246b448643bd877a258c4e74be586da4cc24b1c3e5090247ba1dec029077a258c6bf85e50cb2392c2ff893894bb5b240908d7a92c700a433089630c5617943208663115246b452e8339148d258e31585e50c82198c455880701f25ddc0bd8a5503ea068c998830717f1198632c892b0bfe1dbc4e9906e877b00a433083bd12c62ec631586410bca198c45491ad12665ebc50c49638cc2179431586410cc6229c90d88a9235a22ac403896310035ebc40049638cae120422d8c712662250c2488113034607141e383cb03ee0abc73480871eea1cc4af9836f0d3e559463343bd95420ef4221cbb11a6e17b40b48962877b195c111848108b631c499889430922049c0e283bd078e0f2c1b682af28c239a439c86872be6457c025869f0886245c63546618cc22f94604c62b0c82179433188a9235a0c325f2c62b0c82179433180b9115246b48d746618cc2054c6d14661914e22a48d3880b0cc23024ad68b568cc318ac330857b17c91986322862b0bda19849398be5978a378c6a6490d8c5641644864bb58dc6246a5d3c2d70b6d2e3e07c84632bca08e44a1818d259e39025a2d18103391ea60d487a896630a4c74a4a97a35a47ccab28a1894ab1794b404a25983e2ed46ad49f988f203e46e997770c2647d4af3925724d926feb0c895091d318ac47481a50b1a428a474d059174d198667986611711128e5ab8de318110736097961b2ea105a62bd8d7a817311ccbaf402982d207344df862d039a5f240b485a1164202e42518aaf044200a456286452da2199408988b310b20d245768be5101254c458b93df0bc22c2a251c1cd02d2168459086590d3a2cc458b84a323390c263218e6c839b07340b488e9004e0c244da85ed0cce22cc42c89f92ece111c1a98a5493f329f41a38cbe91d305a40e683090b4202e432c8e5d11d1181e3228d9c8a9311a42368c0e839b07342a481690b422a1c2f68d2b0cce24646634549817200a42d08169183216840b481cd11da331a0e6c5a102d202e42d49065039a00a460c41cd839a16a483280f908c616840b485ed0c8a0c246aa81a508e25d5c1fb86292c56580a184c5a11cc1087e31697571aa9073610f81cd02d20c2450e8027068e2dda184c169039a009c10f860703c627e4ad1862f0a920d1c65f85990611152653e8549152d27e60138a2f17d2564c614421f8b4207340138169150e331c5d595931ae5078e224862f0c8a11b410f866304d6078c84a4607888e11245bb41cd8c0e02e409795c902d216840e6825b11d30d2466c8cbf0c8611a46ce425b998e1b4c6b941cd890604bc12d81cd2b920b44b0847158b0a2e3a303c5a102d2196431687c524ee181c38a899b2eb11c5632295a68c0f16840b488b310b223a44598859114e469c2d081690c8a181c38a48e998322d442b78c0e8b4305a42d088e9137f009c57686d3166123a60b485a1017200a456286452f9223a4850977115d923a60b485a1137e2bb405c802911d22b124dfc1690c5a168455780b900522b14322845b2f9220ce48286648f53022c1f981f68b4302e42d080290caa11dc0b483050b521964afd89b50f5249b42f6905b0c0a172c2e484e124d2412c1a8831f106516862d0802702d226fc5f489d5145d26fe0b485a10f52009c322809d06a231123d4c9bf152d168605c81690b4242843d4899b0b0a3364476c91911a51ea605c85a1214205a447687a917d123b632288ed0bda199c45391a724ea27e43698d6291db17b433388a9235a18b48d19797240632ca2d0c5a10bda05a44cd862d2eae28942f681690c5a266c3228663115246b405c8585177647744fa8d448b4302e40b488ed16a230a4bac86431152168422c91ad239e47cc5f448ed82d202e4322862d0cca229c45491a724ea2d146b18ba111da349422c91f30da632fa5a2c9f5235a18b45a2920317252d168d688ed239e5dac6594a258b0a358a4fccbe924ea32fa434cb511bc6300a2d0c869180505a62d08169136916860b485a09383355c83d8d2082d305a432a893701711d4e23483ef1c9d0c262348b8e82d305a418487531586270401389f9068e2aea4e5c44b2ef127060b497c906121d4c05c86591cba1ea455d4753861205a43a9802713f2270455d4753861205a43a98abb068a2ae23d4d79711c6221c36992c90ccd1d4e1848169017242845528ac708b61c646e8800111c221ec9f28deb0ea6033c3d449c19caa2b1a3d4d3e51cce106a3a9c09b05a2121493289cb24ba0d8409687518ea60c3a184c3090b1a1686013872b06771c6482f430982d20c24be485a10c56191433288a9235a2e7419d45a1817205a472f8309af92191418489c115e10c26315864501725f2433288ad118222a485085a1061219e4b938485288221e41688e67019e03d41578929025a1cc439b92a90ffe484c3a886231ce61c446f58fd70e9d0c2631586450cca22a422d83088b4318acbe486651152116c05c89f5061347cc48b8aa882d31ea42c785a102d2009c18487a906a22f2a3d4c30902d2009c2c69759115246b4b8943098c8a0c242c789c102d2009c18486450c56163c33288ad118222a48d687a90c8a18ac2c78665114e469c93a87190e06045c66047a98b1e18ac3c292650e621cac38c874f21061e2c3d4430982d226d40b4864513820c222dbc47d258d) (ReplayFast.packedGroup 6 0x37a421081130f5e24cc7c3856319d923a661688ef1a9120562c3881490d324cc60147db869e2d9a2cac6431b29096e0a980290c5a16543ed88a5114e22a48d391ad04b62eac4d08b51044623a4bcb833d16ee47345c1425b8c5a00a40a985950fb6229412d886911561f6445491ad0cb23744497896308121f1499d87750e925b024b1d797198d24be1ad827908be3042434c62d0052054c2ca87db114a22a44058de31a620d3c632425b8c5a00a40a985950fb62294454880b1bc646b445391a710d2115c6e8871b114a229c8d386590f8a38dc49791cd04b626845f4492f914a229c8d38641125230646f087fa9253268405c8cfe90d334c44d088688fb719646bb8bbf03c630b4b418d49044635dc1a48cdd239a026416a8c668b2b18b40a980290fb622944548595177a11641ad840d1a751656316802902a61f6c45288a9235a202c4748de311e2374406787111f0e481c2ca833918c91f6e3168bbf1b2a17b4b4186430cc61f6c6a4490da33a36520d0c4710eee068247ec2d7005d23a64998b9291931174a6648ad8352069c60648a58c825c22424c64108d6367240fc9b50bfe459a0b4c46301f205a20a9c153091200a432c8f9b0bfe38ca404c34f1895108e23484232ecd19861a78c5c8533121c11182988c07195c24393e2888700a432c86031e890cee74c82d301323a3a0a9c15308861cac2c7833a8c1b022cafc4443828241942f2858f0052196449743f3884222921dec34519010d8e385863e861b06a40d38a2a84eb1964424415382a600a432c872b1f3617fc38c906a83a31904bbc4169a66231c44bf828b0471054e186815303a218ac014816901c229ec2f29757145a088c24386572662579c74789511d3105a60b48487044600a413a829985a204bc4df8fb084eb00a42f681690cae121c22f88b912c618ac320866311561f6440388a71082107413a81a90532314c23789650f4626140bd87631c210a661f981f703ea021c0bd836284eb33d419c8c6e82d318ac01481d702d2179420e8275181a31bc0d3840b1f8109d6bab81a917a60fcc20e8fc083a3117c014865908f60744110803d1542179413a865718e2579499895e70bfe3a3c00d8951282e08e445c82eb2032401c1508a4684eb18ac55085e50c82198c45688c1115221e445391a7044211ec22f858d04ea29a416894412e4e39bc739955d05f21c4449480cf0e6237ac802874f0572291213ac5e50c82198c45587d9017228ac3bb83f71fb25b0201ec47b08be0da416f80290cb236dc4fc80f923ea075c11c8f9b0bfe0e3c1c98f3b200e41bc7e3915f13de00f435986871ec241a413a829900060ae440f9019027a09920e8c47b08be18ac01481d1154219042f28663115246b41de822308860b44b9394d11ee239bc73982f9136a26747ef801d0c1a4cf480a4443805207441de862b154217943208663115246b445c84428c7f58a47344443888618321b1ce8b2be60d8a221c65708f6110caf391768c1b5ebc509444388be57cc9a992d90df10ef63158aa10bca190433188a9235a2434bd78a1083a311ec22f862b0052074432085e50cc6229c45488ab243646b440383bd0446195cbfe88b918e24cc424895e70226068c1f2821d03ee518404384430d3e5ebc5ae8d8316d1110e32b95f326aa5f421dec1d10052075c1de81a908850ef631585e50c82198c45491ad077a5d7c210953a888716347e243bdaf5e2d2a0e8c029077a5ff40e843bd8052110c2f68c91114e22a490d91ad077a1834bd78bc48c1b31c40898d82888700a40e8c63f11922d5a0a9c30d0052054c221860d151618ac32085e50cc622a48d681d113825d5cb468bfe8c1b110c550816903a303e4231933112fe07420b4c62b02d22892251c33918c5054e186860d02a64284918415382a62ec4bfe862b0c822024604415380522a84bfe8153214218ac6da88a71152469c40588fd24ea128a306c30d0052183433088e90bca19642ff876f21c523a631585e50c82198c455880708b611ec8fa89f901f20f9411c817b14aa30ec5fc460d861a00a4330862b0bca190433188a9235a18346048c71235e044c31585e50c82198c45491ad114e486cbd7968d0afe2e52306c62b0bca190433188a9235a229c8d380b90c1918fe32288e8861b1964186863f14bb473471b89f50f8918fe18680290c7e29bc52e8b8f1983298419c8a3e971f18ac5c78cc094bb18ac5508d05171e307cb868a5c94df18fc186802914de258a660cc1d0172340a537c62b0bca190433188a9235a0d6c22f84810cb229bc111946118cf275c3e28e88982346b4405928e94df18acbd78a6e952f26b47d8427988be3904169848106b6088ca30827904ee0b2c1b68e691cb63ec2537cb7f01722d324b1cd0506723202411c48108be0d6c110844105a6518420695c51046517449d807f24b52436320862b10135d7c21097788c7f468c18643bdaf5e2e22186c62b077a0c3431f87070c82179433188a7234e200448b8a6e90032024089812f1bd23072383c0291afd18fe6e59230861b00a41868443888618ac2f286410cc622a48d68800861b0ef4014863f061a5ff45d8430d8c56179432086631152116c54b862b0bca190433188a9235a229c8d382d108b612041868de902260c843838291055e00641b0809a8c7f2a84486863f126e)) (q (ReplayFast.packedGroup 6 0x252486c3fd1cb12406220831907c522de9be83e2916b10d4457c43b06be5ef2448c1cd109921461689092901f103c40741cd85a207320dcc0f9135a253c0dc904489570b448f382f92ce205620e6c4ab09060732426c7c5103d20d604f802e903f195c2439672901f0d6c8e0819108c21d5497e47fb824215fa3e9c48124b650fc95e87c08f470ff494f47a18316064c017450b8b56142a3c4c34f067a317a3b3c835253917f61f885fc84c71e9c2d887a084c30984131884a8ecb116438ec41b016d1b3e38c968d0c622142355d12b15fa045c55e4685954a06bc55545cf88a2115c55440dd81ba173a319c0c1027d173eaa186312fb9173613b802e8b833b4c73445bd867a0ccc57545b78f7e1ef4a4086e31d3e1e242e095b08b2b195449e43ed960a0fb492340afad6202ba0bec17d09ad15262308e0f031a10ac11f4443a5ba5904b5891c8884718cc38e80dd1b5e203caa043cf85961f021b1c35b07450b7600191e320de1e4483c4299a0d21e2c837425b8e8a41da122d13722ba13fc78e421fa47e0e94b6d41f5883e16dc20e417dab3a05f20cac35315ad05feb7b912f1e0d05f63729237064905a6491840125e9059619e833915ad01ae0b2806b15ea0d14571406b82ca01ac507835115c501ae0b4806b02ca4284581833915c505a60b28b350e3201ac55b965b141e0004bd788df107e236490d9477019e115c0be8b0302d22b3463885cf1676044c5a086470afd05a622b871928ee033cbd788df107e00040b4817d88f6116c24883e505a2026c73382f906ae22dc5894169960621cc59d416580d6536c39581650f86384c576416580d6536c39587c31d0d03468af843b115d01ae592806b069e2b8a035cb2501a201ac0bf819502d2542c55786351dca2c2c0fa817c800f059400341f588be47cc229885507ca5c1a0bfc17f032b2b14a62817c82ff05a4a858aaf0c6a2c5c22597671dca21542e68b0a80d72c94068817f00d60654a62834f157101ae068806b06920d3c567406b80d6065619e884c80d711b422587191c72000446c88e5069e47348d3885909160f9408f8113048a092c0d1864900d624020bfcb2501a2112c71c88e510b20cf40bf81952ece2bda0cad4c5158259741f68ab882ff0d3c47288592e0e0fc456a417d867a2bea0b4c34915d903461a9834f13f502262dc88a6807b054c01e80890cb200a449281950c5a229445588b3100e216406885e52a6e2a1c3d48c7a81a3355453e834d18e502261e7845908f61964014803d124a17940ca815302d2195c0448c712662110caf385ff1d1e25fc00d84e1282e50f4bbb89c305d60bbc1d190072d5e41ac96d9799128a40fa044c659005200f44928153032a05fc31688a51156201c2f28089143a1ea45b3408982a6065401e8659005224940bf83f70bca18b445288ab100e06a40fb88a9235a46ec6e886ab1016265c0be88f100761f64453884103ea1ea4068808912e21f4c38987770eca5b0434286cf076d07d652187772f7505fe31688a5115246b440585e50c822e8453e959511e2374465f80cf0e22481c67b833718e505a632c8029007a24940ca815302d218b42f29757185505a612d85e5121900f61e7819502a600a40bf803d1b3207d4243865702d24cc463897fd2bce3a3c4bf941706c60b720fac62d043d00f60bf83cf032a054c0148659007a18b42f685ff1252229445491ad03ea06a47e381d71d1e25fc32b8c71126e003c4d68173103d07d6bcb8cbe82ff05040ca8153005205fc2ca829907ee06a431688a51166216445587d9100e22a48d688a7112221042f2864103ea07dc01a87a308461ddc5d589bb0b7a5b041db8dd10eca1d9c45a429982a60654316817f00520f3c2ca821f114a22a48d6880b0bca19046aa8ba12cbe10246758e232fb60a6465f421f8bca190410f844b0a921fea2cacd65177e35dc2f683f708d21654675417f8c5a05040ca8153005224a40bf8657126e31c499881130346255c1fb8153032a17944ab862d114a22ac3ec8807114e2244420864103ee07d401a8777076e16f4b6086d909ea0acc9578c570b0a1ccc2dc495799ee0ce4639417f8c5a00a40a981951252229445587d9100e22a48d6880b114e224442085e50c82050412d89632eae255c5a88457132e1eb46e8877707ee05fc3b28767076e16f4b6081f7116b1b6403784f50566025c3f187131169258e31688a5115246b44058c0f1742374405c88f10e2233dc067920711da32fa494cd650bda5d5c6168657126e344419c8c92921b303c53e862d2b12045c6b148cd83421824bab48698eee233240fc48704461174bbb844106130b74806863e84b706a40d38c0e843f087c60c419584b60c241e7802910d2065407085e50cb2207a0cad331128631c40e2842b032a26b2474c59914c5207e3e2881e90d30c2412d822118e211741e7835b081a20ec0638be52c8e06521e7c0290cb217fc0a985ed0c5a1dbc83789d3114a22a48d68d468613054c6158153061200a41e788690c5a5d7c2368d7490d331446bb43cf84b60f3c42bc481081a47d2400c62d11490f3e316802902a6096c1e788691856229445491ad114e469c12d8153134224a44b188011ae659fc54343cf90d235dc6168d490c5a11b41e78857110e2432434c8e90c5a229445491ad114e469c434975f0172) (q (ReplayFast.packedGroup 6 0x46b4bcb88a7234e18348cf90651c7a33d45ce8cf68c1b19142538353149517f62fe80e08c170d4c50b45fd970e05142fe8a5e8c0f17ac6818cfb1a122e1c23683f1015616d6224891485db0bb467844a78c5a1f5cbcb8ca485db02241768aff094e00f45fc95470c8a17b422c862d2eae198c45485b519f610344de8b868b6b17b4322862d0cc622a4bab845911a20d6c2068d3b0c0d129e41184590b6a009c8328bb10c82129c30589ff154e16644d29755114e22a43b191a7101638f44cb8af702f65f0a305c4a7104616d40138bb120ca11640d3860b06b6103446988a91156201c69d8a170c1a2d72305c8cd034e190452f881519f1129e41185b520ca19040138bb1157a289c5a38599094e5d5445488ab0ec6202c4038997179a05ec3d497d317dd16d622c860b0c8a24942f6862d11a65d5c45488d106b6103469d85b5142d208e48d802720ca2ec4320862d0cc6229c45491a7235a2fe471e8cfb15fe18b4baf84210f5a1d8c411491b8c16191448d892593fe027457248cd834e17b4466491b8c1623b465548d191da328a305cabd144e27545f042ed8112340c57f82ed17f1181e4768b7085db11b4303429986922b920c3c2ed05d61572044c18701120a6467845778c16238a14ccee7177d061e0448187053233c45058d0308f211640b5933103462e3c2bb91a309222c1445c83e512362a9c57e8ad1160224d457b8bb10c5e234248dcbb112362ddc455880703ee021c34f8c5a92372e145ae8b8916fa18b432188d18b0a1bcc3bb865f107723443d2430b90262394bcb4299811233c4185808915fe00f422c8659123624942f2883b12ea18b445288a91156201c5c3892f053125d632c892512ea292c31689192e9125d632c89250bca19042da95951955246e013822b0bda29942cc86671152202c2da959f195516d62da8b70861702240c38d028533299c67d87a918b5022614c8c03090e195c0448c712662579c09381b30626029448d830b0ebf0abc0b044bb80b212ea185cc7102265f343af85850c8618b41998cb3061632e248dc08918064cc46388127062602940d98657090e579c400c3ab02c1128e32b848718e20dbe4e884b926b61492185c73306de178cbf740898532022419c8ad281130a6425193310cae246c22d92c5090e124404483cb078e39a44ba86590bfe3e6c9028c6881130a642518c7102264cc40d1891b258a196445c85ff1f3640641858d511a9634a42c2877701111d7e1998cb4811320042f2808889470a640c384a286cf1d7c1b34c0385320cfc53b4bab86722d7a371c6f727ee3a2a308c47923e90a66243829923da2efa19bc6111ef639a214cc657090e088c19b93312bce246c22f85770dc6468c248821d28c20a62582c657090e4d544ba8e688533121c32b88b92d2a19647cd85ff20320c2c83687b30e7225d400196d905311b8e48d857708be19643e286e28aef117c6388127090e00a458287eb0b2a09dc1ec82f90e4610ec2bb8e6929021dac1d18a878092058253ec33306722b3a48dc3330672312219dc33319950cde32b848704460cdc013833a866f0cdc48d4a158666285248dc33314b10cde19b891a92eb57cc9c0491b90de16d4624483b88b2195c243822318e215ec99895e70c061fcc41d81d890fb2f0caca8ce08dc7121c111811126763a7c37182d512351de6a0686728e2f28fc04e8c408c17221c43e860b0cbd168638b8d548af71684115c63b1eba08ac11f4187830e0cf41a78c4e8373109c6e989cd0312185c0dc418794fa0cf45d5818718062a1c4ba877917062df41f897cd18e24cc45c48b850226068c32085e30eee15ec32f88a7115616e43ec974a98072eac505c03d15fd061e5d5862f030e25d4be68c03116621642b78a0a98075d24688916b1a2d061e1148029007a2ec45808afb134a22a445588b310161f6442c8187232e15bc22f817b15ee0d6c13c8fd507460f943b1929915a12efe32c884c976317b42f18b009757122432c87c5160a2e3e68a86d319552dde3178663134a190c68b4b358b0a2f0a559c5ed15652c1607e845f267604443718f74957315ec32f4aa1869233824e8c12b135a0eac4e849358c8224d2116c2d304592a1e8e0955701e6039c12a4a7d867a0d4c5334a6594961b4c5324a7ba0ca2932537c5e301c10cee19d933094d30d2465a47738ee6298e027804902b12956239950692b3029410389588ac34bdc2b04a25a69e1a1c90042b385663de250ec1b52389283e3a3902e93a718ec6e942638de6098a08ec11d00ca1a323f8c47f0fe10af615e8ee3217e0acc84e4971937e25c24e0c0170026077215ec2bd054e0afc77a42bda1d20a9479442b193820ac415e82a321c90ac685e82b12131270688c90a5054e43324dfc9bf1c4e09124dfc4f70a06141478649bba0d63b340f78fa8934301e492c8092933b3e947cb81e91d5d261678e96f109e23c4a4b8cf0b1e35259604081d492c700546fb495b814e0284017492982da4b021ecc0f51ce90a5e14b83d88f131e246838339190517ee0ef8928872b084c10780ab0bf5095618986150c2649b412a8435025626b41ca817892af58e4107494f9efe0eaa4a2c341065e317a49ed2f727ee056249bc40d06b65c4437c93430dba256a465c8cb0f4924a62f4892a8ac336f4aa685608a8b52042a2409589c2) (ReplayFast.packedGroup 6 0x55c81f9019200e41ac82680671ed508be1b480b904625c9c1f2896d234611640b5862d090a057c285918312a649343ba96e302f6232c405822f0af62f0c2c291d283ef0d7c25b823106d202e432c87c5234625b4344868b090a07dc4a9924d14160c5c1cc81572b5649f449d43998732171c29541f786be04cc118816b06d202e432c87c52e4e468c1f284590ca612143d989fb0a16029c05084af03ee04a4385930683ef028405380870c5a057494288fd019e14542d185dd0346181432290950cc6108423888a91156202c403823303ee2aaa302c9151bb218144788b348c0b2034409880711ca07dc3d4450b82be0584094812d0e1603dc257930687231bfc302890f20d2481416295b31d910d7e1b480b90cb21f144b6823123465c9c22c816b0c5a194c2428133266a1dec4a98735061e0d7c285839113f627542bd89150c8a198c60888a89417057cad9832493f70c7c18c95b702bd275693e94990d3d26f638d9476921f18b448a86450cc622a48d6890e922b24545e5477b890a1ecc3bd89d492db1cdc3c0895292af4aacb16430d88ee5ec213ac30d140508c61b480b90462121413a92772f62255c505907292af26f420e8a27207108c6118886f1bfe0d0c31e4231826619643e291a304620d443168a33068a255a118c133254e199c45388a9234e46b44b6864513f608c412584712f2e30fa118c1170462311a513ca2705820b0c76a851f20f9289e9539066941737fcb6583470c7927ee4fd8a3d24ea288a3fcc7f9105525b6bcb8bca92bb25744b64a098e325502503c62f0c562aba4ffc34f068a2baa0bfd6f702fe44bc7b1979e93fb48f49d949e789de454a4efc2c1058a40ba4eac2d9249926f654890669347012cb74495193463bda498c07f267923f647e96108d573fbc2d99146894b0ae482e4133826612942d48274863716345034133826600f4be484a50b520bce32c893084bb25fc99841338cb21f149988369017231c40978369017231c409982f3094a16a48d196af094a16a48d1897f06d202e4099813108b2120c11186590bfe3e6c764930712a20c6c18b92f120da406479d825d0b26416a32ec6572bf515ee5b486d316b512961b480b92ffa038483284a508b215ec355865d0cce22a48d689bd06a224ea4ded79714b126ce18f94bd230524ee64b86d31891244e168845f2849215e0408336894b12941b497fd01711aae6ff863d166e564c55944a5894a1964be78912894b0da405c80e10cb21f14252465d8b0a166454e44a58caa120c99d85ed094918262f1811a83f31aaca4e40b98bfa00b405c81f90c12022442b8ac908e610341ad84590b523e6c316909503465f0449d87552c863e0a304c1f9005a17f40448ac908e626ca0d0ce3d035e469c45394df2e92182432e81a0936716a47cd862d212a06bc58d4981af9e537a0fcc02d017217f404481f890935e5c5f541f982a600f422c862d114a22a445591ad100e5e5c424835b081a34ec5f58b550bca551c959817b146607e44ef48498b5219642ff85e503ae304c0d48fc6817300b42fe808901720cf4561878d164502e6424862d01723072484cac31c7a2c522a1c65915d618b4bcb88e3110e242433141538c5a02e2016c5fd011200b42a189d52622260429c8153167926064c088e90c5a09a48328141137a26cc4f3811a937b26f45e249d5811217f42a189810c5a09a41998ce2937b551c07049b38cb224aa4c0c33917b925ee4f28a20925f057c0ae809f0755150e01693110a852466a0981912aae039c079842b1862027c1074543805a246449785430bf9243e487979715e1243ebab8ba51ba21c6c66145438052551c0a0897b02422cdc3168473212a068c2a189812eae2ac4487811a930326cc08d8ba292f711cc3168e7104d22cda118c62d0c8a08c24bac585166d24be2fe8027125d255e4fe9757149d24be316894d0f1a28244768a56906b029441a492599aa522a48dc6af042924662fe8089060d24563698c2e91d300f459948d188ae191473890950cc622164428006919b18b4ac5832f02423382411c16102ba01c4059481582ba53a40b047d7807a2b2a3d4caa5239e2aea306c0fd05f9046e31784730c8a4254738866300ca046c45491ad0c190cd601e8b26805b17f419a80890f5200b419e85fd0d1a18bc1348d788d1b1e345d6460da39e1a32305d2730b0a563a19ac0890c1a17f2016c02d0c1605ac506803d164e0cd4570402d8c1a00b434dc33d1afd00b619e86590f8a1a6ca099557085210ac2fb809f1daa31fc37f802c8d3711cc31696cb1ce2048459288ed1991183619e871e8c1728340b580288c0f0cf41998be68bfb0bb467844a78b1a23a20dfc35b08c20644aab81bf12ad0bb61769311094d08c648c8662800f01940038230894f0224176860b0bfa2fe425385e31a36224c30344a7828219143168663115222cc42c84a708be340cb83834f07ca26f45b544a78c8a18b433188a9235a5e5c40584a716e225ec225958b0d3608cc03280bb81761a32305c5fd141a340c1a48caa8bfb2fe430687d70c8a18b433188a7234e0cb48328e3d004e22a42fe840f28d6182c5bf45fd8bfa33d2306cbf90c1a1f5e2f187a9a0ca0cb2306c6450c5a198c45491ad03221184306840f2a5a1d8c4c09297094e1c648cf8cfe8c1b191431686631152)))) (q (q (ReplayFast.packedGroup 6 0x18b43e2958b212a5aac3de811303460d1caab8429123210ac10685c713f602120dfc40f037d08ce2f18ce6817705141958beb06562de4195862d088e11b422b864506d2019c0ef8ce1132246c48ce9195110a092a032c46d08ae191410d86632b164254454806510161f3c05d8232888f0cac033955519950dce316866324222122195c0672aaa1b4c185caa11af108be32286631152086c22b87cf11a105263218b52826726945bc409d813a29643698a9c813b04cc2ef834702920514033809d08c206443bc822f06160dcc209847723824f3cbbb87d12c72125430a86132626011c31e805d08761a14195962f0f6626d488643738c5a150a185c067032230749e797771856033c1b9422f80ce052404e8779028a161c5f5409d845e0c2c22385870c8a02722c3c62d198611c42c38ce0888f019c2238148861708bc3168133068e0c2c2a1cd5908e21812185d6e11126019a117c14517d62d54185959e826704cc1178067279e1cacbec89b520bd08be099862d068e019c54584590826163c32286631152288440588f1019e46b44cb8dd102f61c441178a5912f6157454c41338266163c322862d0cc6229c8d3806702921c5c3bc83470a8635e23bcc19108c20d6c2079638888f104c22c84468e2f163c322834702921c5c3bc862d0c8a198c45391a72c2e21f23bcc06708261164322862d0cc622a48d687792b2a5cfc3b18ba503ba5f4a3bcc067088e330a38bcccb2b2a2eba2c7c34700ce0514aaa8c1c888f0d6c0ee9638868f0e7c1a6834718910e7e52c8341148d06f60de909117d105260338149081e104c1f28145088e177c1cf819123824f3c108862903465afc2c78d59111a428a2c7c645089636ea1cfc39f088e019c0a4840f08260f94316858f1ab211c454586058b0e35e22c7c62d0c8a177c22597071b7621540d1880b042205ec8cb8a212ed22f0a223c39f00ce0524207841307ca111a1cfc0670292104c0a296be86e7163c1b9426b97b631fc320862d08da425413581af073d161e2c381171e85111e31686450cc6229c8d384471af22a2c2a1d6171ab1111e322846d1b9d0e7e2238c3e845f51f44f183a0842b484c117933c83bb0d6c975870b0f4105260338149042e06440c9818b042a05142a18459073e24ec24281dd0ca625b40e0933d0fbd07760ee860500fe1de22a1c6590f8a3b5481c82c112750e7e49b806711260384320835b25d61c2c3d08fd528fa0e7c0a496d9244a149c0bf854315220cd48154149829204ce23b81328293177c0a286590f8a3b5481c96bf0582191431687172b1605243acc349146d1c2e1138ba68d0b588c13f87588c7b555c9e797312c7e0772302d2f91d1601fc0ee933d002e50620a2d7fd0289150eb9b8a41188656545b24145828a24ec186c30d068a2962181c39706050b5e16b87a0866b0b0c1608f1c861b0d0c1a68cca85130d1451f4145890604ce8f6806780ce0da405c865914ba019c1b480b9020a0c34168848503ee00a4be4893502660a243488735249904ce19a8543061a04cc5038665114e22cc8d388591212051471e834f15a90cd60148543061a0cd42bdc34f15c1150e033810506d202e46db830d0c5a117c09981f700525f2449a8665114e22a48d391ad0a862b2471e8aab2f5e2c5a2a1d1f315690c6e0018fc50b66412a0a2ccbd158104160338105061a0c6c01382f2820b019c1b480b9020a05148e6927f1c6d0516186806720ca04cc082802703ae467c2a18fd313021a1450188a7234e24240a290488a8749fc082c06720ca0c3422f836901720b4409984772e4e27d4a7d81051cce59044c087b3114e22a400191a70a8638f48f98aaa8a871ddc560430d80ce0da405c865914ba0c320fbc4852882117c07e81f72e8a026a186c3690172196418687c500ce1214a20803d08be04cc71b809b03ee419401381d71fa6069c82441f788be0b4407e850b12260bfc84681f7005d0c36033836901721214a20803d05a204cc32c9727020a399c07e810301e24194013802f0bca075caf681990bfe5b1a118c47d052237f2083c2931bf9019e0998067005200f431681070c825d2445491ad0462150c1a48b9d15d908c6033803d0c5a04cc0839749115246b411888a7234e38f48d18b172a862ba2118cac52a862aea083c03d00521f5c5998af30c8a041a033c23121de019c11886591c1508c6033906712ea019c83390730462147c3a6907c84630da405c823102be044c0338ed520e60c3409986590af649dc2ff457b883a412481c82c10c5a562c738847118dd142e16b81290a6603ac066439992b6057c0b0812d075507de09688ae80cf19640fb823100ce43bc7cd85df06d202e432c87c512da21bc1cc84b70a16484cad985228a17019c8778369017208c47cd86590f8a21bc1cc863d166e194c2ef850b014215ec35e86b727de0b9c0ab83ab064a168c3d985d28af716146ec450b90de2cdc2c2920e873325b43298485266a1dec4ea89fb12a50e4690995b3045f1bac2ec40678cb2019c0fbd1a30f89019e11880670cb217fc49d81f7045e1a1c8c1835fab66057a117d34320d20ae4162900729323b220fbd019240a37c4150949b200d019e118813306d202e432c816b0f8a468c4b68391046219643e291a306be12dc0fb86ef0d7a1ae435b855d019e08bc28f8e6327de) (q (ReplayFast.packedGroup 6 0x6ac315853906d20514424814906ce116c5bd84510ed2111c38c88d911be23845c487b10fb223046dc85eb04da2d1c5c0821b08e202ac5ae8cd5109647a416489dc835705fc424814906ce06c40d5817f1092052422d835908de11443b49565088e236446f883f2a9609b419c8b6705da03f410d965305f10bb65a18db916d906ae0bf8145109205241b38b7d17061da4ab283eb01fa237c43887d92e2e4e6c5c0417f828a17f40a4847b23da2eaa0a2c84902920d9c22d82d127ca214423b83e502fe05140d58ba30e3206e40009562835705142c6862b02fe06ac424814908b60d9c9f283e510a20b441ac863d0372163423b8b69178a559438c86f312da238492688c110b506e631584510ed2559438c87b111c209b443d97f105f105160bf884902920d9c428814503632e845d180fd036221c45cf414582fe06ac424814910a211c40a2862d05da2eea0a2c45b10a2555407e887109560514089976e835721240a4845b06ce4f941f28851039a55543168b4b16862d4c22887692aca111c0d8951711be2d5c5a7817b107e25b432980ab0bee0844b4c88850ffe3bba0bfc8490292116c1b393e529f60f9423b8851039a55541688b49171a2d7c5ca862d0c8a1bcc2c2817f17261c642968001088208b40d58b9912da194c92688850e621ecc3a78301117a22fc462921b10f2221c2b8951f1282131c25685df0a4e1ea20d5c5e30eee20ec321417f90a20d9caaa8b8d27ca07345a483e508ee116ca7d82d101fa481cba2887109560be48e4844117221bfc8da81132ce2595400b8357045a06ac0bf95150eba3a541028b990f6e17720a4c849029206e46e98a0d10a2467c3148911122619143bd89171ae9244e5ff8c19123e245a488c149109203e46e98629233e214448889130b1a5b44089815c92270cf468749118292212442881b9121f0cf45fc4149975e05247998149121e1964426833d168d243e3168849039a2d4c176d4d5233905260a482ed0c8a272a485d1ad2ee50bb617687db869e2d7a176c779109207dc3ed4149909221bc5a48149067a0bb20a4c849089607dc5a881492ef118f632285e30c7a46f2484c6532a6205743d980f501d230c42eb41dd881e077247ec47d27c123a622c89368c8718ac32148db9366557a468c02911d11e8e2ef89be888b11143d141ab84ee06aa466d7c900d506fe50681be919703d448948af807a281a446c45d259508ae22e822a86cf116c99440b986d202e2016c369005908b60bb836681e303c411642ed86d20bb201ec1df007922162428c8a90fb0504823486f839a0222434c4c912211e7e88890828bd717ac3cf4849901e021465b862d2406238c443919d19c1211e48d8216901f1b4c1a28c968f3f1bc42c9879f193a1d3a406c15f0d5e0582403c8db09511f7e3208645183d1f5e320862b0b1a12a23e7c6d318091ef60cf820e8f5317ac5c8477b8bfa09a46994779867a17f2321c64315710f8e24083e2837706ecb2b47178c5a19042548a188d371ba49d944958b321252342cff522ca16bc8a7463da9ca211a303c62d0951181672a8d788b8f24cc07045a1921621522c7c3491499161e1a78a3a8a871a6c68d44478bc6111a24ac58514e9111e1f58868873319044a44395affa02221b9c7772a390cbe4e089f1245a043a195c53727d508ce28583988267142c497812d075654f4017408586d2021404482ed0266181c988806682670da4042802d0c5a178c119832b06d202141768473026600b432080670cc6425445481af235a0dcc0c89571037e16841978cc286e72de41978bae84670da4042802d0b5218b4537836900ce0214176802d065608cc207835b02665cec5108a8b1bce1d8c73e432b86d2021401685e306560da4033862d010a0bb42398133005a19042d486590cc6425445481a3235a0e540c8979716f10cae1b4862d010a00b419585a914dd0cae1b48067082602141768473026600b4738973b212a048451081af03220cac3bc8a7e8467068454083531ab104ce1b48085005a16a40448133186a19041b9413386d2021401685e302660da404282ed08e6111c317802d0b52019c32c8e71134a425409088a90346202cb9a832f02f60e546bc413386d2021417684730c5e00b42d482331ce2048409988cd1af104ce1148369010a00b42d48233026622a440582ed08e618bc84a81a3088e019c32c97ad072b104c1ca444786d2021401686410b5202242238c35092a5654519449586d202140448bea888f18bc1b48085005a16a4176806708e6111c1ad840f092a150c53789a5212a22a40d1880b2e6a0cbc0bd8a8b08b23cba2a1c9b91c99125631785a904665cec52c444788e618bc2d4844714de42540d78a80888f18bc214c5e32e7502ee46c88e3234e1f7405d426b9016001a0a2c5932ab102ee1248007a34e086c1258261000d027638880010771021603380bb013a06fc0c89571088e122404281450cb21f143959085085230d45f68331069e09aa214c4290bee1bfc1a0c74920f90cae10b820f0bbe5c12042c067017602141958495068224ea24ac5df046618b467084292ed22962195c0850bbe02ec033809d2aaa10a4b704085888e0d242238489010a191405d80670cb218b43e28663114e469c4078cc31c7a339a042c44708da122432980671126504c24280bb0cb2) (ReplayFast.packedGroup 6 0x6c460289ab023506c613481b0828f0bb431681bb028a00f40a9954703be02e40a3933118e2044c18392c5038e17b420189212aca1da43ba88df11c639a43ec8887144a1e9c4a089d10de22eda183cb89178a0e642f695650b0a1ccc2bb414785da051401e81532a8e051c180c8ef16a5051e2c2814685db5a0c0a241bb82a6051401e95470c5a1eac2f286410cb20dc44034153828a054c04482ed02a60514044803d12664194070822b2d06285450b4153837617f40a281df01720cfc514815311da29ea0ddc14503760bb62cc8146837718b42f6956511c6221c46989411461051e4c69564828b1964424814701120da40dd82ed0052467c0a292c5156a24d459c87690b0a24acbaa42ed828e0224129c2ed109106ee0a3808906d2212422d847b005a500499881b30cae579c63882230c06582c2208a49136e06ea0a3c2530c5a0c042fe956511c6051c57e430184a602e43168301157e1e345864301aaca238c443919d158e46743228b370cc5094e424802d004e03843208253233e0c042fe84a70c0d0c06316847b060225341834301805a009c07091ed126629da129c84904a60c042fe4371aaca1da45fd425390920cfc016825314221e3450f4253805a009c07082530672288a180c02d05db009c2e34253805a1e3447f8608847728a41c08a6c82a7054c514422f867e0d2c41341d180e607520e7d2f7295a08ea0e6cffd05563af20dccb250293052469a41ab89b2529403e8252830b1a1c9d9414983022eba0a2c395005a05140a48447163105262d4933110ae31c4093862d0c8200a401681c506da12a42c98b2b12b6128a0a2c62d0c82161425440659f26169a014c02d007a00a40328645028a23440338917162105160168067007a24cc5874065805a06acbfe8185029200b401e8065005224d40a2891711a106160168067005200f40e797fd005a00f403281cd0052196432b9331090e579c49a81b9030a16f20e7cac515961f5c55f41cd805a019c014803d039a2c1c5548b0b162211240e841cd805a00f40e68b210fae1c1a0e6c02d005200f449a8917069e2b6a0dcc91715f505260168149035700f45644149affa00b40148c71266204ac0d58611084e27e40b683cb029239a20d5c03d14fa2bfa0c2c42702da275c0a4c42b084e118c7ba909b039d0516016803d119a00a449a88af0951019605c8089157d001e454880b114e469c8ca846d08921914317822f000d00b60a28149109200b41688065045219640c2845b06ce5334aaa847708de06ac0dc86530bee25b48e18885249a242439a87b302524a2c19541b98c8a18bc22b91f32ef222a4ba48d48835721240168301030b05243228145109200b431781850356117c0fb8bf1106506ae32c87c5030a1dbc7258d790b0a45e20c2c1490c8a0514424802d00ca02ac224846d0b6a0fc42038185035607dcbbc8c728357051403280ab029211b42da83f1035634a20c2c14500ca02ac0a48849005a11b42da840707ca19143c7811e8293212401681492aaa07346038849005a052403281cd27ca0f94237836708b60b446178c1306b206e46154149909200b40e68c1d030a212401681cd028a301c22f814918265a742b74185909200b40e68c1d109200b40e681450c5e19641fe87c505da061460942ed9092073493b893304970d3c5ee422f889e22a41b888b2805b0bb42fe846b08e619140a2806501562124016847b08de47b422b822f02425de46a2422f8c8a092c40b880b270a0582016c14508d60bb42fe862f045e00b43bd82ed0ef108be23981450c5e077c2f1822e88d70bb42fe884910de11ac23d91ed036111ae17685fd109221bc3bc871e85db05141768065109211ac23784a109560ce464744ab8c8a113cbbc44a18c5e09a2235c06505da0514322844f109211bc23597791a1911ae31787ee835711b40d542ed90920194176846b060e212403282ed08d611bc0a2844f17ee12845fa446f81fa21c2235c45b08f612441b380ab18e24cc4be68127160a0c4c42b82050a4e03d425c84ba85db0bb42358bf90e3e0bb4487846baf9a150a176c5e30c82051403280ab0c5e212423582ed0cbe22a440589e9019e21c2235c065015621246389331024e0c4c07a816085db16340b080fd133506ae1fe85b480cb0bb442481ab028a18bc032845b2aaa11ac69e91f32f1511ae4248065060355540a2862f23ba238c3ee89e9019e058405291c881771ecc2eb4065860221240a2862f08d601946b68d2f233a117c48240658c8a0514317880f03be0504224846d00ca1db405d91a7237646543cd8767000d11ae18081450c5e3ccc3f78d6c860321240e681450c5e308c8ce88a9235a47748f9845f180106ae0d5814505da077c1808645028a18bc684847323ba236447191a70fba092c4f48113019e0572180c5fd0c5e11ac2f1830088d711cc317822e860300b41348d3c84d709ac42a41ab85da21240d5845b08f612441808bf306722f52180c84918e24cc409581b304021d7a0d5c2ed109206ac43785fd067a305a0d5c2ed0cb2213460b81ab17e50bb637f85931d3506c619c8bce835711ac0bfc5a12ced05262078452828b21240a28e0901f205820a2c145109205241b3817f16fa0ce45b0417f835605fc0a481b12aca111c46c921b06720bb432287fb16d106c60bf83eb06b2))) (q (ReplayFast.packedGroup 6 0x78e0a380b8836306c4a6181b1046e078c1a98a76851319444634237846e530c0d84237836208dc144829506a6041451983a9073d0a560828243052a0a741a34295950246f41a4884314b246b48cf968d15310a260d88237020a0a2460e8a8b0752271c66586051ae90a265458d59051246f46658803108508de14a8353046d0a763b483fd0c720884231919f013608f41ab817b06f2540441e8631234e364ca4a8c2a852b08dc0d882890696332a144c811233e033c6ba86cf1af108de11b8269873e0a2452842378362193c082847d0c7216a4110846305a20a74408919f047a497400f82910b4e08dca3291fc8363001c0d88a7904bb001c1a88c6c836306c411d825381720d0c12641b1800e094c08281b108ba11dc11082d1233e26bc1d493e529f647241f2844106ae08b40a28e5308a21cd43db94650c4e18a43d688df107e0ddc13682fb11ee3d3c00f92ab2c21094ea9181b0849b001c64f423b800e33a20d8c0890ed206c40ddc0070f8a0dd41a4919f14b506c600387c506ea2a6c38c8a9f0afa4a42044c7c5011104160d894c303760d4c0d8810503c755cc69a41bb836255cc0828a768363001c5518351193d0686003829482a71c6c38c8cda82a310b488a41058b5204140a880071a3a0cfc05c4151a66206cc2438c710c7219441108e990192189c3ad89b70b4d051e0038e848237179c9cd410582360d4c082411b9c3a0412088c007022e045468c4105820a530c681833f020a530c5454105800e347400380b9186e001c1ba87c5022a584c8cf810511b2469c1269523000e359a082c007240618c46cd40b9800e2a8a044c00706ea2a32042c0071af9019e03f92a8807b10b4936402d85a2117c7d68f70804f03f490340119d4a175a003c089000e0214242944100ce004401e802d004e0b4422f8659020a02e40448007010a1214a208067002200b483297ff06a6229c8d381111c7a0542088c34f147902e60448007010a1214a208067002200f4016802705a2117c32c80b9020b088c7be87c5286a5ad408840b9807a001c033802d010a4194044848528820044316974911561f6405c8c0d06622f4c2f1837281730214033802d20ca229c8d38e3d1ab100a660c8b4d2cb628b2008c45f081e1c2c0ee835b1faa4bac2e640078172004401e862d023600b40038cb1036200a4534919d0da622cc3a98cae8053022405c8011005218b408d8007005a06c40a3812f2b92068408288a4828f054c1a48146800f046c04480b9000e12140978fb105a20c8403f9611025e0f1c1a7811e800f046c0168011005218b405c8007180e078c3ed4007957e2aa458680072339046e05c83530022161a014c0890022046c01489d303765ff40a941bb802200f408d8029005a274c65881b1017211b438a8a68823706ec08d80b8837741948cf80b90c820044225977906a629ca0a3cae703c62dca08dc3530022163a05cc011007a34d2044c0110bfa0cf400885fd011200f408d802d01722ffc58385ed0c1634ca08dc0110bfa022401e811b067e28b208dc147023618bc00885fd0852046c317803d0375051e83288488237046c00885fd011200f40a3868d1699051e8cf88488237004404485fd109200f40a387df20ca2fc4a6f88a7234e486c08d8e4d2046306c2bf8c18837729841348a8882ff12143c2890124c905461a78a22828f009c424411b951e28b2008c0110bda559447188870cce1da420188df0fb21d343d3401184a6046c0a38933109200a407e84510c5a00f432c87692aca3b940bf83fd07ce237c2338425107e0ddc13682fd0f8a1c8c39086b11596004458e4147807a2c9208dc02d04a500f608d803d005a00a4bfe95471092116c07e82d103ee0bfc388814702a218b40dd823b23e62d244798b8c8477205c454919d180a260c69341bb957e2c3432285cf10d905460a88849023600f401480fd05a2116c17f87112a8e5ff40dd862d08a21ebc6df83008377212408d803d005203f4168845b05fe1c44317844f258656b20a8c11b007a00a442480fd028e5d1422d847b05a211041ab82f904da0bfc3889547005a18b40a88aab07d611440dd4151807a00b4014811b10925ff407e82d108b60bfc38881472e8a11ec220835705f209b4227815107d6113c31681bb8ed21ec20a8cb1902a22b020a3c47b028e1cdc59841a1810a32e43698d4c820b22a48d69797196d00f608d847b1092009c01e8657020a27d4aaa94412bf6097417441059092009c0708253023600f424a82f308b6088c04d82d129a2195c23d940126624f948fd83d10402221434f80030eee318201ec11b007a5554082403d84a61254424802701c206842f286671152229c8d3803d023608ec8cf81ba8477009c070845b145208ec6f491f30226158c50c41a184a61254424802701c2046c16881a105da0c1c55f8b0d022e1c0c38887191c862c2a183c253092a046c424802708f647d490e85e3028a416c39b87b3040a08340018fc50e1e16cc9d9904a85db046c1298849092a068401380e10c8218b433288a90377116c8f9835116bd068601380e108b628a450081a129be29b4454952323e61c5a0d8c08515ce1b4c58641538f9e2f8a0a3c2d108b6481cba29088828b0b44221411b828a077c01e80b902a6551c0a380890bfa046c5a4878d1729046e31681410bda) (q (ReplayFast.packedGroup 6 0x89c33f843f0866088408981ad005e01ec03e8067025e0bec97885651c8a28da097c41108260f9411282270cfe088c6f685f70bf218243ae80e080cf56fcb3489891b660ab46d4401b80ce12d405c8479003636e4ad1831125dd019e23c801b0caa49b4033845d025e375c11c8141038e36e4a3c84b52c1606840ce406788f2006c32a926d025e375c6a080672dc904be00d84b504561a343958d9720bd019e02480472eed006e23c801b01c20414097806726623a3cb044067825e11e422e818d27ca0b440e580ff04ae25bc44082e900cd0636097847908ba18440c681cb847e07cc30995e6831b0c2402781cb031a132a0e5c1cb061304bc00d80e1020a3d7442f863b1385072e00d80e1020a013c9719330825f4cc4638801b01c204140e281cb138a01ac25a812f2eee22049898308870740c476681ed1f510c262ff81db081a1dea097c1cb0036038408281c5138a01ac25a845d0ef61de41c1401b8f0231c400d89f9025e03cc07389ad0612095a00dc47908ba08e411f86132bf649b4093801b031e25fa3c0c47908ba1e0411c823f0c2646e4afd926d150e0a2a3c0c0f301ce2f920f9c239047e495c0f9477b8bfe17ec358893884af11e422e822104ae11e422e861323023d72090c64302421962320c1a10c811de60638e408edb16140d385428ecf12ec1a485708ec718acaa584288e43117c2209307006e03d439041c183821d4a3afce6522e61d143a691868ebb15dcab585268ea7109c3a7c33909411c8e14096cc8e4310bcae9471f840225621d7c51d075d041e23e8787020d1c5e25a839a8e2b11249de4007800e5a22385c0070f111c1e003894480d7001c0354703800e1f32369c0072f191b3e0038c148d63001c7294695800e5a9a346c00719bd199e003967a8ccb001c73d4663800e4eb232fc007236d19660038acc8caf001c57a4649800e32b2322c00717f9190e0038b028b37001c2cd4641800e2a322f8c0070be118f60038da08c5f001c5d4462d800e34b2315c0071ac118a60038d5c8c17001c6c74609800e30da303c007167d18160038d808c07001c68e45fd800e36422f6c007184d17ae0038b588bcb001c60545e3800e30822ebc0071651173e0038d708b9b001c65d45c7800e2c4a2dac0071aa516ae0038d388b43001c5a04599800e2c7a2c9c007156d163e0038b2e8b1b001c6724587800e333a2c2c00715c515fe0038ca08aef001c6364571800e31322a1c00717bd149e0038c768977001c64144ab800e2eca254c007178d129e0038b6e8947001c64a44a1800e323224fc007193512560038d1288e7001c5c5446f800e3462235c0071675119e0038c32889f001c6a74447800e3632222c0071b0d110e0038a948853001c6a14427800e342a212c00719ad0ff620f892307e324747ce43eb8026007cbeb43e7810201cc29243d1a8d214921d4d07d0e9a419a1cfc2d11d3a479a1cdc639238206c2008c78500210e663c094d886df17cc326953286db049c42b8487038a0db44ad836e872b0b6419343818b0621a21bcc6b727610daea628e76851f0a3c79a42498c72383a0c1c63508964a749e6899323b2214c42a87130e32202c4cb818306d6212c05e80e30fda0cf43e4411d823a09221b8cd0d298a30a21a3c63725ad046e1a4811a849701f47bd411b800e0d1c1fe811b04962f248ee837111ca30e442c929c84970d1c08d824b298a127a125c37923ba0ff44728859253a092a1bcc34f16d90ddebca869500050dce05586fe82370d1c08d837106e6001c1fe91dd11ca216494e8c3686e7001c1a78b6e82370d1c3b483fd06e6477446c88df11ca21043ec8859088a046c1bb94e1298a4cc40d1888f19f50dde1fe91dd11ca216494e88e110f618d43278c250156276c61781611856033c50443758bf22c142944373869e2daa1b8d7fd10990d1e1a3834f18d50d1e003834719762e6c1b8889118150dc60ef8649028a09aa1a3cb97068e1a8c9988c71036626b4052875f196d0d1e603864903be09ac2038c68868718dc481426b88da18d4224929d1b7609ac4294151820a0384acd81512b310b6e3d982db0b550cc61a98e4a860f1da460342f3838649943c2892685db1e1420b429d853a44046e1911d0f2a463214ec7631142370c8bf879b223d09160e18f3684831e4400141b792e21e8c0db824509f644f20dbc5072e410516003890d1a72100464140bb836226bc08280e11b72118c0db82d108ee548ca7d91c3239203b46188241028a194c05d4241820a03842fa8306836f04140708021036d08de3b48c68838345648a284e522f906de0038331053a0bcc3b78e53020a03843c28653036211ecb2c89af233e118c110867923ea1ecc1f281c1149209040c481b70baa084428b82368383001c0e082ed014608448f4817b192a31dc63686312a2d0cc608280e1060f17dc179c0070ede394c17943018382082403b823d0c2a25e214ec007036226bc08280e11b721dbc72982f30bee347c14e8189005e04ec4ec42f3800e5e3437f907885db134c0518dec853b2734231823d0472367c710424188c618542d1824123850a560038a6b153628d41cd8a9e846f41e43a19086836306c40ddc639020a55b407041b1828e001c53c8769020a038434e8a83151a06ec54d863107cd04160d882372aaa041211bc1b12ae6) (ReplayFast.packedGroup 6 0x147c45d41818e56060484290251f5e1e0415094ad2025091e0e591a30f86536c32794c10e563e1c84241f38bf221c405581f302bd072e0e580b70396042ca7d8477243a1e148d183c92d3e1d041bd93f712ba1bfc28f86570bf642ea0e5c10b05c6468c3d981cb079210442478e9506aa091c3a0834516f1072e085847727ca47d41718775234609341a28b790b9a47743b481ca85c70f948d183dd27ca0b8c2e643dd880209321c0c6bd26990dee4a894ab0df50d5611487410cae5a0c3c6410b82161044b45860723460d54b4586b12376238c3ee89670b690d56b45835484f709ec97b804b02c10d561aa88c9094e0d14a7d8b7886ab042c1f291a308fa123c12384a7068a2de4168875d0032026c92e93c506c21d441914247a142551c11d824705c70d142bb424788aa0d14251849f089a1da42be852d11be551441f80cf047205ec171837a835b00343b780071f55042e23e91f5016e4f940858b790f860d14253410b816e4f9408587c30b1a0d1424f410b816e1f0c8d193e50216091c2b886f30ed210040d64247a3461d3c9f292cb08fa10bc1ee88fd23ea12241828141239e108c46f8875068a1d0425181c3143a19ec3e0857f244208cc309861d09421bfc36985610bce13241c090b306aa3d42085c0b70f861d3c96584312996044c23e842f02164f948d185e5089e192c2e683dd0346473c46c91a7048d1d3e05b847d23ea468c965842f08b60f6c1ee831f127a1d3c28587c30f0e1dcc3a086570f121e361a285cc8f130ffc7ff8f9d04de06045bc4657868a195a3c3c67b143a20d40ac474f8f861d3a3c0c71b0e3231123bcc42317b11d3e23e92cb08b647d43a791a308fa4b2c21783db063e116c49e868d0e56235c1ee8779270e1bfc28f879e8ef324f434688d70ef2446415c90a48ef31de415a80048ef3070c205806a8ecb5e4480482c31ffd1d7623e950c8e9f15c425389e509451d062b88585094e59442bb473188fa22da38ec33f06a6340a32dc1f120510f663b4842881b3035c06c8b7881130afc04440d188be0f6413b80d105f10fe62e383f90b090afe12683392ffa180a159d2e70566448c3a3911a85674b9c159874122310ace39e92e6854f0a9c7568f89054a3e02153c2b31d560a9c75442b3857e0aca32ac7090abd192630b84ed1e45185e27986110a0613ac78b46118a0e14144f342cb85960f6a279c9852de2142427991488c1f14547a345f79f9a41b40f590328bbf1854a0545cb881238fa1b1c45f06c516e61d1835b0839161e02084c28133107404c841e87d30fb41f48b06879f12041e743fd801a0ff22b9cfcb1d9a07847d4453da1f2441c29e8f4c8acb26742b281e103de3f1a2b2cec903ca3aca2acc7192fba5eba29ac9c92e8e14a2293c8731ad9132e36996a2886f1bfc21b44b58236392a256c6171b1510fe710956c887318dcb249532886f1f14369907c819b0b4c07480cd0a6a482a1bac64f086e0b4416a8ea7290d0dc623094a7049231c4357933086db1d9c1a783450b0d0c4619e86488613014c0b042e986720ccc2b8425784ae04bc17480dd067231e2174c257067a037212bc74f2ffa109a0c7c6a30ca218e43fb818f135a575a0d9d7b10e3904bea6287c3025e207cad187651f0904be3e194c52fc608fa06ec109003653140d9979d2d2a04bc5c38d151a1e0374655423f912a4cacb4541b38f860426a6281b30212340a0d9c1b30611042618894c51a3617a42048d150212343c296857d0c8e31c409381132662215c31897730e320dc412b88d911be238467d873124361f6443d81c51cd215cca8f8775047e12b43d28d090dde256c29241098622531468d8d152662068c63881130ca2121caf381b3068e0ba42ef836d08961024bc08cfb2ae211a43bb8b870cb604248ec88530e861d1c2dc43118366531432882232b460c242438c7126620c4467d8d1506e2343c31b8347008217142e58d090a6239a42c186f10e7257cc82e4371aee6239442c83490cb632ac4678b86862353146814309a98a2bfa174c601068d095ebf2890b110508ae23f91d70ca249b4ad1834706da18020d9d4e1298a5f34638933110ae049c0d9883506ea53146849331036631c409388352f9a1a8c11582571002531412183710992344212bd4c526625f3442b904b0b063452115c58b0a724cc4a6297cd10ae538432887190456452c11fcd1b09923452115c48721364d3c73491991ec21c920f9c157108d072e4b488de835b40d4b32902e833b1a1cb0f412f8e361c64653412d840e4daa081c7190e362fa2033c12f044a10cc110822308ee040c5ba812d08720024248804f075601ac0cb819d0c1e10341e38067123906764c78000832f37d46d281e11c0d040e0008711025e10fc21981cb0ab25d1417d870511f601e403d810313ea06740d68da482075d1408180010e2210cc11282212cda065c03381f3123a2b7a0f9c0010e92380a0e5c227044604dc11097390aca000438891eb2fb106b60d682ab1c3106b611185850a8623742934067ab7e019c00988fa825f067409786ff0da638aa0cec4332725063600488fb087e10cc000871105f63922097c43308ee124411282270cfe10440978b75025a002447d8053031a56fc4cf933c831b0894113867f031a56842fc824c831b1864020824c825f104c0008711044a))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec7a5408b8a4a3e7c01d40678bde00ee033803b1add019e08f80670ca206f408e808b1772034430095331b0a51b412b8a9281a306f40458bb911e2033c4cb817b0396047c0338dc72eca071c0e78d8528da36bc5498cd301a226b20e7c067023e568c0e584590ca20a54a99406780ce072e0458bb9037a047411c40e38b7601aa033c11f0f86019c08f89730396536c07141cb80d208fa071c11f0c9a530439580e32109019e612808b177206f44cb817b08b2047c0338d5f06b610343aa968a80cf0474596847101162ee40de8459023e06941fb8a932d1638bc3ba8cd3039649d440c8845076a0edc1ab828519120a1c684809b00ce4aa20e5c64b1b1106f608f87c308f606f4bd88d3e837b204c472808b23ba2ee206bc0d72cf9047e08e858f023e110c12b85ed037a357c0e5881707fe49d20e5c08b1772202c8d688f1239e374406784250e22481c3a941bd823e022c5dc844304ae17b40e58427023a163cb41842908b210341ad8d3b102e49cc223411f823a163c0458bb902825a0c381411d823e558408e876f29d6423a08fc4cb023b04743e1811f04ae094a08ec11d1abe022c5dc84570f8617b408f84710e36473ca3b88d911be469c41f82470bfa06f42099555084e249425041bd9abe022c5dc821908520f643b1835905c1047e0138424823b1f0c0458bb9004e109470a844302160ccc213408b823e530c045811f023a551c22181a101760d2c212408b823a047caa384430942163c04580b503421c0c31d919f039e3af41378424823f00ec08f81bd0b9d047e01d8a85023a0d2c8cf8cc4823b0474222803b0b9e006c2f6821b023a00ec2e7811f06d21c0c6db8425068a128210dc42710e6111a08fc11d085200ec2e784450e32552446f883f07b2114410d84430ea6072c3b1826d12c21cac08f421b823a0d44250411f8ede53ac840411da98600ec08e8cfd067e00ec08e8cfd023e35aa08ec03b023a2a1401d81bdaa1655f4662411d807635ac0de8c1704360c14318811d0c7208840a0839b0b2201ac1678d6d022e192c296864f1ed202bc16e92410c4e167495c8837103a2364c008e7885bb118c31c801f002601ec03e8811047a417c763901720964d7c17a808b1bba40f43fc9004859f00ec1678d6a837b00ec0de8581059f35b472a8cc4823f06f42938c16823b04743e1803b0e3235aa08ec639273d038e38c871b19a100ee01d82fa817b0d244298855234e02f201dc34906a600ec180860b2a162a4a01dc0e310aa0b7401d8c2517721124ae18301019a2c2406683e50c16122408d85f51a46101c179811e81c72ee48d68dd10e22202c47880cf07b902f6325846d023a391a01dc3050c16088ca62835314a616045dc844b0432108c53891cd1ee2357c1ab84690ade214c42a884b101646b447889972ee6374401d80bd0e260b3c07144238c1647c442a85e11abe5384b418a04880b226420a8ec088031c4439d919a87ff192c22343dd87ba1574092834f19090f76a2f82fd2add06f612b8a8481b306f42a38a2e81ab03645de80d519b50e662b2806a86f70dec20283ff0b550dee25d83fb0aed001e30380070b690d9e7f3874d1fc90cae2d7905486030d24ab742fb867a0d3c62a42dd869e290216ad50b07350a5623c8651044618dc3e1963b0b6d09763a6918a847308a439389968383070432983c700fe415c1cc933c841f1dbc16e41c1a4424cfc1078529038208e2123ce3d0bd908e61e3807f2c1e0f5caa78003045a17f43bb862a845b1214a9f420f878e0804bcd95eb03ae5ff4b2741c1a67e0f1c27087e702f905660ac825d03820d4425341c1ad0606461a8858482b308ec013c24d004e0d4405c4111834202e2013d311004e03b623d91ee804f009c07680a5041a02ac37f86d3049a0444b2a849905021a1c35884db0381044607680ab0dfe0d9c0138e7f24f903b601380ed02c2033c07e811117820ce4239846f0ab21252088c4a7093e0dec25140278cf212341b380ed08b60b440888191041e009c17f964d01ea0a04343924d0f6e59b407a82810d1203a4116822502b2026a116c2d105021a1c9268f4f00021ac43a48e96841f15440b0419185a20be417d80e901fa1c4484d8001249a026c3db873502b308b4195411185a20d9c12340ed8cf2116c8cf89af01da374c704885101f20d9c50686150c2608e40ac81890222123410581fd21260b54967807d0baa1c8c9bf8f610f81044623d91f481db26bc00d919f0cf2116c05d81050322555c209955501c203b4a098c3113ee00bc3e8820f060201c43d986ff0da60a546cb81111f210ece3d987d283ef01f43d094d2819b07dc168848508be232ca208b75019a0064af6815e86f718d42ac401980321c821aad33100f231c208cc543292a127a088c1110c8a046423340cb81961102171c4710436212c16483b284f7469c4298f5e848f56dc05281572391060604f871e82fb13cc30b86110c923c52099c7c300d302dc23b8497085e060409997b129f6042c13d86770bea17e4106817d02be0584a3780690dfe4edc7cf927d191104cea6081330cee186c102820b02f1060623b81b30217091c0e594c50216468ca6187c30f0a536c327969f016e53041e483cb0e5601ac17183550f0206047fd81a716d90d565eb8bcb0ef22d0a171d4db0f860dec9fb895d25be) (ReplayFast.packedGroup 6 0x8e632781412dca1c3c33a863713c1023e11c808f0dfe0ebc765428986a631fa11cc28903561c7422f814104710a2609881410ede0cc414491e11ee50a260a69062847312148d2413182621c74098822f29b608e2098c13104730d4c270808883570d441a58353188104c627f8289002e5df40988651088e05040d589db0cfe536c08696e483570504241959901c219440d586ff04724f94014949f023908e61a8834b0dfe311c1da8239209d13fe1a9835118fd13ee99b84ce827303049688d41027113ae44584ea89f3004c26144f7a08213e483444f19e8e56740af44dd819a02e2234d0331d9e079c7e643339e5245b424b91588657581cadb4307a8fa15ac6fc921684f72f6c13d8351146509ee13d8beb060e0ccc5fc430784f62fac304832b0f860c1a195c60904f62fac03483078692307213dc60929b6036210ac5a30021083e37284dc84032724a5f8e7f0115060633994bf25f104662fa811a805300a408c87c3041a19dc08c4029823208041068207005206047df821504f6512a0c0c4f101b330741a78bda805302ac27d84f103020464100820d01b20dbc1f2933100520c1c2078785041d0c1e183832b06a62842195c46914665e84615430794562d2cb2d8c0e81b302ac27d84f10402083407080d900064cc4107840f0eee2f441a78c0c81b30804998820d09ee13f405584f10302046410683071ec258a420b864f2a661c9406c832b0f6a39cc16896d489fb089c112867e8657117c327861f06ea0cac24296d486572ed43df40d9821a0362183c40f015603842788201041a0c1c3b7832a89f713c408c8201041a1bfc05585170bbe5dec070837726aa4dec20794e1060e0cae837832b1f9d13c627d84f10232083486186370ce2193c08c44fb89f613c437f44fb89f613c41068f47093d13ee278811904020834251449f893e413c834846f2081114622884ab09ca416a228d03f08a240f227cc2e320b9127e27c849f09ca40ea27cd04d08e640fa27bc5110a2e262a278c0ab03020464106864f09ee13c4a998a8b09f20d3c52144f988da0f9409a44f7823208343279533030240dc1a9965b09ed0fce1f98e7889ef0d4463d44f5869e2a2a278ca13069e286a276c4ed09e244ec237916289e3123c233914089db455489982e32299128e32685df211610fa244c35116c5060608c839b040e18e411e842f11ce083407385df030110de8388cc084f7081c106820102320854328926d0906582c7df42158ca249b421a8fbf014a26b42ef8178823308542088605086e02ac1008215081e104408c834d0171046605c857709764cc42a1827b023110de10a8411086d0856106824d091202e405584ed004e104c9fb82150ede1ac41d784a322fa398c27844a3894618f2279d0d5054242ca10ac489017213b4209802727ee027c055824d0402083410a86ff0ede1ac484f980289e342e415090e089df434c15090ae89db122405c80ab086d12262708141091213b4270841689db050432044e1804e086a244c4890172068420b409789c2025a275c4e10b3513a627085f08967138425944b189c212c2267c4e1099d133627084cc807713fc01d44e78a0200ea272c4fd0075023e047803a89c7160c01d44cb8b2e00ea264c4fb007512ae27c803a894f141401d44a38bce00ea250c4f50075127e278803a892f13bc01d449589da00ea247c4eb0075122e274803a88e7139c01d446f89ca00ea233c4e300751166284803a88ab141c01d44518a0600ea1d7c6f500750a5614a83ae848f48f4123443f8bea10fa165c4810595113600d81468023194c00843eb88c60faa225c51924cd063e0ef89ce831306240c7411b8912046a224c1ff1251042608482be888f050438b444582820e6a1fdc141036104be09782be81bb037415f43ef88fa24021f6c3fb07de31821f4c3ed07d22b5a1accf472e9a06da171c4f7007509861a78576817b1a5432f848b10a6098417180bd0b32598c31740bd86b202f2171c6592cc617aa05ec85305c611ac05e8592810b178c2d580850c52175c255864b1951110e1a7876686231c1c188442992c60bd40cc4427a056283c818414b9d9641740a58f6c865301e4194437786ee5eca08ac70d0c4d040e08192a11799040e08a811718b10236046803a81b31cac06c81031e7d0a662de8298884b1d843bf927b2b1a14cc7524423a452161a203c6ed0106193491243ffa00a0adc77e43f980761bc483e43f580e657048ed81d487bb2dd419241db842e076c03542f380f24b3a02ac05505e6298a1ccc21107310f66bc9803a876f005c00f80b2855f0abc5ba815c876b1bc401d43afa2361d148824257850a095a1bdc74d20c50d5e1578906860303240ae42e1a22e0b840f281ef1d6d0bee37686e101150bd6012801f027d0bce07a924f12c50b867d98f9903d23ac20dbc1b70a5600ea0a4c149069e247216ec03b0dfe06da167c58b00750a563a6874322110a1e379840b22410a163a6920c84df14fca42426d84b6417c3a6907484b71d243a5905c84af096c82e4253819a0db2123d22127660c8211cc4c90075086e1a583510ae106b635881ac843306842da41cf875e131407d81608397527c20e41bd927e0bf20bec17d0816101c1fa8b1482fb172c76b4091812200ea08fc37b07f2175a08ec52902fa00ea068c53d1e92)) (q (ReplayFast.packedGroup 6 0x2e20c0c861038648dc3c283df082210fc3e2415191261dba0a1c1c325c50456325826a817755cc05d4111885e0a5a080c549102903ce0df81e281131ac42ff808905fd03be0f1841681cf0584079815f04221fdc03e81ce819701f404540898bf6181a039c65f23ed00f606581148037006c15f844d003700f400d808900e64f3c0d84073807a18ec039823d113a529c07788ea80e700f404480730ca218ec00d842d0862096423095e724da039c080819b112e1fcc0e387e90a9a1054123808b02fa5994198903481cf118401e90ad085a1944936816d22de0964218808900e6467c31d801b0aa6568c1b7841502fa1422044c0fb1162050cab88161085a1cbc024856c807b006c0c0808905aa194431c81510312239c11e80f301ce0c4c01e40898302006c08881bd011202e2088c2bf022202ea0c0c18105820afc08842c186e2060600d81310ac2006c188818101720b0451f83ed080a160419e8a38880b0cb4970977c87db006c0c08561062202e41608a3f01fe1d62160c0cf00360adc16083ed01fe14a21f6c2c1056e225c20a89df2cd23ffa0c0c311010e158400d80f901e64bdc0448639112e10541f680f3112e5ff40c080e70c72194407c806b085a08d42ca89ed1ad21e041c143ed801e08f2044d7fd01110c462b0806b080a03e4bfe83ed01130c4404443ed81f24bdc07997fd003618e444b855b082a3b040c083ed10411016035801b017201cc2b28463130e1014b0088208acb02e4039872b2fb23b322b0c56f0aca20442b0806b00361cacbec841f031e40c22b7c01b026115962b0844d889a02e22b0c2bf11ce18e432895d7024e529c2168a870ad9156e38282591f7e38d411e4559883e13222a9c55d0ab614c47a993a113fa022a039c55300e6386caed88e68aa719447df926d00e210b4af140898036022221bc34f086d152631b93c68a8f154c4a7453f8a7e151c8ab846722d1151e2558473229514fe8a19131092a44e2279c42d299d0cc619892b489171a1c10f436b8e7e4182169cec70916412a13cc0cd08be5d140b0815d1dda01c4169836b04f204fa1b5c45f2e8a3bb4169816106b61204a30864f05fa14fc3fa836b13461afc1c283ce89df13bc23384f28a7f117cba28eed05a605840ae8071019a04fa1dec349077914f660f81a51ab514b62fc91250a45073e291811d0d76073a295d4c30c72374c296852b199914b631c8dd306922022295d4c30779037619e80dc8a53107cb4345278b72107a292cec309563b2a264c5270a4a13242558efe8a4f43cc77e84e72209142676085092055149677c845521ed142626490268a0f132482045059fe213247f545038c721522280cfa10cb6413227fce291c3e00ec23844f79fb63aec1528fe289c31bfc13144dfa2d2132479244bb8956139c78f42d789a6137c10882d706fd0176326921300ba5dea065c0cb0c4d12468029627008a3c22137ce8f12fe043a068c53d04de0342241c65108fe475c93681c513a10a261448ec688e33b2c2418ec8820f041c09f4451a8de430c0b0444388a213da131c26308864104233904e888712ac24a903a83c7078c30284710e161a7408d80cd088511c633182530f8a3942129c70b04a60442235c45b2445111688290f308e643ea1fdc53310290cdeaa380f913dd0c56be680b9089a0444003c76f000e00343588faa85ff1dbc003800d1f710b2642b868f066d05960b280dc84c7412c81e847320b905661da905c82430afc05c40e381c6048432b858482430b7c0358121017204440ac83fa824311ec22d846b0b4201acaa382bf0b26196413185990d9e04842e391dd285a46f2090c2bf0cb211c403580fd019a190c090873314aa205c40d91ad1072374438882ff05920c542c2426388b6098c8d185c684c7042c32182bf0cb201acaa385930ed2477446c88df234e1f6452a849107ca098c2c243fba33e164a0acc22902b10fc64d0815e869b16bc82d425d8e96097214cc5bd05322be2195c2d108fa47345a2422f885a4de20dec1a107f5055623e82d12bd904c61a88130829b06f42ae4131826205540a64195801a0fc20aac71d0446023c1a984bb03560554b4191cd18c505560d585810911053e34286ab0b6216b47f6414d86a20652047c1550356023c24282d1029e0504adb832b2bda4f6c38294d111b65ab4ac882fd082a4d4c37b8237029e0d3420a876f029a442a047c14f0282055491a8c71045e053c20e817d011e3e2a0aac14f02fa1112047c14f02fa10740a68ea102aa1c3c047884682ab05540be8ec0829b05340a796930e0a3d92222c41d2056055476043e9a05240ac24b8ec0869b0fa4410834d07d9053e0988239029e11141a883530e3a06ac63e8b6317a631bcb0b863508ae205c8d687ad23e6117c198448389ca3b0a23bc6ff093d111e37f811c845f040c1a69022829f053c11c94db045d053e11c814f216106ee001902d0f2a1e4c834414f8472536c0dd802908ee47b43b78447011e04c40a08ed1224e053ca5b92d11e8106ee01481bb08ee47b40a084830ede3b44893814f2cea3d02241c477088f47b422341bb847205040dd444786a208da11cc4e1028d023e04785f9028e023c2fc84e0811f08e4270808e8473023c85881410bea04140478131041a1f0c11c4105820a0382144d05d09ce40f2047c08f0511) (q (ReplayFast.packedGroup 6 0x6242b4813913423db20b2c22b000d050e003806b028a095c1b781830442038c0de94c10f66059400140f9800e01ac1b780e3028a095c0a180f9037a53043d98003030608840b2c5b3045a05940eb41838c1e0406125815e81f3001c035814506de038c24183a9027203e40804143800e01ac1b780e3028653c209cc007028a01ac12b836f04660d8423e80e3251a020c3d983db083e473409c4083800e05140358637010617cc071922103c6086c3358257251a1b9c3d98003044208e4241823d0b6608b403f83cd07a60f1c97481d5084e55c40ba95b10e72431418f844102d2057422f80cf13fe2b3c1a48182847b038c11dc57b164d08e6003806b028a020c2f992210436088412b87b300061b9c946866b01c618dc13e934f02ba08cc07e854f0c4e05d411685b3077a2bca116cfc50e9a3f22110d04f0e9a412a10dc145075108660b4841f0529078e0a281e2842b09744aa917083c7095c37393b706bd06f63278006810705140418256835708b4003408381060284053814500d61b9c46a960f0a1600bc0d582151d0506ae04180a12c1e029c03588d50a1600bc1b0822502160c7418c86e7096e14449fe844103560c3c00382250efa16941b2864f000e01ac0a2866f07720e34306910d0e961d344ff908322ae45ec2d68ae08363001c3738637272a195413841ab800e3a940a84083800e05140358637036e047425c84b7080e1bb491080831b8206ac0d884252c1d06c600386370bb609c438485470abd06ae0039221080e051403586370ebe15542a5815b1efe2dd4932921e83072ab44de8aea828b001c03588a300d61bfc07f80070dfe17cc071806b028703f409cc9ff159e0d2456b41218ace1b440c4411f800e19340b080f702be022c21185550a9a1a1c344875f12ee151a08ad34b064903fe00381610a3e147421c40f980d603f414c40f3800e1574bbf94f081df001c02786af02da0fd4020863924f1036e003864d0dd61bb42ee40bdaa22001a05dc0771ef502e62be8a4480ab001c231863900aa08f2044c4cb059e2a6202ac00700aa03fc4084073a90e001a02ac00708c60884a8580bb0655009ea61800780e6009c0ef8007011212040398239004e077c09081390172118c07c80bd021647d4bbb860301b60faca71843b01de1e1493288d507c601540a140ef80e61ac401381df02424ba42ff85fb1fee0ce43b6857e817b0224039802703be1f1434e876f0d6217fc2fd9184811301cc01381df0362022420c9534811311ec01381df047201cc23540858f6e0eca039c073049a0ce43014073847204e426e40278c0e009c0398085233e0db2042c027010a022405e868d0e561f148c88743231502f60448073004e04e405c8a0d010a1f14358876f231e1d0c8c9408980e604e405c808910a2283423180f91eea27349bf86910e4502261b6802780e604e405c954700d64c4409c80730172551c03580270ede1ac40d5407380e6001c03981390172161404480cd0cad02262c283390c8501ce0398027047101ce1b681e3017a1814090865f095201cc8fb844e80e712a4090865f0cce0b7c04480730bc902260908695095204e40c18114810b04e405c8085037a04e407980b90216180c17480850dc203cc09c80b9021650cc22d86d701e623a409c80b9010a50cc22d833701de499404440f381de03cc0a2811f2a69051607980850dc21be447a836c81e71c2c07980850dc250cc9a98e1706d903ce20f80ef827202e411d8245021603cc207836d10a203ba079c23b048a04e405c810b01e604e405c823b010a091408587c52866086c0a2821921520adc7824245843608ec04286e10e16519ca9184110536501c00f80130f7908ee09c80b9010a06f6731966102bd021611c81bd024204e405c808518ea012c35e845f0476009c8d1847b23de4d3437f92950df24cd41be945112a60284746861b03ae4a1c220423b837a02141298c74817b04e405c80cd0e15021611c823b010a078c0de8139017208e404286ff014e116c05083570216180c09082f513321b6c36b408584720214013845b037a048409c80b908f647bc37f93970836145c05380a106ae02f432985a326b617542e9922f26f6534a05ec12101c61b3c0eb85fb1f8d021611c823b037a086c2548121027202e433284570e1612140668085017a098211dc1390172118c07c919f13dd08e612683450475086e09c8373017106f60de824c84331f142bb81452cca44a20e7d09b26a5071e0b080fd234106f60de8ebf05423af435e9295037f3b3c3a28ec6837b0adc1558ffd0d7a4a5480f8745202d06b637b96711d15068676f82ab213106460268308824304e409041478e0a0be209cc1390472064209cc1a10272077c3bd41398272051c1a88542828f050418a4139828e04e419f8602827306f43c292650ca605040d0824303be06b410d845d233e1f1c2b1839f2d620ca409c41ad8342077c0d641bd83be06840de81ad835a08620dec1df0342051c23d92ee8363100c1fb862c83571cac3469080831313ac26640c98192030490b41818d8240420a8c5a32ef504460d58268813f49dc0e181810bea06c40a887c508ea062404f810b02224ca20c4c1810bea06220d8c4110f89052e1da814a82a306042fa86ff02a2091491b88930da61ac4199419b8996138c98c41898472) (ReplayFast.packedGroup 6 0x39402b8143200213820a1d04b05a63b1c81e84a108964172081cd690602560a068c6ff01ca034413140e5882a0224b7680e500ee1bfc14440e5a13648fa02bc6ff00ae0394b7680b5036d015eb76849f00ae0d62072d6ed21361bfc10f849e807700ec23840658c4252bc03240d389b6127a01dd06900764102068c1910981030e93384bd218612fc34380e5023902e60de83ce80bb08f405b40438342084402180d1076a02e412686ef0a421a9c12e822b0c32015c11d8029221a4b942e8876f2432084c1b487a10d8e07348028103008a4754139882510ca12c402e80c30f6a0c0a05cc24d04ba0d0c02b83b902861bcc06985910171034602181a1049a00a40688057005207743a390f883bb093402b879d0e8e44fa068d0f30f3a44d202ec5410f3a0342021c1a1008601748204103849a00a4109839103ba56e202ec24d06ae097402e93ef0702174a02ed3ef049a09741ab81a10052174c2ea90f121560f5c9bd81fb21a244cc1d082a3046d010e126825d03420d5c01482cf0086145c2e9937b209a40a43cd90548087010c12685210152097411586190686015c1dc80290286017418a82130ba2040c14e86c7283e1dc4a939498820704ec0818a9905ae4172081cf6d06a2040a02ec24d0086518c01487008087010c0e1878506e9010e02b824d0a4209741a183b904760d5c014814300ba010c2e882b122d244148ea90d91fe20eb438c8c7285630b9c16d82e50562425c7ed853b075a2a642c48d6285cf1ecc15942e585b60a8c15887b30e7a439a16dc0d305af14ec83a40d3953216246474043849a0d5c02e805705ae097411580290b52077c71081fb1f4e010c259886310ce226c3ea84e9221e42dc86f82a301a50b5e35a86ad21790b3e12683430342015c1dc825d028611dc9f7808920b908460d0824d00ee028c23b41cd872e1dba0d0c1a104ba09340a18145005240a20d0ce9304ba09340a18145209e1e7412e824d028605147499153063a47fc3cc9154828b013403b85110161031e3a6874b22f501860a286df288a224c37f814509a61b7c99e86ff028a145c28786df00c2497c12e824d063a08ec02b8673018e534c0d040618dfe051428b850f0dbe0974126831d0476015c0ef86f924be01843c088f5018e534a030cecd20864074835908100c227aa0d0d1d30326073415b82a105ca3ba429d8cda8327068415b82a11de1049617e812505ce336a0a2c24d04ba0d5c2e9923b049a05140c9962f0052081e29182dc8327097412683570ba608eca09805705b61bfc33f8522828b093412e819306ae17540fd81450a461bfa0a2c6bb06d9035e0b2822723c9032606b887710fe469c40983f280af0b3c0b281cf059e032402b824d036e081c0fd8375277605120fec24d066d051612687008193032416781650af103260fe8029049a084c16781650302073c1088521028a03243cd84ec8423174414e41fd849a0b3c0b28211042e070c0fe94690d820b5c08e85d1065a15e49d896eb2c490cb616781650e561b047489469082e116c8af42d783fa0b3c36081652dda09341ab825d0a1e4e220fec24d059e05940e781b680af015c928418b90e203040af40c783fa097410583570baa134c3d0818b0326104c167861906ea081c3da837f05ae4b3c063815f065905162038425091e0512212d0f308de43ea211c1bd0285105684d821e880f43f4881846721e903260649135225a125489e40c98192451c239915c8193119c2559152800f0324003440591f2001a0a8c151000d09e613c8006880714ac00343f78a06001a02ec05d000d0fd62968006823304640034307860e001a1f6d189000d0fae4518006879b101c003439b8736001a1b7c36f000d0f161fa8006877b128c00343b98ad6001a1d9c66f000d0dee2dd80068043008400341338266001a0f9c1f3000d01a6034800686eb10fc003437390d6001a1b8c439000d0db6211800686cb37bc003435f86ea001a1abc5df000d0d1e1e28006868712b40034339a9ea001a11fc23f000d09261248006866f4b7c0034331868e001a195c343000d0ca642e8006863b54cc00340418082001a18ac6a1000d0c4e351800686235a2c0034309af3a001a17fd4db000d0be6a64800685d35d9400342e395b2001a16fce05000d0b56ab98006859f55b400342c1aaa2001a15fd4a9000d0a6e97680068533542c003429791ce001a13ed3e7000d096612c800684d74b5c0034269912a001a130d217000d0976326800684a719ac003424d8bea001a125c5f3000d091e2fc8006848b1944003423d8f86001a11dc677000d08e633a8006845719c4003421b8cda001a0f1c639000d059631b8006828b0b8c8784143800e050ca9980ab218611da0a1d3ef000e54cc0558451088504e61098029042103e604183b5000e01ac2dd8083028a03e459184e320b903e61a4800701f201ac2dd80830272138c5918aef0c6a03745638ee5161a033419e8afc8273020c09c40f9800e020c03585bb01f2138c09cc14502b103e60038ab11646542c1a48aee8107001c035836f01c608ec003806b114605141d4800700d6051412b814306de060c11080f90f66000c2d9822d000e01ac0a2825706de060c11087b300061b540418385204201bc09c878b06f504e6003806b028a095c0b2836f0306088429c814120ba)))) (q (q (ReplayFast.packedGroup 6 0x3f413f42e58c02172404582e528dd037e0f180fb0082037a189c2e31c6201ca17ec237123a3ef43a68fb685cf49549288e8284ab21c4123842303160c4c12a82df83225682102cedb040a116427b421780ae085c026944885b70434027818b021d037e06f93b2820b04142be85911539041654c85891b2500860108104858f0d34825428985120b6c29242bf8992079c2928ec6828711fc0a1926c8547169c9ae42119f863f2424a8fc4841f11e40eb42059d723ad42728eba832f094c10d82bd0496091cb2181972b9907fe84d86f8829758dc9048dde80f701ec09b40f382e23b1a033c067037a120407985c92756083c3e040f385be4f0c061c3b520ba413c24b8eca80cf0b7c9e180f30b92030c07985c30b92093412e806706060b7c9e18211097e4c6c06b82bb054607fc10291df0295081618182df2786517c15f820508920e82151c21b05821a5a108c21b01e60934033830305be4f0ca2f930d0446171410881672dca0bf438d8a588423152cb7642058ede4ad417341ff82fa0fa2079c06706060b7c9e1945f01e646cc98d86c50c02270410296e503fe583c1638a4683ff486473440f38c02019c16f93c328be08140ff83a1042212fca9584c301e61a1c196835884230b7ca2f81ff040a0e8418a82112786004c4e083410a960a8c1ac82c72c1e1d7a1acc23705cd0d0625e8f6106671704638431585be059410d84bf097a270434586871295084603382df062a08444bf9112862b4c6c4e08223048a230a108c20505be517c0ff83a10422019c9e183150d161b0495d855f097e06f424e89c0862b08dc26180170026270411182450c4e543c173c3b5066508469e1945f1b4e0b1c03f933d0d261a1c95d84c30c4e09144e0406786060b7c033805328de24b42a684c30d164aec18a821105cd0cb649882c68423130c9e1945f044610f421984af03ae5ee403f8205058e084218ac4c328be09342e2843d08664b3425783a300fe106c4d48211846e0842181c2df27860584180c05309861a2c95d946f02be01e425782e7837a4d72172c54d04ba057c03c85468573405415c84ef0956125485542df8246098a068c0d10a0a139c22a8fe885b70a2422a8506824b1af409240c385be030c16d84971e590b7e8b8915109423c8216dc49501850b5e20e817d05ae111211ac15f02ba01dc61e418f883e063c11a42d7883a05f411a42d398f6324c8d48bd6859f31f45ec91a919310ae615c84ee851720a435442659902069c5e9423584ca119c25590fe824b157409240a584120294145945f263654ac11a428b848e09342788262850706442614265a1ee125487842358742046208fc2470dfd04660b7823502321d2c0b3411982de08d4141875f02be4f44045816f28be0a0c3af8235023e05840af845100ce03ec9b8811923a60b0463f411f85061d7c0b782350c02057c22893d1023d08d6132823502de0a0c29f93d30ebd0a0e0b786fe84cb3a4c3af816f046a4f4c0e842358e9605bc37f826482df05bc0f6851f0ede08d43a4874b22d908d611a823d068108d611b834f1c9507b6123816f046a1d2c0f6423582de1d2c0af816102de0dac11a82658e92417211ad3712cd6474c1bd82ff0f0106160af8161001a0a6407d9577050606141e841ed883e05a481541719f4607b481540958282144c04a416fa10a0b3c123895f001a09940b0842b02de05c411a80fb03c638b4129823d05161064240803c8517091c167800d04ca058407d815f1c5a094c4af842b02e2078c3138ed3057a092c027828b20be1d1423442cf857a0b3c1328247083e0e0a167c2650496091c11e812f0ae601a41f842bd848e03e2132c51f042a09943b7917484cb08dc1a7823d1c9502568288265038e02520bdd1a128fa157204ac0950a7205ec0b380f90563091c1f5417b8fc648540b382b10a32410cb1b900a812b018c01a817b02ce025c167809484cb4144031803502f6059c132806b057a025c167c57307060aac99f901c857b059c03582b1049605ec3f0813d02c2057c2b9838320be4cfc3a2901d20fe0aac6ee8ed326820c141d389a1048a093c4f681e3043609bcb4a8696856305ec4dd426582ce091c43885230d76014c1a3416782ce3b3424b905e82cf414437f81670976137a0b3c2bd076a0ac491b82cf05a60994a2f816684cb48dc8728e2d05ae0a8c0918dc91ff2420c1d88265105620bc9248805053a16a412e85bf1cae4d74a2f8fbb1eb642f46e680330d4a1a1c139923f06d2257a16bd17b094e45a2169c2cf248a004cb8742cf876a1bfc8a142bda08612fc009923f0d0e12f2158c3b51e1e4d64792429d89b20a7426b42a3849a0b7c26c829d8d0e13e210fc51b2185030e8ad84551e31015e02b83eb0185034e20f8dfd0839031e3308d0480cf0594a3740578dfe015c03381b680af127c06980571f1e45749e882a280af06dc06980c702ae0dc402b40c79f2a12ac7c6405780ae031a069c6ff093e034c278825d0dfe127c372821f063a426cad240d38dfe034c14e42a38e86458214ec11302bd087e089815f00cf108c03380f8807711c401d84e708b240fa108c3b51d2d07760b4855883a341d482f849520a1071610186270b8a05d40d0c3c5135a0742024cdd50f7201240a1c47f038a19f2072c2bd18fd034675b8eb509563aea02bc0d10112) (q (ReplayFast.packedGroup 6 0x10e7498043009e0c3c04883251cc61b8423e839481231c14130861d06021bfa027c6b7190e157402786ff0d6e321c28f83b3014208f4088404f808e0c04055404380860b4402786b71c2e400c30684f32d49013e021830f13e620b416891fd064a10b40a3404380961af404882710db61b84192870527b601c407f80aa807706f499a402980521bfc008803b0052026c731940100ea4fb404f80a90dc25d6c23e804f00860b446fd80f11bb60c9c71d930a813700ec0148011014a01740b2843700860b4437f84fd0a3a09ac04f822f064210d404d409f800e46aa01dc02f007600a405282070d7612e41a3404380220174186403b8dfe00a6052802f005214847e884b7014a0d1a014c02f0076013c01480a5042e127a01dc0a5023900be04f802f0076034c021803b013e00bc05180d38a2a0c741e6927c81470c741e6960c813f00ec36f86f90a26143c35b8c870639010e12592212c1900be017803b0a1a0faa017c03b013e010c051868709a21354a2780d30e2237e434182610c4214cc01781b70052012c056949912b659c4198835d02f257841e181d6805f1a1c26884d501a6513c3748091014a00bc95640d5879e1072017cdf904c214cc31087110d060c4420f841d04ee57841e19263005d034ea2781650aba321c1dc8e3b00a208ac3408533050209fc052802f06fa20c40bc80b18786083c20e40a38076024404f804302ca09c4361855d190e0ee417886250456029428a824b244a4ecc05192210162061c95481f481631b0c2ae82f12d720e3c0af80b0814700ec04f8091014609c2058c0bd2e71028e36180910e721d7a048c1650121027e0b286df0a1e1af413880918a6219a46fc8260808700ec04f8043014603f404892890a220dc2051c343060d02460218011013e00ec07e814d1bf61bb474583430121010e04f837b0076131c0b280a300ee1444b56804304d6488405d8437064a001c09b40a3813e06dcada8e8a813f00ec28a824b24423a2a048c30700ee144419596ac807700ec0b280e707d900ee048809f0dfe02c491b803b0022015c18180b304ba16fc06b8e8b03ba1074ad1810c813f01dc02580aa8077024437f80b1246e432c04f803b014a372409183df02fa132201dc0b10dfe0244865803a813f027ca6e93e9016606ac06a409f8122432c37f80b1013e029401d409f8122432c37f80b1013e048c01d409f8122107c1c4837d083a432c37f80b1013e13fc0bf80d4813f107c1be841d246e37241f140918dfe02c491b84c70146037c0528dc90246041408d80e513521074069809f08fe04ec15381f9075e02447778edc823716fc09180a504ba48dc37b841d083e568c06b810d846a041e1d2807d020d041606f80e79b920c4206fc0b10dfe028c263805701be039602180b481bf02c416e409f813e11f406940d580ae10da051d2371e8e5374a5280b300ae028c07040b3814a1802051c2051db6028c2d884e508b23c42058d35928be48dcb068077011102ae059801101610026112800907560632044c1450a22013400880b280c3073c9a995210339013e0fd808880230294211815f00ae21c4027811d036e474406f818b06ae017414d816528d24b6c03080ab0022488425a811b01c902ae052805d05360594030841703e50186052805710e2108c0af804f023a06dc8e880df0316043c96d94691d2207da027c0a5015604e4211805701ce21c402783eb05b5013e03080a50846015c055813910e2013c0af80fd224a213a030c0a5015607cc02e837500c20bb2055c0a503e6017405581c300c2105a055d635014a07cc055840f05aa015c438842302be1abc14d816504aa073c4e0832f29a6383442740ab814a108c0af807903e6015c0c5805d082e06d4017819107e9029608f8247014a0934061829d0511029610180aa81473b6c27b85b11e5643ac15290c0811303541588089014a02ac06a80a9020a0434014870103763b6405280d5015600a40548105021a1c0410981bb0fca02243c1819a8113017405280ab01aa02a4082810d0052084c38081bb073613f405180890086131c0e68151033e0e1c02e87b508824b3c088419b81aa02ac741410da7e20d5c7e294a1058e0382082c0a50209035605583bd0dfe0d62055c24d048e3d1c270824d048e3d1c0528089041a0824749931d1b5a08447a38e9300ba03840e8945f074202ac00187b3056610040cd9060815716cc8fc40a58846083405586ff0149022606a823b048e022410f81fd0dfe04320fec60f0475043611d824704c5035612680430672131c941408982ca06f411c405d80ba022420881fd047d022619b808905f2082c446408986f604cc17f8337048e0224395810d20be3ce406a97d886b33d1c1ec434d82ca0fb21a0c68b2c650cb68e6811083e707cc02b431588060382180c51f06390b969b8815e8493431c1558efa84675cb4011405380a6091c180405380a6092cb8e823280a73a4402985190c0108ce12582e480a70c54029860104661b1425b82490d5e057a124c1d704920d8c08789f124b10c560298223048a057c06080790d5e26b41fb817526ba043c96d94d284671b34262821504a60fc4119822502ea4d72040c16103be18043668081062a0f42040c1df03ae0d6c366808112ca0fdc9748025062a043c175801907865bccb6c9224862b) (ReplayFast.packedGroup 6 0x1ee009805700ce034400880f9057e02cc045816102be03040ee841d2b46041a009c6ff00f60644a95801280f7122c1414075813a426a038c5d126d9013e027823a807700ec146404f805e147c1d4403b8352133a017c6ff07f100b602e80e2805301c4065401f84ba092c1d9401384b60742004c31f1be500160028009005e00b408e82070d76007c01481bd24861be4009869101a900b60028009005e111a00fc34d00130014017801f01160dec00f80050d3e00b40148013083e107401d8009065a10da004c009052210da026c245028500ee00f800500765484a3e403b82c2057c2aa960d26e21d7a016c01f000a00bc061401f80f6001401493570dfe092c1bd8013083e1074027803b02d6013401680750d6e4d340488dfd08fe007c0b2816102be08e4075854f027e0bd40cb4091a576024412283f0812305943138d6902c102160de96ee809b00a437f837b002600ec20e9357000a0f2417d83c126a6321c17287c08077021437f837b0052004c20e807b000a120401d86b7009a0f2400140858dfe0dec0148013083e10741ad9357009e1dd40de84812be61f049b4811080f71af437c86dd0dfe0214048807b0622004a048c6bd0df21b7437f943326ae02140028df902c21a0c188802d086d021638886bd26ae1bfc37c855d0dba468402782eb062200a404c801280f71af400280290d06059c28c855d252a46841758269013101d601780050116013c0168437282a05ec026404f8c4a37141dc402d8052004c20e8005005e107c016855d08fa0d6c8e3808b234201368e9874b032500b60148013083a11f4002802f01161adc01d401f84a61bea009c075005a00140178013009e007c149829100120134a19935300f5013e002802f009e1b9c1488009009a013c7ef943300f7235c15b95d0809b022c9fe92f8803f11f4745867311fa0c8c35e86dd05b1004e03a802d000a00a4017853900f6004c74586730d7a1be4348801f06b60b2a00fc6731eb23a2c0b4966b051e092403181210099004e0168005005e00a404293430d6e498400f801301221aec21b8119040d02461ad962f2e2211840cc408580f60014017808b010a058421b40858aaa1d7a03dc005005e490c027937f037a092c46a92950362007c0458dab054501d60168005005201d40b4807b009e1b9c048937f269e4a540428214812300a4002802d00ea05a403d804f26e2114c0af811080f701ec3a28f59066a50cc91c407b856a0b0c1548ee11e4e50cc7794075800a3bf403a87451e0501d677e874d1dfe3f7c3a58f00809f3a2ca3a8672805b00a40be8005005a013c002802f0052490c03a8fdf252a14640b797610d721af49bf97332c5e4d843399643063e584203ac005005e022c97c8e8b096e51f407e81b0809f013403a804f052901d63a28f58809f50cc3a283fe809b3c0c16282b70556446c8539433219d00b604784f4800b0594014802d009a02d4b278005246a01041e28fb0809b00b41228005005200bc0b2826b009a092c053804f004a1fc473f933100e60b0420e407382ca09ac12580a7009e05cc12280490a36147c37b806d0e0a03f412c96390dc501b6111815d0aba093c133404f83422a5a026c3b70dfe019c54b804d04c500b61f58007000a05941608436800f0dec0148005005a001c28d804b01fa01b2025c3fb04c1001e0598006805b059412e822b272e00b41258005005e098c6d692a526fe1d7a016c25d0639001e02b80b4800b001c1bd8005009a00a4021802d0156208c025807524961bda025c04d076e015c05588230ffa2dd48d980fb045e57fca2f8526805b001428d83ea800f00140268029016a4fcc9ed84b7061e0c92002c1650582013c025802f0052010c290824b02ca0014643855d008e1c14aed92f327e60c941f3800701221cc2003c41d02fa0384047827506cd001602780290086001400a80730e0a01c4003809f005a0442039c0290086001400a804f045e01cc20e835b00f602b494089a280f700a40258043000a01cc20e8325002a05941f382310f661eec11c4073800a0c9401480430dee1b0c1874015883e06b2002c97d0052013c00a80730052012c01780430a42013c03a841f04965ab4bc8800480e701d49c596ad00e60e844a386bf2f7a22d4a144073865a107200ac029009e01d4aed82610c3a4fcc00a938b2d5a010c03d9371062e01cc04d841d05260a7a04dc3a129a21bf2039c0290431013e1bd804b005e00a4021852104965ff4027834f02fa10740eb80f906ce22b429e404f80960284004850b12b6029c23e810b06c2013c133941500db0d3c1a28cca809f00a4021927d009600bc01480430a420af40b2806d279206f411c87b3009d01b6025802f0052010c29080a10136092c382800501f603f4285895b06c2042c23e8009014e059429c81ab063211040de830f00e611941b480a30a9e07140a0822d00061294110806d0daa06242b48f67068a052a051c6cb071a5e4204dc0290086026c0d5831f02b9026e07c93c9009e1ecc143404f88160a52025c02f0052010c05a83b700ae0c0c059825d009625ac03a83ab274a157413086210bba036c9e486fd2b6649bc1d080f90216063a025c029016a015c059825d005e010c18183b702ca0ae402580ab07ba013c18386210bba02463d98238809f02d4099815505ad))) (q (ReplayFast.packedGroup 6 0x15140ec403580260104081822300ca5f2a018c20700260cc40c8884e800f010c7e2800700ee00c401a902a808700c403b800700b20114021902a808b004c0538011008a09f493c404582da004c05380a100225764974825d06e61e141194043a0b607c47d1403583d6416a018c0430026001c01a811d009e3f44290803100a6004411e841f083a0d6c0428481068e0fac34386c10d924da480284a50f02417a021c013000e00d408e804f1fa214843d983470d821d7a01ac035000e416a01ac059009e004401a90050d7a4d3494a823d010a107201ac0452096010c037801300b2013c00882a100660e9c01a40458bd201da021d017002601640278341014201dc003803100a600449e48e6303820eeca0786e124c217640a793530216010c20f8e17010a0fbc1c5804520b607944d88ff2808b26c47da40338db213ea003c0311d8e00440278007006608f420e902a8067013c0088080800f004c027825300f6147c05380330496050c00383e5008a468c23a810b26ee47bc0b7819d2eb501167e2905d0586102413240078026092c019804f00f6029c1298143000e0124008803100a60114815841f1f8a09941ad851f20ba1d2414283490902417c3d98267070a0c6c9cc8c4a8093004c815851f094a41746ec9005279212649514045800e004c027851f2056417409690630f16000c3d98284800f004c02780a704a6050c00891a3021605bcb388007008a003414c95470e55001e009851f202a5d6c34980072135011617c91a300f600440348194806700cc8158011002600cc031824b009e094c024807b008a01fc0ab829700ce020611e817c80cf02448d1806680ff0044009803300c6092c0278253009201ec28f804500fe0204048c40918fd02068d1847523ea1dbc17e407f82fa19740eb406380f620340794045806600c40098045200a49bc28f89a6808b00cc009824b0062014c008804500c6029c28d81a102e6417416182ad219201fc0eb83d304ce1d24883407faffa01341004063866a3bf2022c0130496004428f8f5900fe50e493097fd0d9900ce009824b0062014c82580110066147c99f80b1008a018c8e940458022004c12580b10a3e014c022806382c202a4b3540458022004c12580b10a3e4cfc77585191e124014248804510564d041d3841d047a0272022c6b5242a12ca019c013209600cc15e9005049600440588059009e029c28d81a102da018c0eb83a7078e4054034841f207a405c82e8369008a0a2c9a04069881a0be4033c91d046e1dbc7db406384a6013411e81ca80b300c476340338026092c0188053002202c40198161009e0284053851b0342094c10d821d04ce15740ba816f071200f2019c0110026092c058803280a7004c113822512b636c2019c0131bf205bcb258051106239bc13f86891fba5ff49b792a320b900c68258013010e026c03b80310066057c0b0805900c6022c0408e910446093c0f68053106251f2031c08702be01e40b080130496004499f806300a25034b3588fb10621234a1b4063810e05840af90170db2097c03c80cf0226018c00980110282589c8e9809701221f8c3f083a7027a4a4c0ec8ddd099e13340b186470f9614bc16680bf111248cc2ba405980ce3f12019c0671f8a026c043811d040e00c482580770066004401ac23d083900ce0e08087074e0f0c1e5805900d2589c019803528a23a8c70080a92ca901661e583c303821aec8e9965500b20944a3e809f0c4605d40548e6f05e6056a04fd317000a1312018c031047501a60a0809121ae0f5486d40318136019c82580690146021c0b0815f1f8a093c80b809d074e0134018805123a6024204ec01103661072034c013013a146404d8067209600446f280a300d210741d380ab1fd23f8404f8039012102ae008841d074e107c00985190786437405582ab0123018c0098141012102aeb1380391cd602a641891a080d3004c12580871f8a057c03480111341028e033809b013a4cfc7e9409f85563f8204ec013049601dc04d80672096018c04380110282022c04e8fd322e2075c04082c5074e0f1c7aa90dd0066024204ec011048a0ca4184815f02c206440938143021e5a5420e408180263a440f6824b00a61b24040409b802203e40338fc5010e057c0b086af02e1019e033807703ce40aa048d47b2681019e0438067056e4014a4180130136092c03382b7200a021c03d81e10121026e03382b7200a068c0438011023a514417081c700d5019e0d180870022019c0189627006600d404d811d28a2503479882e101fa01aa04dc0870026092c048c01300223e8c1c7818480f70af4009406780ce01de00880f880cf07a482d808700ce058201dd293027a1b6401d406783c2412c7d1801300c6050404b87e324924854033816f1d22154481e90050d6a12ca033c01306d20e4c1c790050d5209cc35a86b322da146489d40578d820d1a023c0130022057c02380252bfe057407480c5044e013c129821b0c4e1d6c2d3868b0d321d5ca4c872902de5bac3e0404782ba057c023810f0026256c02780571bf2040c2bc82ef05ee08f4112801302be013c129821b0a3e004404c862702ee0e7410c405782be004c28f875e80271bfc009805702be022c9e8826900f5015e02b806726620044048823500ee0f849e880ab0356258a048c01304c5) (q (ReplayFast.packedGroup 6 0x6e43b78e4b1f55001e000813a80071c6c57540018002095c00980070002000c00486b7022a055c07f81fe800f000401281be8003005c01180070032000c01280090e22000400980110e6e3f7c765904f0752028411e800b069e0d14007815d1eda37e42b4927d0eca3324a39841e801f002c00480131fbe0ea411e8019004a3b2c05380a1000612143888001002204a418f927d002a00a4b7d400b802e008c003800900263f7c1d4823d0032009476580a70142413c00184850022020c18287110002003c01c85690afa3db41698129063e055c1f5901b1e7a36b46ee9041105600fc90a84b100161a9480492012a0600a601b8266803300643a680068033005c00c80238176040200cc003002e4884192869b0355000e0048013004600ac35b934d0006004407c851f0142498428b80290032005c00780311baa26840eb81d50a0205744cc83611bf20f6c21684752a3602f406381490b5a3e92018c0110012004c011802b01f2145c003851f005200643a285f68057002401182570053003c9a781bd033a426c18e80fd1b5a012a011c0250012057c0b08ec700621d1476790b51d2200a200cc019047a00940278ed4803300ac1ab8023002e00240098011083a0e9c00c8031006602ec85a934f0a4206f403a403380121c44011802b0022107c20e83a700320fdc019815d019e00d404293c1133100d6a3b8b5c8067003c00b80230056004420e83a7003200cc01c80351ef6489c0424035801e004400b89a10476001c1bb87b3006a1d1482940358ace00d201cc2cf15b900d67e685af20d900ce62e833d190100c6007815f0c66058200cc0250012004c02d80a102be3b2400c853500fa3acc75f8ec50b5e00ca015c023002e0094004800f00260af401582cf0062057c0b080c11d2204fc014807d1fbe5fca018c0110026008c0048711000236b428f80312612026451282568063005c0078013057a0b3c012802b009615f4169402380120044011841d083e00c401a8df904f25bea01ac013006202841fb851f002e0024007801124fa4adcbad86930d0e1a44b6c80050e5a0d8c214804680630094004800f02be05840608df91be600c2011c0170012004c0de83eb0456008c0e782e6806357a475f40238d26001484d40178026092c12e837306de00240078011002e008c0af801908520e62011c0090026092c1ab803104961adc28b934d004500c6009801700120dbc84d934f04ad005e004801306de52bc395801100d6092c12e8373026600c400c8181006a167c1bc86c3019a005c1fe403580260024125803100320dbc84d80a10e56029c15781c92b665f52018c01300820dbc004872b026600440358365049638843d98031073246fc01a9697083900c6009824b00120dbc395801104ba0dcc066800c804b0024012808700c1009604381610012009474881b6804b021c0af800f02c203040048e91005204fc009824b0116060c91381aa8033057c0b080c1001e024c357801300320dbc0ed8e91038206dc1bc97d50e5500660af800f00f2004c00886cd00ae5682004c019001200c43a5906a803300e403b801903d200c43a58fca8033006401280308073006403b800902c2057c35789bb0e9600c600c816102be002482d8ec700ee07a40f78fc50d5e3e8a00cc0090686004c00880a10062057400c800720b6022428b83b920ba01ac01c902b00763f140f28fa329c61e5c831403b8026001c28b905d001e004403882408073004c00881eb03e23f140778fa2806b07049e48e208033004c00c851704d9006601a80190ad21d2c82840198032004407c80090476003c11e82cf069e35e200cc00906ae08ec01187b3003100d6018874b1edd00c613681570026147428b80070032049494a4009801209b2015c013000e145476340098026144c00380190026147c2898007001200963a58ecc8013004c28f815f02c2030400780090a26001c3a580130a3e05840af85190a260af40a09043203a414404a8039055601bc7d480970d5e1f8401d8fca80331d143a5907e802f1d940e0927c801f005c184823d01ba042400780fd0675003e009801700320134184823d26620dbc008835503b205ccbfe88b9001e0cc403d801b02c203fc28d817d083a1574036829500e606540158a248033004c05380f702c1005e0978017004a086c02781610032013407a872b002e009410d804f02c2006402680512662004c008816f006258541e58312806300940098019002e086c027815f009a064412596d92766022c9bd82e28033005c012821b009e057c0b09331049e04ac09380130496004400d97fd044609bc0ec8173006205bc1af801880634c249ea4025a662009400897fd002631c40938031014e05f420e82bb05922c1429084c503024dfc159403198e20584357816100620b243f5872b002201ac0a989ba804b004c4a1804d2b46029c16f401784d6004c00b803502dd005e0218f930086005c012801b008a0584087845f06ba09141118621090e00f2022c043002e013401280130082011429b87090c7d011600b826b0036091411181c5002e01341ae82450446004499782e9085a1074313972d27b1010e00980410022010c1aa933118e20ccc0ec8127135a3a041e5877d12b61a243b5961502c1010e009804104d65ff4122822300220d5499897cb2576) (ReplayFast.packedGroup 5 0x14006800104f6000c188823d08f20ba405b83cb0015000e0128001000600a45e940038036001c001802a800f00940018405002d0016000805701b1000e01280391aea000c003800104f6121c11196831a6a077c63f840b000a1a2c349869925f61ce405c8c7f083a155a003cc7f06820012001c033004a332a000c0190046000c0ef802f0486001c00080190046000c0ef802f0486014401b8f6880030dbc7b4803d00025fea003c013047a000c01080111ae9000e01280110006003c0b280a50535000e018800d000e00641148003048601ac011836f00123894024803d239a010402140138032008c8334011800e006402d873f000e0064017864b00765f942108889103a00d2006c05d005a01ac11e801f0025001e0128011000e003400a801315590056012800d002900460128007001a004400ac05d002d00460358aad06de00b2003c24300320044003802f00463da2008c015004e08f4008823d001a090c00e802a804f00840068016802b00f40ef803e801b003400a8315004e00fe0d3803f0087006401782431f8a00047b4403f80460062013c00d004e00fa020c1a7035e009458a403f804a2c9200ac01903c6010400a4037809e3b1a010c019005e192c44f401980322f0c0138021061500ae0158b78804300645e180270042015402c4021804e00940108d00803300640198ce080631bfc1da805320b9006600c803700d600c4204846d026a364a018c019007e08a4121823d003a00c201fc0391ae500c61218007003200dc0358229007e00c402381a51fa6010c02240478072358a022c04b009900c60359277007a069c0188fd2807f001c0238f7680630b8c1e580ec803b0d7c018831108f6116c249839f008a00fc00e83bf2c2100de01280190072003a00cc3eb06f6029401b8019049600f41bd87151af100661bd83eb014a017c029801880bf029401bc0251645000e5568aeb000600da00bc489002d016e064801680b3023c00b40578262005a000c00112ad014e265801680a3023400b404f800202ba026c05f002d012e0009404809321f400b4047a046005a022cf57002d010e00081d2807f00044f0403d8002038201dc995002d0076000801c8073596c00b4037a5a6005a01ace79002d00ce70a8016806306f424d402f822e005a015c34b002d00a61a88016804b0d4c00b40238b12005a010c33f002d006600b8001011a02d47634017802e08f423d97b10002005c013823d00ba403a00bc00115160d3c0008a46802b138c37f8158802708f40174011803e00ba007c05d1ae900360008020801701740d94009801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37582 : (runProg 6 (evenMask 217) (s37582,get4 s37582 0) p37582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h84 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s37582 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R (R Z7401 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z599,Z4738,Z599,Z599⟩,⟨(R u60 Z1428 60),Z5237,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6202 u104 104),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z129 65),Z3680,(R (R Z7480 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z933 u84 84),(R (R Z4842 u42 42) u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5367 u84 84),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2497 49),Z6590,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z291,(R Z4019 u103 103),Z7702,Z291⟩,⟨Z1146,Z4973,Z1146,Z1146⟩,⟨Z1834,(R Z5534 u103 103),Z1834,Z1834⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6834,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z471,Z4318,Z7824,Z471⟩,⟨Z1337,Z5105,Z1337,Z1337⟩,⟨Z2035,(R (R Z5733 u42 42) u106 106),Z2035,Z2035⟩,⟨(R u127 Z3042 127),Z7089,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3489,(R (R Z7420 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4761 u42 42) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),Z5263,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z174,Z3739,Z7513,Z174⟩,⟨(R u24 Z990 24),(R (R Z4883 u42 42) u106 106),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5403 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z320,(R Z4127 u84 84),(R Z7722 u64 64),Z320⟩,⟨(R Z1195 u88 88),Z5003,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1865 u104 104),Z5587,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2770,(R (R Z6862 u64 64) u104 104),Z2770,Z2770⟩⟩,⟨⟨(R Z511 u106 106),Z4386,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1357,Z5129,Z1357,Z1357⟩,⟨(R u109 Z2121 109),(R (R Z5838 u42 42) u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7193 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R (R Z7447 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z722,(R Z4789 u84 84),Z722,Z722⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5316 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2383 45),Z6366,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,Z7555,(R u65 Z221 65)⟩,⟨(R u24 Z1006 24),Z4925,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1761,(R Z5446 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z353,(R (R Z4162 u42 42) u106 106),Z7751,Z353⟩,⟨(R u24 Z1212 24),Z5042,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1943,Z5611,Z1943,Z1943⟩,⟨(R u56 Z2846 56),(R (R Z6943 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z547,(R Z4523 u103 103),Z547,Z547⟩,⟨Z1391,Z5160,Z1391,Z1391⟩,⟨Z2218,Z6050,Z2218,Z2218⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7296 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4815,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5340 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2457 u16 16),Z6498,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z269,Z3877,Z7615,Z269⟩,⟨Z1101,(R Z4946 u84 84),Z1101,Z1101⟩,⟨Z1818,(R (R (R Z5481 u42 42) u103 103) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6802,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4254 u84 84),(R Z7799 u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1292 93),(R Z5076 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z5667,Z1975,Z1975⟩,⟨(R Z2942 u125 125),(R (R Z7068 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z567,Z4603,Z567,Z567⟩,⟨Z1411,Z5208,Z1411,Z1411⟩,⟨Z2247,Z6130,Z2247,Z2247⟩,⟨Z3351,(R Z7324 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3451,(R (R Z7405 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z606,(R Z4743 u103 103),Z606,Z606⟩,⟨(R u60 Z1432 60),Z5241,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2298 45),Z6238,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z146,Z3688,(R (R Z7484 u16 16) u80 80),Z146⟩,⟨Z957,(R Z4851 u103 103),Z957,Z957⟩,⟨Z1606,(R (R (R Z5375 u42 42) u84 84) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R Z6610 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z295,Z4052,(R Z7708 u104 104),Z295⟩,⟨(R u24 Z1154 24),Z4981,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1838,(R (R Z5544 u42 42) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2719 113),(R Z6840 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z486,Z4334,Z7834,Z486⟩,⟨Z1344,Z5109,Z1344,Z1344⟩,⟨(R u56 Z2040 56),(R (R (R Z5761 u42 42) u103 103) u106 106),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z3049 u124 124),Z7101,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R (R Z7435 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z671,Z4771,Z671,Z671⟩,⟨(R u29 Z1478 29),(R Z5277 u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2329,(R (R Z6322 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z182,Z3759,(R Z7521 u64 64),Z182⟩,⟨(R u24 Z994 24),Z4908,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5423 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6734,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z329,Z4134,(R Z7731 u64 64),Z329⟩,⟨(R Z1199 u88 88),Z5007,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z5591 u42 42) u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2783 u120 120),Z6871,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z522,(R (R Z4395 u42 42) u106 106),Z522,Z522⟩,⟨Z1362,Z5133,Z1362,Z1362⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7197 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R Z747 u16 16),(R Z4793 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),(R (R (R Z5320 u42 42) u84 84) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),Z6394,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3855,(R Z7580 u104 104),(R u65 Z233 65)⟩,⟨Z1042,(R (R Z4930 u42 42) u106 106),Z1042,Z1042⟩,⟨Z1770,(R Z5456 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4171,(R Z7770 u104 104),(R u24 Z359 24)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5060,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1949,Z5619,Z1949,Z1949⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6982,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z554,Z4556,Z554,Z554⟩,⟨Z1395,Z5178,Z1395,Z1395⟩,⟨Z2224,(R Z6070 u104 104),Z2224,Z2224⟩,⟨Z3318,(R (R Z7301 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R (R Z7468 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4820,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R (R (R Z5345 u42 42) u84 84) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6534,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z276,Z3980,Z7620,Z276⟩,⟨Z1114,Z4954,Z1114,Z1114⟩,⟨Z1822,(R (R Z5489 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6808,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4262 u84 84),(R Z7803 u104 104),(R u1 Z415 1)⟩,⟨Z1307,(R (R Z5080 u84 84) u103 103),Z1307,Z1307⟩,⟨Z1984,Z5693,Z1984,Z1984⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z574,(R Z4627 u103 103),Z574,Z574⟩,⟨Z1415,Z5213,Z1415,Z1415⟩,⟨(R u60 Z2252 60),Z6146,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3359,(R Z7354 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R (R Z7409 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z613 u80 80),Z4751,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1445,(R Z5250 u103 103),Z1445,Z1445⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6262 u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z161,Z3716,Z7490,Z161⟩,⟨Z979,(R Z4860 u103 103),Z979,Z979⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5383 u42 42) u84 84) u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z299,(R Z4091 u103 103),Z7713,Z299⟩,⟨Z1165,Z4985,Z1165,Z1165⟩,⟨Z1848,Z5553,Z1848,Z1848⟩,⟨Z2734,Z6846,Z2734,Z2734⟩⟩,⟨⟨Z497,(R (R Z4341 u42 42) u106 106),(R Z7845 u64 64),Z497⟩,⟨Z1348,Z5117,Z1348,Z1348⟩,⟨(R u56 Z2046 56),Z5774,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 Z3060 60),(R Z7146 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R (R Z7439 u16 16) u80 80),Z35⟩,⟨(R Z694 u16 16),(R Z4776 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5286 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6337 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R Z190 u84 84),Z3763,Z7532,(R Z190 u84 84)⟩,⟨Z998,(R Z4913 u103 103),Z998,Z998⟩,⟨Z1735,Z5432,Z1735,Z1735⟩,⟨(R u49 Z2530 49),(R Z6756 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z4143,Z7736,Z340⟩,⟨(R u24 Z1204 24),(R Z5021 u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z1905 109),Z5599,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R Z6909 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z536,Z4471,Z536,Z536⟩,⟨Z1380,Z5142,Z1380,Z1380⟩,⟨Z2199,(R Z5998 u104 104),Z2199,Z2199⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7206,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R (R Z7456 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z768,Z4802,Z768,Z768⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5328 u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2412 109),(R Z6418 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z249,Z3863,Z7588,Z249⟩,⟨(R u93 Z1070 93),(R Z4938 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,Z5464,Z1799,Z1799⟩,⟨(R u49 Z2587 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z366,Z4196,(R (R Z7775 u64 64) u104 104),Z366⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5064,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z1967,(R (R Z5632 u42 42) u106 106),Z1967,Z1967⟩,⟨Z2893,Z7003,Z2893,Z2893⟩⟩,⟨⟨Z558,(R (R Z4563 u42 42) u106 106),Z558,Z558⟩,⟨Z1402,(R Z5196 u84 84),Z1402,Z1402⟩,⟨Z2235,Z6086,Z2235,Z2235⟩,⟨Z3326,(R (R Z7305 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R (R Z7472 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z906,Z4828,Z906,Z906⟩,⟨(R u29 Z1565 29),(R Z5353 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6550,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z283,(R Z3988 u84 84),Z7688,Z283⟩,⟨Z1138,(R (R Z4959 u42 42) u106 106),Z1138,Z1138⟩,⟨Z1826,(R (R Z5514 u42 42) u106 106),Z1826,Z1826⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6813,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4277 u84 84),(R (R Z7807 u64 64) u104 104),(R u65 Z441 65)⟩,⟨Z1323,Z5088,Z1323,Z1323⟩,⟨Z1998,Z5712,Z1998,Z1998⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7078 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z581,(R (R Z4652 u42 42) u106 106),Z581,Z581⟩,⟨(R u60 Z1420 60),Z5224,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2264 u42 42),Z6162,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3375,(R Z7371 u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R (R Z7416 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4755,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1462 u124 124),Z5259,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2317 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z165,Z3724,Z7496,Z165⟩,⟨(R Z984 u84 84),(R (R Z4869 u42 42) u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5391 u84 84) u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6666,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z310,(R (R Z4096 u42 42) u106 106),Z7718,Z310⟩,⟨Z1187,(R Z4994 u103 103),Z1187,Z1187⟩,⟨Z1858,(R Z5561 u103 103),Z1858,Z1858⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6855 u64 64),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z507 u106 106),Z4374,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1353,Z5121,Z1353,Z1353⟩,⟨(R u56 Z2050 56),(R (R Z5796 u42 42) u106 106),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z3067 60),(R Z7180 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R Z718 u80 80),(R Z4785 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),Z5298,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z6350,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z194,Z3774,Z7549,Z194⟩,⟨(R u24 Z1002 24),(R Z4921 u84 84),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1751,Z5437,Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z6772,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4155,(R Z7743 u104 104),(R Z349 u103 103)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5030 u103 103),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1924,Z5603,Z1924,Z1924⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z543,Z4515,Z543,Z543⟩,⟨Z1385,(R (R Z5150 u42 42) u106 106),Z1385,Z1385⟩,⟨Z2212,Z6034,Z2212,Z2212⟩,⟨(R u127 Z3246 127),Z7275,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨(R Z774 u80 80),(R (R Z4806 u42 42) u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z6434,Z2435,Z2435⟩⟩,⟨⟨Z263,Z3873,(R Z7606 u104 104),Z263⟩,⟨(R u93 Z1083 93),(R Z4942 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1813 u103 103),(R Z5473 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z6795,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4219,Z7784,(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1255 29),Z5068,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1971 u104 104),(R (R Z5656 u42 42) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2928 113),(R Z7021 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z562,(R Z4591 u103 103),Z562,Z562⟩,⟨Z1407,(R (R Z5200 u84 84) u103 103),Z1407,Z1407⟩,⟨Z2239,(R (R Z6110 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3333,Z7311,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R (R Z7476 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z927,Z4833,Z927,Z927⟩,⟨(R u93 Z1582 93),(R Z5363 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6574,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z287,Z4002,Z7692,Z287⟩,⟨(R Z1142 u88 88),Z4968,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1830,(R Z5524 u103 103),Z1830,Z1830⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6829,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z455,(R Z4296 u84 84),(R (R Z7816 u64 64) u104 104),Z455⟩,⟨Z1330,(R (R Z5095 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2031,(R (R (R Z5725 u42 42) u103 103) u106 106),Z2031,Z2031⟩,⟨(R Z3025 u63 63),Z7082,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z591 u16 16),Z4734,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1424,(R (R Z5228 u42 42) u106 106),Z1424,Z1424⟩,⟨Z2286,Z6182,Z2286,Z2286⟩,⟨Z3385,Z7383,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R (R Z7402 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z600,Z4739,Z600,Z600⟩,⟨(R u60 Z1429 60),Z5238,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2293 u124 124),Z6210,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z3682,(R (R Z7481 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z934,Z4844,Z934,Z934⟩,⟨(R u93 Z1593 93),(R Z5368 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2498 49),Z6594,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z292,(R Z4020 u103 103),(R Z7705 u104 104),Z292⟩,⟨(R Z1147 u88 88),Z4974,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1835,(R (R Z5535 u42 42) u106 106),Z1835,Z1835⟩,⟨(R u113 Z2708 113),Z6835,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z476,Z4322,Z7830,Z476⟩,⟨Z1341,Z5106,Z1341,Z1341⟩,⟨(R u56 Z2036 56),(R Z5753 u103 103),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 Z3043 127),Z7090,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3491,(R (R Z7421 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4768 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5269 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z176,Z3741,Z7516,Z176⟩,⟨Z991,(R (R Z4884 u42 42) u106 106),Z991,Z991⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5419,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6723 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z321,(R Z4128 u84 84),Z7723,Z321⟩,⟨(R Z1196 u88 88),(R Z5004 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1866 u104 104),Z5588,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2779,Z6863,Z2779,Z2779⟩⟩,⟨⟨Z512,Z4387,Z512,Z512⟩,⟨Z1358,(R Z5130 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z5954,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R (R Z7448 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z724,(R Z4790 u84 84),Z724,Z724⟩,⟨Z1500,(R Z5317 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2384 45),Z6378,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z7556 u64 64),(R u65 Z226 65)⟩,⟨(R u24 Z1007 24),Z4926,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1762 u106 106),(R (R Z5447 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2555 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,(R (R Z4163 u42 42) u106 106),Z7754,Z354⟩,⟨(R u24 Z1213 24),(R Z5057 u84 84),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1945,Z5612,Z1945,Z1945⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z6944 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z548,(R (R Z4526 u42 42) u106 106),Z548,Z548⟩,⟨Z1392,(R (R (R Z5165 u42 42) u103 103) u106 106),Z1392,Z1392⟩,⟨Z2219,Z6058,Z2219,Z2219⟩,⟨(R u127 Z3300 127),(R (R Z7298 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4817,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5341 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6502 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z270,Z3878,(R Z7617 u64 64),Z270⟩,⟨(R u24 Z1107 24),(R Z4947 u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1819,(R Z5482 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z6803,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z406,(R Z4256 u84 84),(R Z7800 u104 104),Z406⟩,⟨(R u93 Z1293 93),(R Z5077 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1976 u104 104),(R Z5672 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2946,(R (R Z7069 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z568,(R (R (R Z4623 u42 42) u103 103) u106 106),Z568,Z568⟩,⟨Z1412,Z5209,Z1412,Z1412⟩,⟨(R u60 Z2248 60),Z6134,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3352,Z7326,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R (R Z7406 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z607,(R (R Z4744 u42 42) u106 106),Z607,Z607⟩,⟨(R u60 Z1433 60),Z5242,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2299 45),Z6242,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z158,Z3689,(R (R (R Z7485 u16 16) u64 64) u80 80),Z158⟩,⟨Z959,(R (R Z4852 u42 42) u106 106),Z959,Z959⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5376 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6614 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z296,Z4062,(R Z7709 u104 104),Z296⟩,⟨(R u24 Z1155 24),Z4982,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1839,Z5546,Z1839,Z1839⟩,⟨(R u113 Z2720 113),Z6841,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z488,Z4335,(R Z7836 u64 64),Z488⟩,⟨Z1345,Z5110,Z1345,Z1345⟩,⟨(R u56 Z2042 56),(R Z5762 u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u60 Z3054 60),(R Z7120 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u65 Z31 65)⟩,⟨Z688,Z4772,Z688,Z688⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5278 u42 42) u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2331 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z185,Z3760,Z7522,Z185⟩,⟨(R u24 Z995 24),Z4909,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5424 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z6735,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z331,Z4135,(R Z7733 u104 104),Z331⟩,⟨Z1200,(R Z5013 u103 103),Z1200,Z1200⟩,⟨(R Z1870 u104 104),Z5592,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6872,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z524,(R Z4437 u103 103),Z524,Z524⟩,⟨Z1365,Z5139,Z1365,Z1365⟩,⟨Z2191,Z5986,Z2191,Z2191⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7199 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u65 Z64 65)⟩,⟨(R Z748 u16 16),Z4799,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5321 u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2397 45),Z6406,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,Z7582,(R u65 Z239 65)⟩,⟨(R u29 Z1044 29),Z4931,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1787,(R (R Z5457 u42 42) u106 106),Z1787,Z1787⟩,⟨Z2574,(R (R Z6787 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z360,(R Z4190 u84 84),(R Z7771 u104 104),Z360⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5061,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1956,(R (R (R Z5625 u42 42) u103 103) u106 106),Z1956,Z1956⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6984 u104 104),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z555,(R Z4558 u103 103),Z555,Z555⟩,⟨Z1396,(R Z5193 u84 84),Z1396,Z1396⟩,⟨Z2225,Z6074,Z2225,Z2225⟩,⟨Z3319,(R (R Z7302 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R (R Z7469 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4821,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5346 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2467,(R Z6538 u104 104),Z2467,Z2467⟩⟩,⟨⟨Z277,Z3983,Z7621,Z277⟩,⟨Z1127,Z4955,Z1127,Z1127⟩,⟨Z1823,Z5509,Z1823,Z1823⟩,⟨(R u113 Z2616 113),(R Z6810 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z429,(R Z4263 u84 84),(R Z7804 u104 104),Z429⟩,⟨Z1317,(R (R (R Z5081 u42 42) u84 84) u106 106),Z1317,Z1317⟩,⟨Z1986,Z5708,Z1986,Z1986⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7075 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z575,(R Z4628 u103 103),Z575,Z575⟩,⟨(R u60 Z1417 60),(R (R Z5215 u42 42) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2259 60),Z6150,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3370,Z7356,Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R Z614 u80 80),(R Z4752 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1451,(R (R Z5251 u42 42) u106 106),Z1451,Z1451⟩,⟨(R u109 Z2313 109),Z6270,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z162,Z3718,Z7492,Z162⟩,⟨Z980,(R (R Z4861 u42 42) u106 106),Z980,Z980⟩,⟨(R Z1654 u88 88),(R Z5384 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),Z6630,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,(R Z4092 u103 103),Z7715,Z300⟩,⟨Z1167,Z4986,Z1167,Z1167⟩,⟨Z1852,Z5554,Z1852,Z1852⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6848 u104 104),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z499,(R (R Z4342 u42 42) u106 106),(R Z7850 u64 64),Z499⟩,⟨Z1349,Z5118,Z1349,Z1349⟩,⟨(R u56 Z2047 56),(R (R (R Z5789 u42 42) u103 103) u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u60 Z3061 60),(R Z7148 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R (R Z7440 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z695 u16 16),(R (R Z4777 u42 42) u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5287 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3764,Z7533,(R Z191 u84 84)⟩,⟨Z999,(R (R Z4914 u42 42) u106 106),Z999,Z999⟩,⟨(R Z1736 u42 42),Z5434,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2531 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z343,Z4144,Z7738,Z343⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5023,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z1906 109),(R Z5600 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2797 56),(R (R Z6932 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z539,(R Z4481 u103 103),Z539,Z539⟩,⟨Z1381,Z5143,Z1381,Z1381⟩,⟨Z2209,Z6006,Z2209,Z2209⟩,⟨(R u127 Z3242 127),(R Z7265 u104 104),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R (R Z7457 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z771 u80 80),Z4803,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5329 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6422,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z256,Z3864,Z7591,Z256⟩,⟨(R u93 Z1076 93),(R Z4939 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,(R (R Z5466 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u49 Z2588 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u24 Z369 24),Z4200,Z7776,(R u24 Z369 24)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5065 u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z1968,(R (R Z5633 u42 42) u106 106),Z1968,Z1968⟩,⟨(R u49 Z2895 49),(R Z7009 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z559,(R (R Z4564 u42 42) u106 106),Z559,Z559⟩,⟨Z1403,(R Z5197 u84 84),Z1403,Z1403⟩,⟨Z2236,Z6090,Z2236,Z2236⟩,⟨Z3327,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z907,Z4829,Z907,Z907⟩,⟨(R u29 Z1567 29),(R Z5354 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2484 u80 80),Z6554,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z284,Z3991,(R Z7689 u104 104),Z284⟩,⟨Z1139,Z4960,Z1139,Z1139⟩,⟨Z1827,Z5515,Z1827,Z1827⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6814,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4280 u84 84),(R Z7808 u104 104),(R u65 Z446 65)⟩,⟨Z1327,Z5089,Z1327,Z1327⟩,⟨Z1999,(R Z5717 u103 103),Z1999,Z1999⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7079 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z585,(R (R Z4654 u42 42) u106 106),Z585,Z585⟩,⟨Z1421,Z5225,Z1421,Z1421⟩,⟨Z2273,(R Z6166 u64 64),Z2273,Z2273⟩,⟨Z3378,(R Z7372 u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R (R Z7417 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4757,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5260 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z166,Z3729,Z7497,Z166⟩,⟨(R Z985 u84 84),Z4871,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5392 u84 84) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z6670 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z314,Z4123,Z7719,Z314⟩,⟨Z1190,(R (R Z4995 u42 42) u106 106),Z1190,Z1190⟩,⟨Z1859,(R (R Z5566 u42 42) u106 106),Z1859,Z1859⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6856 u104 104),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z508 u106 106),Z4377,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1354,Z5122,Z1354,Z1354⟩,⟨Z2052,(R (R Z5797 u42 42) u106 106),Z2052,Z2052⟩,⟨(R u60 Z3068 60),(R (R Z7188 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R (R Z7444 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z719 u80 80),(R Z4786 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5313 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6358,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R Z7551 u64 64),(R u1 Z195 1)⟩,⟨Z1003,Z4922,Z1003,Z1003⟩,⟨Z1754,Z5438,Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z6773,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4156,(R Z7745 u104 104),(R Z350 u103 103)⟩,⟨(R u24 Z1209 24),(R Z5031 u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1936,Z5608,Z1936,Z1936⟩,⟨(R u56 Z2841 56),(R (R Z6939 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z544,Z4517,Z544,Z544⟩,⟨Z1388,(R Z5157 u103 103),Z1388,Z1388⟩,⟨Z2213,Z6038,Z2213,Z2213⟩,⟨(R u127 Z3254 127),Z7278,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R (R (R Z7461 u16 16) u80 80) u104 104),Z88⟩,⟨Z776,Z4808,Z776,Z776⟩,⟨(R u93 Z1528 93),(R (R (R Z5333 u42 42) u84 84) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2440,Z6438,Z2440,Z2440⟩⟩,⟨⟨Z265,Z3874,(R Z7610 u104 104),Z265⟩,⟨(R u93 Z1088 93),(R Z4943 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1814 u103 103),(R (R Z5474 u42 42) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z6799,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4224 u103 103),(R Z7786 u64 64),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1281 93),(R Z5073 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1972 u104 104),Z5657,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2933 113),Z7022,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z563,(R Z4592 u103 103),Z563,Z563⟩,⟨Z1408,(R (R (R Z5201 u42 42) u84 84) u106 106),Z1408,Z1408⟩,⟨Z2240,Z6114,Z2240,Z2240⟩,⟨Z3335,Z7314,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R (R Z7477 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z930 u84 84),Z4838,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5364 u84 84),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2490 49),Z6578,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z288,Z4012,(R Z7697 u104 104),Z288⟩,⟨(R Z1143 u88 88),Z4970,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1831,(R (R Z5525 u42 42) u106 106),Z1831,Z1831⟩,⟨(R (R Z2677 u84 84) u120 120),Z6830,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z459,Z4313,Z7818,Z459⟩,⟨Z1333,Z5102,Z1333,Z1333⟩,⟨Z2032,(R Z5726 u103 103),Z2032,Z2032⟩,⟨(R u127 Z3037 127),Z7084,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z593,(R Z4735 u84 84),Z593,Z593⟩,⟨Z1425,Z5229,Z1425,Z1425⟩,⟨(R (R Z2289 u106 106) u124 124),Z6190,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3408,(R Z7391 u64 64),Z3408,Z3408⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u1 Z5 1)⟩,⟨Z601,Z4741,Z601,Z601⟩,⟨Z1430,(R Z5239 u103 103),Z1430,Z1430⟩,⟨(R (R Z2294 u106 106) u124 124),Z6218,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z139,Z3684,(R (R (R Z7482 u16 16) u64 64) u80 80),Z139⟩,⟨Z936,Z4849,Z936,Z936⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5373 u84 84),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2505 49),(R Z6602 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z293,(R (R Z4023 u42 42) u106 106),(R Z7706 u104 104),Z293⟩,⟨Z1148,Z4979,Z1148,Z1148⟩,⟨Z1836,Z5536,Z1836,Z1836⟩,⟨(R u113 Z2713 113),(R Z6838 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z481 u42 42),Z4326,(R Z7831 u64 64),(R Z481 u42 42)⟩,⟨Z1342,(R Z5107 u103 103),Z1342,Z1342⟩,⟨(R u56 Z2038 56),(R (R Z5754 u42 42) u106 106),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u127 Z3044 127),Z7091,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4769,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5270 u42 42) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z178,Z3756,Z7517,Z178⟩,⟨Z992,Z4904,Z992,Z992⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5420,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6729,Z2522,Z2522⟩⟩,⟨⟨Z323,Z4131,Z7724,Z323⟩,⟨(R Z1197 u88 88),(R (R Z5005 u42 42) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1867 u104 104),Z5589,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6869,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z518,(R Z4390 u103 103),Z518,Z518⟩,⟨Z1359,(R (R Z5131 u42 42) u106 106),Z1359,Z1359⟩,⟨(R u109 Z2128 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7195 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R (R Z7450 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z745 u16 16),(R (R Z4791 u84 84) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5318 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z6382,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R Z7565 u64 64),(R u65 Z227 65)⟩,⟨(R u24 Z1008 24),Z4928,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1763 u106 106),Z5454,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2556 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4164 u42 42) u106 106),Z7756,(R u24 Z356 24)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5058,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1946,(R Z5617 u103 103),Z1946,Z1946⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z550,(R (R Z4527 u42 42) u106 106),Z550,Z550⟩,⟨Z1393,(R Z5166 u103 103),Z1393,Z1393⟩,⟨Z2222,Z6062,Z2222,Z2222⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4818 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1552 u126 126),(R Z5343 u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6510,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z273,Z3879,Z7618,Z273⟩,⟨(R u24 Z1108 24),Z4952,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1820,(R Z5483 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2613 113),(R Z6805 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4258 u84 84),(R Z7801 u104 104),(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),(R Z5078 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1981,Z5674,Z1981,Z1981⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7071 u16 16) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z569,(R (R (R Z4624 u42 42) u103 103) u106 106),Z569,Z569⟩,⟨Z1413,Z5210,Z1413,Z1413⟩,⟨Z2249,(R Z6138 u104 104),Z2249,Z2249⟩,⟨Z3353,(R Z7345 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R (R Z7407 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z611,Z4745,Z611,Z611⟩,⟨Z1440,Z5247,Z1440,Z1440⟩,⟨(R u45 Z2303 45),Z6250,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z159,Z3691,(R (R Z7486 u16 16) u80 80),Z159⟩,⟨Z960,Z4854,Z960,Z960⟩,⟨Z1639,(R Z5377 u84 84),Z1639,Z1639⟩,⟨(R u113 Z2509 113),(R Z6618 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z297,Z4079,(R Z7710 u104 104),Z297⟩,⟨(R u24 Z1158 24),(R Z4983 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1846,(R Z5551 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2726 113),Z6842,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z491,Z4336,Z7840,Z491⟩,⟨Z1346,Z5115,Z1346,Z1346⟩,⟨(R u56 Z2044 56),(R Z5763 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z3055 60),Z7130,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R (R Z7437 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z689,Z4773,Z689,Z689⟩,⟨(R u93 Z1484 93),Z5279,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6330 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R Z188 u84 84),Z3761,Z7524,(R Z188 u84 84)⟩,⟨(R u24 Z996 24),Z4910,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1712,Z5426,Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6742,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z332,Z4136,Z7734,Z332⟩,⟨(R u24 Z1202 24),(R (R Z5014 u42 42) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z1873 45),Z5593,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2785 u126 126),(R Z6873 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z525,(R (R Z4442 u42 42) u106 106),Z525,Z525⟩,⟨Z1368,(R Z5140 u103 103),Z1368,Z1368⟩,⟨Z2197,Z5990,Z2197,Z2197⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7200 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R (R Z7454 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z750,Z4800,Z750,Z750⟩,⟨(R u29 Z1505 29),(R Z5322 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6410,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z244,Z3860,Z7583,Z244⟩,⟨(R u29 Z1056 29),Z4932,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1788,Z5458,Z1788,Z1788⟩,⟨(R u49 Z2578 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u24 Z363 24),Z4194,(R Z7773 u104 104),(R u24 Z363 24)⟩,⟨(R u24 Z1218 24),Z5062,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1957,(R Z5626 u103 103),Z1957,Z1957⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6987,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z556,(R Z4559 u103 103),Z556,Z556⟩,⟨Z1400,(R Z5194 u84 84),Z1400,Z1400⟩,⟨Z2230,Z6078,Z2230,Z2230⟩,⟨Z3320,(R (R Z7303 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R (R Z7470 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z883,Z4826,Z883,Z883⟩,⟨(R u29 Z1556 29),(R Z5347 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2473,Z6542,Z2473,Z2473⟩⟩,⟨⟨Z281,Z3984,(R Z7622 u64 64),Z281⟩,⟨Z1128,Z4957,Z1128,Z1128⟩,⟨Z1824,Z5512,Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z6811,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4265 u84 84),(R Z7805 u104 104),(R u65 Z434 65)⟩,⟨Z1321,(R Z5082 u84 84),Z1321,Z1321⟩,⟨Z1987,(R Z5709 u103 103),Z1987,Z1987⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7076 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z579,(R (R Z4650 u42 42) u106 106),Z579,Z579⟩,⟨Z1418,Z5216,Z1418,Z1418⟩,⟨(R u60 Z2261 60),Z6154,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3372,(R Z7362 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R (R Z7412 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),Z4753,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1460 u84 84),Z5253,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2314 109),Z6278,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z163,Z3719,Z7494,Z163⟩,⟨Z981,Z4863,Z981,Z981⟩,⟨(R Z1655 u80 80),(R Z5385 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6658,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z308,(R (R Z4094 u42 42) u106 106),Z7716,Z308⟩,⟨Z1174,Z4991,Z1174,Z1174⟩,⟨Z1853,(R (R (R Z5559 u42 42) u103 103) u106 106),Z1853,Z1853⟩,⟨(R u56 Z2737 56),Z6849,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z502,(R (R Z4343 u42 42) u106 106),Z502,Z502⟩,⟨Z1350,(R Z5119 u103 103),Z1350,Z1350⟩,⟨Z2048,(R Z5790 u103 103),Z2048,Z2048⟩,⟨(R u60 Z3062 60),Z7152,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R (R Z7441 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z714,Z4779,Z714,Z714⟩,⟨(R u93 Z1489 93),(R (R Z5292 u42 42) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6342 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R Z192 u84 84),Z3767,Z7537,(R Z192 u84 84)⟩,⟨(R u24 Z1000 24),Z4915,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1737 u42 42),(R Z5435 u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2532 49),Z6769,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z347,Z4147,(R Z7741 u104 104),Z347⟩,⟨(R u24 Z1206 24),Z5024,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z1917 109),(R (R Z5601 u42 42) u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u127 Z2828 127),(R (R Z6935 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z541,(R (R Z4486 u42 42) u106 106),Z541,Z541⟩,⟨Z1383,Z5148,Z1383,Z1383⟩,⟨Z2210,Z6014,Z2210,Z2210⟩,⟨(R u127 Z3244 127),(R Z7267 u104 104),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R (R Z7458 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z772 u80 80),Z4804,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5330 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2421 109),Z6426,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z261,Z3866,Z7599,Z261⟩,⟨(R u93 Z1077 93),(R Z4940 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1801,Z5467,Z1801,Z1801⟩,⟨(R u49 Z2589 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u24 Z372 24),Z4211,Z7779,(R u24 Z372 24)⟩,⟨(R u24 Z1222 24),(R (R Z5066 u42 42) u106 106),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z1969,Z5654,Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z560,Z4572,Z560,Z560⟩,⟨Z1404,(R Z5198 u84 84),Z1404,Z1404⟩,⟨Z2237,Z6102,Z2237,Z2237⟩,⟨Z3328,Z7307,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,(R (R Z7474 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z908,(R Z4830 u103 103),Z908,Z908⟩,⟨(R u93 Z1580 93),(R Z5357 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6558,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z285,Z3994,Z7690,Z285⟩,⟨Z1140,Z4961,Z1140,Z1140⟩,⟨Z1828,Z5521,Z1828,Z1828⟩,⟨(R u60 Z2648 60),Z6815,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4284 u84 84) u103 103),(R Z7809 u104 104),(R u65 Z447 65)⟩,⟨Z1328,Z5090,Z1328,Z1328⟩,⟨Z2001,(R (R Z5718 u42 42) u106 106),Z2001,Z2001⟩,⟨Z2999,(R (R Z7080 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4655 u42 42) u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1422 60),Z5226,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2275,(R (R Z6174 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3382,(R Z7375 u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R (R Z7418 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4759,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5261 u42 42) u106 106),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z167,Z3733,Z7498,Z167⟩,⟨(R Z986 u84 84),(R (R (R Z4876 u42 42) u103 103) u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5397 u42 42) u84 84) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6674,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z315,Z4124,Z7720,Z315⟩,⟨Z1192,Z4996,Z1192,Z1192⟩,⟨Z1860,(R (R Z5567 u42 42) u106 106),Z1860,Z1860⟩,⟨(R u56 Z2750 56),(R Z6857 u104 104),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z509 u106 106),Z4378,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1355,Z5127,Z1355,Z1355⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨(R u60 Z3072 60),(R (R Z7191 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u1 Z41 1)⟩,⟨(R Z720 u80 80),(R Z4787 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5314 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6362,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z200 1),Z3826,Z7552,(R u1 Z200 1)⟩,⟨Z1004,Z4923,Z1004,Z1004⟩,⟨(R Z1759 u106 106),Z5443,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2552 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4159 u103 103),Z7748,(R Z351 u103 103)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z5036 u42 42) u106 106),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1937,(R Z5609 u103 103),Z1937,Z1937⟩,⟨(R u56 Z2843 56),(R (R Z6940 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z545,Z4519,Z545,Z545⟩,⟨Z1389,(R (R Z5158 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2214,(R (R Z6042 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7280,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4813,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),(R Z5334 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2446,Z6442,Z2446,Z2446⟩⟩,⟨⟨Z267,Z3875,(R (R Z7611 u64 64) u104 104),Z267⟩,⟨Z1091,(R (R Z4944 u84 84) u103 103),Z1091,Z1091⟩,⟨Z1815,Z5475,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6800,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4226 u42 42) u106 106),(R Z7797 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1286 93),(R Z5074 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1973 u104 104),Z5658,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2934 113),Z7039,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,(R (R Z4595 u42 42) u106 106),Z564,Z564⟩,⟨Z1409,(R Z5202 u84 84),Z1409,Z1409⟩,⟨Z2241,Z6118,Z2241,Z2241⟩,⟨Z3337,Z7317,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨(R Z931 u84 84),Z4840,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6582,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z289,Z4015,Z7698,Z289⟩,⟨(R Z1144 u88 88),(R Z4971 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1832,Z5532,Z1832,Z1832⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6831 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z460,Z4314,Z7820,Z460⟩,⟨Z1335,Z5103,Z1335,Z1335⟩,⟨(R u56 Z2033 56),(R Z5727 u103 103),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u127 Z3038 127),Z7086,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z594,Z4736,Z594,Z594⟩,⟨(R u60 Z1426 60),Z5230,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2290 u106 106),Z6194,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3417,(R (R Z7398 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3434,(R (R Z7404 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z605,Z4742,Z605,Z605⟩,⟨(R u60 Z1431 60),(R (R Z5240 u42 42) u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2297 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z141,Z3686,(R (R Z7483 u16 16) u80 80),Z141⟩,⟨Z941,Z4850,Z941,Z941⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5374 u84 84) u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2506 113),(R Z6606 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z294,(R (R Z4024 u42 42) u106 106),(R Z7707 u104 104),Z294⟩,⟨(R u24 Z1153 24),Z4980,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1837,Z5537,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6839,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4327,Z7833,(R Z483 u42 42)⟩,⟨Z1343,(R (R Z5108 u42 42) u106 106),Z1343,Z1343⟩,⟨Z2039,Z5756,Z2039,Z2039⟩,⟨Z3045,Z7092,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R (R Z7434 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4770,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1475 29),Z5272,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6321 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z180,Z3758,Z7518,Z180⟩,⟨Z993,Z4907,Z993,Z993⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5422,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z328,Z4132,Z7730,Z328⟩,⟨(R Z1198 u88 88),Z5006,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1868,(R Z5590 u103 103),Z1868,Z1868⟩,⟨(R (R Z2782 u120 120) u126 126),Z6870,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z519,(R Z4392 u103 103),Z519,Z519⟩,⟨Z1360,Z5132,Z1360,Z1360⟩,⟨(R Z2133 u106 106),Z5974,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7196 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R (R Z7451 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z746 u16 16),(R (R (R Z4792 u42 42) u84 84) u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5319 u84 84) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2393 45),Z6386,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,Z7579,(R u65 Z232 65)⟩,⟨Z1009,(R Z4929 u103 103),Z1009,Z1009⟩,⟨Z1765,Z5455,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z357,Z4168,(R Z7769 u104 104),Z357⟩,⟨(R u24 Z1215 24),Z5059,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1948,(R (R Z5618 u42 42) u106 106),Z1948,Z1948⟩,⟨(R u56 Z2852 56),Z6950,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z551,Z4555,Z551,Z551⟩,⟨Z1394,(R (R Z5173 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2223,Z6066,Z2223,Z2223⟩,⟨Z3317,(R (R Z7300 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4819 u42 42) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R (R Z5344 u84 84) u103 103),Z1553,Z1553⟩,⟨(R (R Z2460 u16 16) u64 64),Z6518,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z275,Z3881,Z7619,Z275⟩,⟨(R u24 Z1111 24),Z4953,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1821,(R (R Z5488 u42 42) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6807,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4261 u84 84),(R (R Z7802 u64 64) u104 104),(R u1 Z414 1)⟩,⟨Z1304,(R Z5079 u84 84),Z1304,Z1304⟩,⟨Z1983,(R (R Z5688 u42 42) u106 106),Z1983,Z1983⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7072 u16 16) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z573,(R Z4625 u103 103),Z573,Z573⟩,⟨Z1414,Z5211,Z1414,Z1414⟩,⟨(R u60 Z2250 60),Z6142,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3357,Z7347,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3455,(R (R Z7408 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z612 u80 80),Z4746,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1442,Z5249,Z1442,Z1442⟩,⟨(R u45 Z2306 45),Z6258,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z160,Z3706,(R (R (R Z7487 u16 16) u64 64) u80 80),Z160⟩,⟨Z962,Z4859,Z962,Z962⟩,⟨Z1645,(R (R Z5382 u84 84) u103 103),Z1645,Z1645⟩,⟨(R u113 Z2510 113),(R Z6622 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z298,(R Z4089 u103 103),Z7712,Z298⟩,⟨Z1160,(R (R Z4984 u42 42) u106 106),Z1160,Z1160⟩,⟨Z1847,(R (R Z5552 u42 42) u106 106),Z1847,Z1847⟩,⟨(R Z2731 u125 125),Z6843,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z496,(R Z4340 u103 103),(R Z7841 u64 64),Z496⟩,⟨Z1347,Z5116,Z1347,Z1347⟩,⟨Z2045,(R (R Z5769 u42 42) u106 106),Z2045,Z2045⟩,⟨(R u60 Z3056 60),(R Z7145 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R (R Z7438 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z693 u16 16),Z4775,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5285 u42 42) u103 103) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z189,Z3762,Z7525,Z189⟩,⟨Z997,Z4912,Z997,Z997⟩,⟨(R Z1734 u42 42),Z5431,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2529 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z334,Z4139,Z7735,Z334⟩,⟨(R u24 Z1203 24),Z5016,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z1886 45),Z5598,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z6886 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z531,(R (R Z4443 u42 42) u106 106),Z531,Z531⟩,⟨Z1369,(R (R Z5141 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2198,Z5994,Z2198,Z2198⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R (R Z7455 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z767,Z4801,Z767,Z767⟩,⟨(R u29 Z1506 29),(R Z5327 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6414,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z247,Z3861,Z7584,Z247⟩,⟨Z1065,(R Z4937 u84 84),Z1065,Z1065⟩,⟨Z1789,Z5459,Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4195,(R Z7774 u104 104),(R u24 Z365 24)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5063,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1960,(R Z5627 u103 103),Z1960,Z1960⟩,⟨(R (R u56 Z2861 56) u64 64),Z6994,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z557,(R Z4560 u103 103),Z557,Z557⟩,⟨Z1401,(R Z5195 u84 84),Z1401,Z1401⟩,⟨Z2231,Z6082,Z2231,Z2231⟩,⟨Z3323,(R (R Z7304 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R (R Z7471 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z894,Z4827,Z894,Z894⟩,⟨(R u29 Z1564 29),(R Z5352 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u104 104),Z6546,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z282,(R Z3986 u84 84),(R Z7631 u64 64),Z282⟩,⟨Z1131,(R Z4958 u103 103),Z1131,Z1131⟩,⟨Z1825,(R Z5513 u103 103),Z1825,Z1825⟩,⟨Z2628,Z6812,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),(R Z4270 u84 84),(R Z7806 u104 104),(R u65 Z440 65)⟩,⟨Z1322,(R Z5083 u84 84),Z1322,Z1322⟩,⟨Z1996,(R (R Z5710 u42 42) u106 106),Z1996,Z1996⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7077 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z580,(R (R Z4651 u42 42) u106 106),Z580,Z580⟩,⟨Z1419,Z5223,Z1419,Z1419⟩,⟨(R u60 Z2262 60),Z6158,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3373,(R Z7370 u104 104),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z21 65)⟩,⟨(R Z617 u80 80),Z4754,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5258,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z164,Z3721,Z7495,Z164⟩,⟨(R Z983 u84 84),(R Z4868 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R (R Z5390 u42 42) u84 84) u103 103) u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6662,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z309,(R (R Z4095 u42 42) u106 106),(R Z7717 u64 64),Z309⟩,⟨Z1186,Z4993,Z1186,Z1186⟩,⟨Z1854,(R Z5560 u103 103),Z1854,Z1854⟩,⟨(R u56 Z2746 56),Z6850,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z506,Z4348,Z506,Z506⟩,⟨Z1352,(R (R Z5120 u42 42) u106 106),Z1352,Z1352⟩,⟨(R u56 Z2049 56),(R Z5791 u103 103),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u60 Z3066 60),(R (R Z7173 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R (R Z7442 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z715,(R Z4784 u84 84),Z715,Z715⟩,⟨(R u93 Z1490 93),(R (R Z5293 u42 42) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3771,Z7546,(R Z193 u84 84)⟩,⟨(R u24 Z1001 24),Z4916,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1750,(R (R Z5436 u42 42) u106 106),Z1750,Z1750⟩,⟨(R u113 Z2549 113),(R Z6771 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4152,(R Z7742 u104 104),(R Z348 u103 103)⟩,⟨(R u24 Z1207 24),(R (R (R Z5029 u42 42) u103 103) u106 106),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z1920 u103 103),Z5602,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u127 Z2831 127),(R (R Z6936 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z542,(R (R Z4487 u42 42) u106 106),Z542,Z542⟩,⟨Z1384,(R Z5149 u103 103),Z1384,Z1384⟩,⟨Z2211,Z6030,Z2211,Z2211⟩,⟨(R u127 Z3245 127),(R Z7269 u104 104),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R (R Z7459 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z773 u80 80),(R Z4805 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5331 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6430,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z262,Z3868,(R Z7605 u104 104),Z262⟩,⟨(R u93 Z1082 93),(R Z4941 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1812 u103 103),Z5468,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z6793,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z380,Z4217,Z7782,Z380⟩,⟨Z1254,Z5067,Z1254,Z1254⟩,⟨Z1970,(R Z5655 u103 103),Z1970,Z1970⟩,⟨(R u113 Z2927 113),Z7017,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z561,(R Z4590 u103 103),Z561,Z561⟩,⟨Z1406,(R Z5199 u84 84),Z1406,Z1406⟩,⟨Z2238,Z6106,Z2238,Z2238⟩,⟨Z3331,Z7309,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,(R (R Z7475 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z926,(R (R Z4831 u42 42) u106 106),Z926,Z926⟩,⟨(R u93 Z1581 93),(R Z5358 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6570 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z286,Z3996,Z7691,Z286⟩,⟨Z1141,Z4967,Z1141,Z1141⟩,⟨Z1829,Z5523,Z1829,Z1829⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6817 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4288 u42 42) u84 84) u106 106),(R (R Z7811 u64 64) u104 104),(R u65 Z452 65)⟩,⟨Z1329,Z5093,Z1329,Z1329⟩,⟨Z2002,Z5719,Z2002,Z2002⟩,⟨(R u60 Z3009 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4656 u42 42) u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1423 60),(R Z5227 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2277,Z6178,Z2277,Z2277⟩,⟨Z3384,Z7380,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R (R Z7419 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4760 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5262,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z172,Z3735,(R Z7500 u64 64),Z172⟩,⟨Z988,(R Z4878 u103 103),Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5398 u42 42) u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6690,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z318,(R Z4126 u84 84),Z7721,Z318⟩,⟨Z1193,Z4997,Z1193,Z1193⟩,⟨Z1864,Z5572,Z1864,Z1864⟩,⟨(R u62 Z2754 62),(R Z6858 u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z510 u106 106),Z4382,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1356,Z5128,Z1356,Z1356⟩,⟨(R Z2107 u42 42),(R Z5823 u103 103),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7192 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R (R Z7446 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z721 u80 80),(R Z4788 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5315 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z6365,Z2382,Z2382⟩⟩,⟨⟨Z218,Z3827,Z7554,Z218⟩,⟨Z1005,Z4924,Z1005,Z1005⟩,⟨(R Z1760 u106 106),Z5445,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2553 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4160 u103 103),Z7749,(R Z352 u103 103)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R Z5037 u42 42) u106 106),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1940,(R (R Z5610 u42 42) u106 106),Z1940,Z1940⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z6941 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z546,Z4520,Z546,Z546⟩,⟨Z1390,Z5159,Z1390,Z1390⟩,⟨Z2217,Z6046,Z2217,Z2217⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7293 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4814,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5335 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2456 u64 64),Z6494,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z268,Z3876,Z7612,Z268⟩,⟨Z1095,(R (R (R Z4945 u42 42) u84 84) u106 106),Z1095,Z1095⟩,⟨(R Z1817 u103 103),Z5476,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6801,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4227 u42 42) u106 106),(R Z7798 u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1287 93),(R Z5075 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1974 u104 104),(R (R Z5665 u42 42) u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2939 113),Z7054,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z565,(R (R Z4596 u42 42) u106 106),Z565,Z565⟩,⟨Z1410,(R Z5203 u84 84),Z1410,Z1410⟩,⟨Z2242,Z6126,Z2242,Z2242⟩,⟨Z3339,Z7318,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3679,(R (R Z7479 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z932 u84 84),(R Z4841 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1591 93),(R (R (R Z5366 u42 42) u84 84) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),Z6586,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z290,(R Z4017 u103 103),Z7699,Z290⟩,⟨(R Z1145 u88 88),(R (R Z4972 u42 42) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1833,Z5533,Z1833,Z1833⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6833,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z470,Z4316,Z7821,Z470⟩,⟨Z1336,Z5104,Z1336,Z1336⟩,⟨Z2034,(R (R Z5732 u42 42) u106 106),Z2034,Z2034⟩,⟨Z3041,Z7088,Z3041,Z3041⟩⟩,⟨⟨Z595,Z4737,Z595,Z595⟩,⟨Z1427,Z5236,Z1427,Z1427⟩,⟨(R (R Z2291 u106 106) u124 124),Z6198,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3418,(R (R Z7400 u16 16) u80 80),Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37582 ok37582)
