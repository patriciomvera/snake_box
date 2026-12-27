import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s32189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 7969930296323065118788) (lf 57349)) (node (lf 417827) (lf 864791194952532022) (lf 417827) (lf 417827)) (node (lf 855787295240175770) (lf 819747494782468136) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778323) (lf 91268994875406) (lf 778323) (lf 778323))) (node (node (lf 22541129293831) (lf 3457357) (lf 22541129293831) (lf 22541129293831)) (node (lf 128104447402121) (lf 1008898681950502928) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940559313576148996) (lf 117653516156980) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 7231952421693516349462) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 105564055535632) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524510375) (lf 6420241640352802766872) (lf 97318524510375) (lf 97318524510375)) (node (lf 7969930299079227113608) (lf 101166882185272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 893005) (lf 134153707094086) (lf 893005) (lf 893005))) (node (node (lf 7896026205551489900678) (lf 1008892084880695324) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505339063) (lf 7084369465202851627036) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832836757) (lf 7969822176946659196936) (lf 14832836757) (lf 14832836757)) (node (lf 1693418338057388088) (lf 8707800042780114944038) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1597587) (lf 3375405) (lf 7969930297422576746566) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 963880284506996808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 8264925065921484406828) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 1098975075632054286) (lf 794717) (lf 794717))) (node (node (lf 92919001325701) (lf 3490145) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034107016) (lf 100059182432272) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503909063) (lf 963880277192048712) (lf 15503909063) (lf 15503909063)) (node (lf 16443547845) (lf 135250937036836) (lf 16443547845) (lf 16443547845))) (node (node (lf 1220629) (lf 878287699444989976) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651726) (lf 900803493190074392) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 1108013062084804712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958063) (lf 129757942218856) (lf 1958063) (lf 1958063))) (node (node (lf 84122774184073) (lf 900806791725080606) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 756691602306826270) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 8560226073697495678984) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248821441) (lf 972885283463430212) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 8707836094666878156880) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 819738698689216528) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564831) (lf 8265042159511796252716) (lf 1564831) (lf 1564831)) (node (lf 1585320401457348688) (lf 101165002326036) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 11068532865973856059428) (lf 963880277192015888) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874309) (lf 828747553117241358) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 13288996934) (lf 16040911047) (lf 16040911047))) (node (node (lf 702645114753925252) (lf 83567984533528) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 92487031301390908245950482) (lf 6420178592157042720796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130855844004038) (lf 90169080578056) (lf 130855844004038) (lf 130855844004038)) (node (lf 16577880243) (lf 8707610890496253411364) (lf 16577880243) (lf 16577880243))) (node (node (lf 237595) (lf 819749701120606252) (lf 237595) (lf 237595)) (node (lf 4362543145) (lf 7379481342685233922078) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164759) (lf 1153055654153191432) (lf 135804116164759) (lf 135804116164759)) (node (lf 3178761) (lf 140751448440912) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 1153055660595642472) (lf 2617434119)) (node (lf 57727112241161) (lf 1008892084880637968) (lf 57727112241161) (lf 57727112241161)) (node (lf 9445602264933595545776) (lf 8265006131814288850990) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892581) (lf 91269531746326) (lf 1892581) (lf 1892581))) (node (node (lf 94567463469188) (lf 3383707) (lf 94567463469188) (lf 94567463469188)) (node (lf 6936768500368374268044) (lf 6198817661073102192664) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 13288824902) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541313192) (lf 134152767569976) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 118207768879251) (lf 85766403686428) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 774704902915325980) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034097864) (lf 792724803009429512) (lf 15034097864) (lf 15034097864)) (node (lf 16577781975) (lf 1153051257985663012) (lf 16577781975) (lf 16577781975))) (node (node (lf 990895282651873420) (lf 963865983540813870) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499739) (lf 864777994974527518) (lf 499739) (lf 499739)) (node (lf 12691792317210438467608) (lf 135249326424076) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326229) (lf 7969930289725995352120) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 9076734940747651481668) (lf 1138821)) (node (lf 1466531) (lf 100066497495094) (lf 1466531) (lf 1466531)) (node (lf 4362575901) (lf 8264961092519480180776) (lf 4362575901) (lf 4362575901)) (node (lf 679963) (lf 108861181181966) (lf 679963) (lf 679963))) (node (node (lf 40133852274697) (lf 3408215) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 864785690750451728) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907571875973) (lf 864791189114060854) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 8707800033984021921814) (lf 7315693637) (lf 7315693637))) (node (node (lf 1224988445433233416) (lf 109964249595920) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97318524477583) (lf 774702703892070424) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443753096) (lf 972878684984377400) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906717924) (lf 127557308317776) (lf 15906717924) (lf 15906717924))) (node (node (lf 31337759301653) (lf 756694358199435294) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617327796375) (lf 8264961085922410414108) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443482309) (lf 7969876220142187741192) (lf 16443482309) (lf 16443482309)) (node (lf 208914994659388) (lf 8707908129171172032550) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 9076734941847163109446) (lf 1409359877)) (node (lf 125905692565637) (lf 117653516156995) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228309039) (lf 963864884029063212) (lf 4228309039) (lf 4228309039)) (node (lf 761885) (lf 8707800029585975410702) (lf 761885) (lf 761885))) (node (node (lf 756688309476966532) (lf 3195235) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7181033515) (lf 117653515960336) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 738675560167014408) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 107763280150566) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944596496389) (lf 774708756306296856) (lf 15944596496389) (lf 15944596496389)) (node (lf 106114751783085) (lf 819738700165857304) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939107644646129676) (lf 78074452492296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315726417) (lf 17181769832) (lf 7315726417) (lf 7315726417))) (node (node (lf 119307280507017) (lf 107212987531294) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655861) (lf 7895963155152276619294) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 1153035862943596552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 140750643134532) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 9003074071839315427408) (lf 11074183301)) (node (lf 100617059360903) (lf 963853888912556048) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 819750793317351470) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345474265) (lf 129752305074196) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 24740152582155) (lf 3449251) (lf 24740152582155) (lf 24740152582155)) (node (lf 97318390292645) (lf 1008923970718318608) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 828747553519894548) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 15839133804) (lf 15503777959) (lf 15503777959))) (node (node (lf 47832447000599) (lf 1008889885857701912) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638579237) (lf 7379409283991684235292) (lf 31339638579237) (lf 31339638579237)) (node (lf 130855441318030) (lf 107761266884616) (lf 130855441318030) (lf 130855441318030)) (node (lf 7852679221) (lf 891809494249029668) (lf 7852679221) (lf 7852679221))) (node (node (lf 1286299) (lf 94568939356204) (lf 1286299) (lf 1286299)) (node (lf 106115288719529) (lf 819741997224329246) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108004270019068054) (lf 8707529812508821061644) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178765) (lf 1108004267401068632) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 1153056760912593012) (lf 10134560903)) (node (lf 57728185999369) (lf 86864908501008) (lf 57728185999369) (lf 57728185999369)) (node (lf 1153027620096901296) (lf 1008901980485681198) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876131) (lf 108861718052886) (lf 1876131) (lf 1876131))) (node (node (lf 17043571204107) (lf 107212584452112) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707709974640019669132) (lf 6715326495137909162008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 15570526312) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 114362363281476) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782161559) (lf 864780749122306076) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633159703) (lf 6715398554930970476572) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990867) (lf 1153012773199069192) (lf 1990867) (lf 1990867)) (node (lf 7986913385) (lf 1062946280223637542) (lf 7986913385) (lf 7986913385))) (node (node (lf 10551960965571011592206) (lf 105564055535668) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 417835) (lf 8265042151815214858270) (lf 417835) (lf 417835)) (node (lf 123709622509769) (lf 972874285931233292) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293463) (lf 8560262128882793775160) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 9002983993249698086980) (lf 1138823)) (node (lf 55528357437477) (lf 900825483422752832) (lf 55528357437477) (lf 55528357437477)) (node (lf 499765) (lf 8265042157312772997160) (lf 499765) (lf 499765)) (node (lf 1810635) (lf 129751902421006) (lf 1810635) (lf 1810635))) (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521225897) (lf 1008900880973791248) (lf 128105521225897) (lf 128105521225897)) (node (lf 12027736550504451858498) (lf 1008906378532192310) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6778560549) (lf 11812503588) (lf 6778560549) (lf 6778560549))) (node (node (lf 1543675923) (lf 117653516083216) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221903) (lf 6715398552731947221016) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663115) (lf 972885282054144068) (lf 1663115) (lf 1663115)) (node (lf 15906668716) (lf 135253889826896) (lf 15906668716) (lf 15906668716))) (node (node (lf 48932092846103) (lf 86864908541982) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802505322663) (lf 8265006121918684200988) (lf 135802505322663) (lf 135802505322663)) (node (lf 990910679371776148) (lf 1153029265873731592) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17249001663) (lf 972878686393663544) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 9002983994349209714758) (lf 2483134469)) (node (lf 1026913085091496068) (lf 123158389325900) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575599) (lf 819749695282135084) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 1153040261392826382) (lf 6510338135) (lf 6510338135))) (node (node (lf 900812294652502150) (lf 3285391) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15772000427) (lf 100060658843664) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 140747891343368) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 127554489745446) (lf 7986798663) (lf 7986798663))) (node (node (lf 10182836929063844724740) (lf 83567380430872) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 864788446912544936) (lf 7896071238244798824472) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14027415695) (lf 1152999579059339272) (lf 14027415695) (lf 14027415695)) (node (lf 202317522337872) (lf 134156391448686) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 119309428007061) (lf 774711505823563816) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825655849) (lf 6715389548831227346974) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215052822) (lf 1153040260990173192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293443) (lf 1071965574777389126) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1153049062452035672) (lf 1105927)) (node (lf 8486322021408760414342) (lf 774704900767711248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691389105) (lf 1008901980485484590) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709823844560) (lf 792723704303091732) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 42333143965709) (lf 3219847) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 6420169582758764707864) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 11007123492) (lf 57730333745161) (lf 57730333745161)) (node (lf 860233) (lf 2097328) (lf 860233) (lf 860233))) (node (node (lf 47830836371463) (lf 878288799225069596) (lf 47830836371463) (lf 47830836371463)) (node (lf 64324987412501) (lf 756690502795198492) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223437) (lf 127552476479496) (lf 6510223437) (lf 6510223437)) (node (lf 7852564533) (lf 140749300858916) (lf 7852564533) (lf 7852564533))) (node (node (lf 1286173) (lf 1008900885470511148) (lf 1286173) (lf 1286173)) (node (lf 105565532897448) (lf 963857187447668766) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288983) (lf 101164465455116) (lf 6510288983) (lf 6510288983)) (node (lf 3293455) (lf 140753327489132) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335525) (lf 86866519113744) (lf 101716168335525) (lf 101716168335525)) (node (lf 680003) (lf 963870381587218484) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 129752439291926) (lf 1892515) (lf 1892515))) (node (node (lf 25840603750411) (lf 86865915133968) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049810471) (lf 7895918115857467949080) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906181) (lf 16509747227) (lf 128107668906181) (lf 128107668906181)) (node (lf 1071986469458493610) (lf 130855037943876) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985488007) (lf 900805692213452828) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104703966975552176150) (lf 7895990175650529263644) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564352197) (lf 936845488643768328) (lf 14564352197) (lf 14564352197)) (node (lf 7986815033) (lf 8560118003799113007142) (lf 7986815033) (lf 7986815033))) (node (node (lf 855771350710796430) (lf 5100822580) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548459) (lf 774711498374479912) (lf 1548459) (lf 1548459)) (node (lf 15101272217) (lf 8707800028486463782924) (lf 15101272217) (lf 15101272217)) (node (lf 3391773) (lf 1153052358839484472) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 1153051260133146692) (lf 1204363)) (node (lf 55528894341157) (lf 963875879145463872) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559213) (lf 783720896652492844) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 1153011674090078222) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605869320014209028) (lf 3375457) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8560118009301034123428) (lf 900815587817930768) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12027736550504384708614) (lf 8265042170506912530496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 118758262374436) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161191059) (lf 123151745310736) (lf 14161191059) (lf 14161191059)) (node (lf 131403384938639) (lf 7895990173451506008088) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 1044953871208480856) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648378493627318318) (lf 130856380121176) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 48932092846089) (lf 864777994168983582) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651925142) (lf 963856087936237596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269854576788) (lf 8707754990291166740488) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 140753999085758) (lf 1098979475960266808) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 1153051260267364422) (lf 4630814725)) (node (lf 56628540203047) (lf 756688302966505488) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292319) (lf 864785691555921964) (lf 12819292319) (lf 12819292319)) (node (lf 53332555800657) (lf 82473304375316) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 105558217064464) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 936833944040112140) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 135251071254566) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321931657349) (lf 864774695835664408) (lf 86321931657349) (lf 86321931657349)) (node (lf 105564995944616) (lf 1008889885857775640) (lf 105564995944616) (lf 105564995944616)) (node (lf 16040681671) (lf 82472499068936) (lf 16040681671) (lf 16040681671)) (node (lf 13651122103080490516530) (lf 17181868148) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 972878684850667668) (lf 864783498371137576) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543157) (lf 7895981169550786134046) (lf 4362543157) (lf 4362543157)) (node (lf 119311441649815) (lf 9003074032256896827400) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 972891880533196880) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 1153056759033544792) (lf 4764803079)) (node (lf 22542605918217) (lf 864776894657298448) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728441) (lf 8264961095818015064110) (lf 141300197728441) (lf 141300197728441)) (node (lf 843877) (lf 1153040261795479572) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 3441021) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812916909) (lf 7379400274593406222360) (lf 130304812916909) (lf 130304812916909)) (node (lf 119310502125765) (lf 12348489755) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542600) (lf 118759604551736) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 84023517438318590189256710) (lf 783715955829489692) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64324987297813) (lf 774704901304713244) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 135249057988616) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798647) (lf 8707836070477622345764) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572181645) (lf 878301994572759086) (lf 121506572181645) (lf 121506572181645)) (node (lf 105565532782744) (lf 819741998700740638) (lf 105565532782744) (lf 105565532782744)) (node (lf 5973401625) (lf 118756651761676) (lf 5973401625) (lf 5973401625)) (node (lf 3490065) (lf 7674728341350577111096) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824393) (lf 864783491727163408) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 963875879145439284) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 792723704437309462) (lf 1990851) (lf 1990851))) (node (node (lf 10671480967) (lf 94562496643088) (lf 10671480967) (lf 10671480967)) (node (lf 11142328850567594852390) (lf 7084306412609045069848) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311039013001) (lf 828752501791981604) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742765) (lf 118760544075846) (lf 7315742765) (lf 7315742765))) (node (node (lf 6715326495144419672198) (lf 107212853313564) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 900805692213329948) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161584277) (lf 1098975075229401096) (lf 14161584277) (lf 14161584277)) (node (lf 7047159865) (lf 7674728331454972461094) (lf 7047159865) (lf 7047159865))) (node (node (lf 1335331) (lf 123151745187875) (lf 1335331) (lf 1335331)) (node (lf 1564827) (lf 8264916056523206393896) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 1153040261258608652) (lf 778333) (lf 778333)) (node (lf 3522845) (lf 8560181070686570725444) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155659) (lf 3490079) (lf 8560226106682844512324) (lf 155659)) (node (lf 1351843) (lf 864791188510081078) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 864783491727261736) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 11812323342) (lf 778315) (lf 778315))) (node (node (lf 40133315338247) (lf 3490125) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716705222821) (lf 783720896249823248) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940561512599404548) (lf 123151745384500) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 7674674279463350894614) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898509) (lf 105557613084688) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524510351) (lf 774702702281457688) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 17181311131) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 892973) (lf 135253218738246) (lf 892973) (lf 892973))) (node (node (lf 7896026205551422750854) (lf 1008895937198424092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 7379517370382741323804) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443449541) (lf 8707691939896383438856) (lf 16443449541) (lf 16443449541)) (node (lf 1693417238545760312) (lf 1153035864956862502) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 8560226107782356140102) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 1008916274136809507) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 819749693805723692) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 140749300678670) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (node (lf 1400875) (lf 105557411659792) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 1008916274136842312) (lf 14430036103) (lf 14430036103)) (node (lf 16443547813) (lf 17181212708) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944596496403) (lf 734173610880778264) (lf 15944596496403) (lf 15944596496403)) (node (lf 8781505959783715618958) (lf 83567984410648) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 140753058881640) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976937) (lf 130857453863016) (lf 7449976937) (lf 7449976937))) (node (node (lf 101715094462613) (lf 900827138461597726) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558581) (lf 7084306415907579953182) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003847) (lf 8707800026287440527368) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248813248) (lf 1062957276011003972) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 1153040265822011472) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 864774695634010128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 963864884029259820) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 114359142055956) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532857727317475340) (lf 1008916274136809488) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535120437257) (lf 1044920335231418382) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 13960085584) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 107212584878104) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 711654506521411612) (lf 12282388627) (lf 12282388627)) (node (lf 114362766901390) (lf 91268592222216) (lf 114362766901390) (lf 114362766901390)) (node (lf 16309182643) (lf 1153012775078117412) (lf 16309182643) (lf 16309182643))) (node (node (lf 253979) (lf 864785697394393132) (lf 253979) (lf 253979)) (node (lf 4362543129) (lf 783713201681711134) (lf 4362543129) (lf 4362543129)) (node (lf 135804116066455) (lf 1153056753664835592) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 1062968271127281752) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 1153056760107286632) (lf 4764917767)) (node (lf 31338833158153) (lf 756691601501437968) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 900815588086579246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 11812388886) (lf 1925349) (lf 1925349))) (node (node (lf 94568470126730) (lf 10939293748) (lf 94568470126730) (lf 94568470126730)) (node (lf 8707709976289488486564) (lf 6346391613663047041048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 13959913552) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108407095464) (lf 135252279214136) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 100615985504407) (lf 107212853116956) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508519) (lf 7895981168451274506268) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 7674593206973476683784) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 891809494383247398) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414155484147122316) (lf 963877534318641198) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516147) (lf 7896071241543333707806) (lf 516147) (lf 516147)) (node (lf 15101272279) (lf 17181016076) (lf 15101272279) (lf 15101272279)) (node (lf 3162391) (lf 8707800052675719594040) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1153035866970128452) (lf 1204357)) (node (lf 1351717) (lf 100060658950198) (lf 1351717) (lf 1351717)) (node (lf 532541) (lf 7379562412976084877352) (lf 532541) (lf 532541)) (node (lf 614427) (lf 114358739402766) (lf 614427) (lf 614427))) (node (node (lf 40134926016521) (lf 3424599) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160357) (lf 900814488306286608) (lf 128105521160357) (lf 128105521160357)) (node (lf 15369543813) (lf 8265006136212335362102) (lf 15369543813) (lf 15369543813)) (node (lf 7315693605) (lf 1153035863883120662) (lf 7315693605) (lf 7315693605))) (node (node (lf 1225023080250851340) (lf 10939367440) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 131403519221927) (lf 7895981166252251250712) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 1044936279022436408) (lf 1663051) (lf 1663051)) (node (lf 130307833233580) (lf 129756331606096) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 48929945346069) (lf 774708756708950046) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418983) (lf 7379562406379015110684) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832672917) (lf 8560172030501967134728) (lf 14832672917) (lf 14832672917)) (node (lf 208914457788476) (lf 1153049059096592422) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 2483101701) (lf 3408175) (lf 1153035867104346182) (lf 2483101701)) (node (lf 774711505958748292) (lf 117660831105100) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4228309023) (lf 1008900880973856812) (lf 4228309023) (lf 4228309023)) (node (lf 1843421) (lf 1153035863346249742) (lf 1843421) (lf 1843421))) (node (node (lf 900803497552822404) (lf 3309923) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90068884478223274941366282) (lf 123151745187856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 747682759421771784) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 108862791794726) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004497941) (lf 774702703288090648) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 8264961083723387158552) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344827939109294114897932) (lf 792711608869699592) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1657385143260479568) (lf 134156257230956) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 119309428007063) (lf 963857187447791646) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558553) (lf 8264898036627138740254) (lf 35737953558553) (lf 35737953558553)) (node (lf 103366625961301253300994070) (lf 8560262102494514708488) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3219847) (lf 936857585956028486) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 1153051260938453072) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 1008889885857349648) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 175926223028284) (lf 864786790262145070) (lf 175926223028284) (lf 175926223028284)) (node (lf 141302345474257) (lf 134150351650836) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 15944059559941) (lf 3473785) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318390292621) (lf 5829873772398985314328) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333810761) (lf 10403102742) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 15973351534) (lf 1908841) (lf 1908841))) (node (node (lf 30238650327059) (lf 1008913529116033048) (lf 30238650327059) (lf 30238650327059)) (node (lf 64325255864371) (lf 711654508132024348) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 108860778528776) (lf 1712209) (lf 1712209)) (node (lf 7852679221) (lf 972874287541846052) (lf 7852679221) (lf 7852679221))) (node (node (lf 1302683) (lf 94563100811308) (lf 1302683) (lf 1302683)) (node (lf 106115288719513) (lf 864777994169122846) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108004270018969750) (lf 90169349013516) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244301) (lf 140751985311832) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 819741997224149008) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 565315) (lf 8265105211006091182126) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 114359276273686) (lf 1925351) (lf 1925351))) (node (node (lf 17043571204103) (lf 85766403489808) (lf 17043571204103) (lf 17043571204103)) (node (lf 8707709976289488437388) (lf 7084261376612771282968) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013061) (lf 15838961772) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726091) (lf 118760409858116) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985488019) (lf 864776894858919964) (lf 100615985488019) (lf 100615985488019)) (node (lf 93694038668630720082395158) (lf 7084333436405832597532) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728659) (lf 828759097586679816) (lf 1728659) (lf 1728659)) (node (lf 7986913369) (lf 140749300875302) (lf 7986913369) (lf 7986913369))) (node (node (lf 10551960982613777399830) (lf 105557613084724) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11584834534455200006170) (lf 963857187447865374) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123709622509721) (lf 140749300662284) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375385) (lf 8707908139066776682552) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1153040265016705092) (lf 1204359)) (node (lf 29139809902597) (lf 105564055633984) (lf 29139809902597) (lf 29139809902597)) (node (lf 4094009373) (lf 963862685006004264) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 134149948997646) (lf 1810587) (lf 1810587))) (node (node (lf 79791760605864921497911300) (lf 3490139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289417) (lf 95661001654288) (lf 128104984289417) (lf 128104984289417)) (node (lf 12027664485213765386246) (lf 8265105215404137693238) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906709733) (lf 101166076067876) (lf 15906709733) (lf 15906709733))) (node (node (lf 5570207763) (lf 117660831105040) (lf 5570207763) (lf 5570207763)) (node (lf 96218744414351) (lf 7084333434206809341976) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246155) (lf 1044942876092203076) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 17181573200) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 89620801290270) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968320663) (lf 900805692481929244) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854691476) (lf 7674737322161552801800) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17248936127) (lf 1044936280431722552) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 1153040265150922822) (lf 4630618117)) (node (lf 1368103) (lf 1008923970718318659) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 7896026213243641315372) (lf 12953575583) (lf 12953575583)) (node (lf 6510338079) (lf 8707908115977032499214) (lf 6510338079) (lf 6510338079))) (node (node (lf 900812294652502148) (lf 3342703) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11745452171) (lf 963870381587218448) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 10403020812) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 129753513033766) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321931657363) (lf 819744752580083736) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318457409704) (lf 8265006119719660945432) (lf 97318457409704) (lf 97318457409704)) (node (lf 16040730823) (lf 81372987424776) (lf 16040730823) (lf 16040730823)) (node (lf 202317388120144) (lf 135255903092846) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 119309428007049) (lf 783718705078321192) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655833) (lf 7084324430306089467934) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 8707908112678497615880) (lf 119311441748167) (lf 119311441748167)) (node (lf 3350935) (lf 1098987172541661254) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 8781713147352444665944) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 783712100156669968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744825) (lf 7084369475098456277038) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589652184) (lf 7674674278363839266836) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 42334217707533) (lf 3375485) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390243469) (lf 702645108243398680) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485877828) (lf 11141341222) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 860201) (lf 107764488110136) (lf 860201) (lf 860201))) (node (node (lf 47832447049751) (lf 756694358065217564) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638464533) (lf 7895963154052764991516) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 129751499767816) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443654372) (lf 8560118002699601379364) (lf 16443654372) (lf 16443654372))) (node (node (lf 10478164998020038606868) (lf 1008900880973979692) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105565532897432) (lf 1008893184392462366) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332287348761) (lf 107761535320076) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375377) (lf 140753461706862) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 963857187447488528) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 1008906378532012084) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 130851950936086) (lf 1990891) (lf 1990891))) (node (node (lf 9961448974183116652550) (lf 107212987154448) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61027123585063) (lf 8264852997332330070040) (lf 61027123585063) (lf 61027123585063)) (node (lf 119310502109321) (lf 16510050422) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 135253084520516) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532423) (lf 900827138327379996) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407757334) (lf 8264925057125391384604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443449555) (lf 972874285662797832) (lf 16443449555) (lf 16443449555)) (node (lf 7852597337) (lf 8707691956389057855526) (lf 7852597337) (lf 7852597337))) (node (node (lf 87421510402190) (lf 13086851124) (lf 87421510402190) (lf 87421510402190)) (node (lf 1548443) (lf 7084324435803647606824) (lf 1548443) (lf 1548443)) (node (lf 14564270233) (lf 9002947933666353479692) (lf 14564270233) (lf 14564270233)) (node (lf 3440925) (lf 1153055657374416952) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335435) (lf 3326247) (lf 1153052359644790852) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 1008911876090257472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559197) (lf 7084333445201925619756) (lf 12953559197) (lf 12953559197)) (node (lf 120960373571738) (lf 828759097989333006) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 92919001325703) (lf 3408225) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560081976655523119240) (lf 95662612267024) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14430052551) (lf 963875879145537600) (lf 14430052551) (lf 14430052551)) (node (lf 16443613413) (lf 127554355527716) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 123158389325840) (lf 12013723795) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 8264925054926368129048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 140751985139800) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958123) (lf 134154915053656) (lf 1958123) (lf 1958123))) (node (node (lf 10330428896601853558792) (lf 864780749256523806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076626847213796245654) (lf 1008892084881031196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 9002902895471056437256) (lf 1761367) (lf 1761367)) (node (lf 17181884606) (lf 140749837828152) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 1153055658313941062) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 774702701744422928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564855) (lf 7896071249239915102252) (lf 1564855) (lf 1564855)) (node (lf 12986944728738600517712) (lf 1153003977911222292) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 963875879145439248) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964745) (lf 1044920335097200652) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 17181229094) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537345173) (lf 878307490654584856) (lf 10537345173) (lf 10537345173)) (node (lf 1466419) (lf 8265105198911463276568) (lf 1466419) (lf 1466419)) (node (lf 13624729743) (lf 7674521149379438624776) (lf 13624729743) (lf 13624729743)) (node (lf 16577896691) (lf 17181884534) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822186296669536392) (lf 92369916100648) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638497305) (lf 8264916051025648255006) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804250415255) (lf 1153051256106614792) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 1062963873080770640) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 8781713156148537688168) (lf 1543626759)) (node (lf 57727112241189) (lf 900805692213133328) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197728433) (lf 7379562416274619760686) (lf 141300197728433) (lf 141300197728433)) (node (lf 827427) (lf 8707908119275567382548) (lf 827427) (lf 827427))) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 702645109854011416) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147973) (lf 12349300792) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542568) (lf 127555697705016) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 84023517546404981246148614) (lf 783712101566103580) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 6715389547731715719196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 17180983304) (lf 5436416017) (lf 5436416017)) (node (lf 7986667575) (lf 1153040262869221412) (lf 7986667575) (lf 7986667575))) (node (node (lf 846763051944411276) (lf 864786796906020910) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516157) (lf 7896026205547059920926) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 127552744914956) (lf 6510288969) (lf 6510288969)) (node (lf 3522833) (lf 1153029269094957112) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289447) (lf 900812289282998288) (lf 128104984289447) (lf 128104984289447)) (node (lf 1613893) (lf 1008911876090232884) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 936845489583292438) (lf 1990819) (lf 1990819))) (node (node (lf 11745222791) (lf 95668450738192) (lf 11745222791) (lf 11745222791)) (node (lf 11142328842320922066958) (lf 7379454317788934766616) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035209) (lf 1044925283906158628) (lf 128107132035209) (lf 128107132035209)) (node (lf 893029) (lf 127556637229126) (lf 893029) (lf 893029))) (node (node (lf 7895918115861830975622) (lf 963859940924637212) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669491) (lf 85767007666204) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443400341) (lf 1107982274484158472) (lf 16443400341) (lf 16443400341)) (node (lf 1693418338862825560) (lf 1153029267886997542) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 303139) (lf 123156241842228) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 783718697629237288) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 82472901722126) (lf 761939) (lf 761939)) (node (lf 3359007) (lf 8707755023276515573828) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 8707800059272789360708) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 878307492667850806) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 92364077432872) (lf 4362575925) (lf 4362575925)) (node (lf 778267) (lf 101164599672846) (lf 778267) (lf 778267))) (node (node (lf 13745036271621) (lf 3539277) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318121808009) (lf 94561490010128) (lf 97318121808009) (lf 97318121808009)) (node (lf 15369576645) (lf 1008923970718318644) (lf 15369576645) (lf 15369576645)) (node (lf 7047258149) (lf 7674728322658879438870) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898505) (lf 107215269134352) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403519221931) (lf 6715389545532692463640) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262138234951729288) (lf 882806692436803640) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315497005) (lf 17181491270) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 1008892084880957468) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 819740899189112860) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564237461) (lf 1153022668803866632) (lf 14564237461) (lf 14564237461)) (node (lf 208914994790492) (lf 8707836071577133973542) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1089541) (lf 3457325) (lf 8707800060372300988486) (lf 1089541)) (node (lf 95119098552453) (lf 1008916274136809539) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 864785690750517292) (lf 4362592303) (lf 4362592303)) (node (lf 761933) (lf 1153022669206519822) (lf 761933) (lf 761933))) (node (node (lf 110512261111941) (lf 3539297) (lf 110512261111941) (lf 110512261111941)) (node (lf 3154485291) (lf 109955995041808) (lf 3154485291) (lf 3154485291)) (node (lf 15503777927) (lf 1008923970718318668) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 11812519974) (lf 15369543845) (lf 15369543845))) (node (node (lf 29138736029715) (lf 711652308504789016) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959233624260750) (lf 1008889885857579032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 76974940848136) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976913) (lf 134155988795496) (lf 7449976913) (lf 7449976913))) (node (node (lf 119307280507029) (lf 89620801486878) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772813353) (lf 7379454321087469649950) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426781003799) (lf 9002947931467330224136) (lf 65426781003799) (lf 65426781003799)) (node (lf 3162371) (lf 1098986073030033476) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 8707908152260916215888) (lf 11074117765)) (node (lf 100617059377319) (lf 900803493189845008) (lf 100617059377319) (lf 100617059377319)) (node (lf 1441187619047702584) (lf 1008900880974053420) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 118757188632596) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856059404) (lf 117653516156944) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333745221) (lf 9932333076) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 14496956504) (lf 16577781959) (lf 16577781959))) (node (node (lf 30238650343447) (lf 963853888912908312) (lf 30238650343447) (lf 30238650343447)) (node (lf 16308953267) (lf 6715326497336932417564) (lf 16308953267) (lf 16308953267)) (node (lf 130855844003982) (lf 11812274184) (lf 130855844003982) (lf 130855844003982)) (node (lf 2007157) (lf 828759099465728036) (lf 2007157) (lf 2007157))) (node (node (lf 221203) (lf 864785690951942188) (lf 221203) (lf 221203)) (node (lf 3825541145) (lf 7895990176750040891422) (lf 3825541145) (lf 3825541145)) (node (lf 1108004270019068102) (lf 78074720927756) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293449) (lf 1071975470382039128) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 1153052362329145452) (lf 4765048839)) (node (lf 57728185999397) (lf 774706000279355408) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231151792) (lf 8265042160611307880494) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990885) (lf 101165136543766) (lf 1990885) (lf 1990885))) (node (node (lf 94568470126724) (lf 89620398407696) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707655931444491223180) (lf 6420178589958019465240) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906183) (lf 14496235547) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 17181376568) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171548823) (lf 819744752848519196) (lf 118208171548823) (lf 118208171548823)) (node (lf 30239992635415) (lf 8264916049926136627228) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151123) (lf 8707610875103090622472) (lf 5839151123) (lf 5839151123)) (node (lf 16577650871) (lf 936845490657034278) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 1008901984982138926) (lf 1302559) (lf 1302559)) (node (lf 516139) (lf 900806791993557022) (lf 516139) (lf 516139)) (node (lf 14564384969) (lf 891809492638416908) (lf 14564384969) (lf 14564384969)) (node (lf 3211543) (lf 9002947957855609290808) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 8560262135479863541828) (lf 1335429)) (node (lf 29140078370853) (lf 1008906383028650038) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074925) (lf 864783492532666408) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287955020955674) (lf 118756785979406) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 40134926082057) (lf 3211609) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 94563100622864) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026930679425286276) (lf 900819986133090358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 1153040261929697302) (lf 7852564549) (lf 7852564549))) (node (node (lf 1225023080250851336) (lf 5100822544) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105015240155279) (lf 8264916047727113371672) (lf 105015240155279) (lf 105015240155279)) (node (lf 12175328511995280900106) (lf 1071957876786708536) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906717868) (lf 130855843250256) (lf 15906717868) (lf 15906717868))) (node (node (lf 31337759301641) (lf 774706001822973982) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968418967) (lf 864776895462899740) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443285653) (lf 8707745983091911983112) (lf 16443285653) (lf 16443285653)) (node (lf 1711431637323710524) (lf 1153051258119880742) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4630585349) (lf 3440943) (lf 8560262136579375169606) (lf 4630585349)) (node (lf 1026915284316102818) (lf 123156241842252) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4228243487) (lf 7084369473998944649260) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 8707836058382994440206) (lf 15101304989) (lf 15101304989))) (node (node (lf 900812293645844612) (lf 3342691) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11745468587) (lf 864791188308672528) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 828747552714588168) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 114360350015526) (lf 7449927751) (lf 7449927751))) (node (node (lf 29139004465157) (lf 878297595049787416) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751766697) (lf 7379562404179991855128) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027415751) (lf 8707502788712033533960) (lf 14027415751) (lf 14027415751)) (node (lf 202317522370664) (lf 135255768875116) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 101715094446217) (lf 963877533244899358) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543159) (lf 6420241643651337650206) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 8707836055084459556872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 972886382975057990) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 1153056758496673872) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 711654505045000208) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 175926223028280) (lf 95662612316206) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345441489) (lf 135249863294996) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 24740152582149) (lf 3539321) (lf 24740152582149) (lf 24740152582149)) (node (lf 130304007577771) (lf 6198808653873847435288) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933703852041) (lf 738675561106538518) (lf 48933703852041) (lf 48933703852041)) (node (lf 860263) (lf 16376004724) (lf 860263) (lf 860263))) (node (node (lf 47830836371475) (lf 734173611149213724) (lf 47830836371475) (lf 47830836371475)) (node (lf 29140480991253) (lf 7895918118056491204636) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 114358336749576) (lf 53331750395977) (lf 53331750395977)) (node (lf 958565) (lf 1044931881579905060) (lf 958565) (lf 958565))) (node (node (lf 1269907) (lf 963864889196724268) (lf 1269907) (lf 1269907)) (node (lf 101717107875993) (lf 900806791724957726) (lf 101717107875993) (lf 101717107875993)) (node (lf 1108003719927611542) (lf 91268860657676) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162383) (lf 140753059053672) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 13355786375) (lf 13355786375)) (node (lf 10920940896786378424328) (lf 864777994168942608) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 581699) (lf 864791188308672564) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 118757322850326) (lf 1990887) (lf 1990887))) (node (node (lf 25839664226311) (lf 107212852920336) (lf 25839664226311) (lf 25839664226311)) (node (lf 1433647) (lf 7379409281792660979736) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 15973179502) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 127556503011396) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171532435) (lf 878307490923020316) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 7379481341585722294300) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 882802293115224072) (lf 16309215443) (lf 16309215443)) (node (lf 7986913337) (lf 7231952430489609371686) (lf 7986913337) (lf 7986913337))) (node (node (lf 10551960982613777399822) (lf 5100699683) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564861) (lf 1008893184392658974) (lf 1564861) (lf 1564861)) (node (lf 119311441666201) (lf 7674674273965792755724) (lf 119311441666201) (lf 119311441666201)) (node (lf 3424537) (lf 1153049060304551992) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 8707908145663846449220) (lf 1335431)) (node (lf 55528894308389) (lf 105558217089088) (lf 55528894308389) (lf 55528894308389)) (node (lf 499757) (lf 1008898681950797864) (lf 499757) (lf 499757)) (node (lf 1728715) (lf 135249460641806) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869319544422404) (lf 3539291) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160329) (lf 819750793317302288) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736542807803314182) (lf 900825483691229248) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443580645) (lf 108862657576996) (lf 16443580645) (lf 16443580645))) (node (node (lf 10134659219) (lf 123151745048592) (lf 10134659219) (lf 10134659219)) (node (lf 131403384971431) (lf 7379481339386699038744) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921869) (lf 1098986071620747332) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960495) (lf 127557845188696) (lf 7449960495) (lf 7449960495))) (node (node (lf 48929945329673) (lf 86865915314206) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 7896107269240841109532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070428668052) (lf 7969885227341442498568) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577847487) (lf 1062950678941237304) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 8707908146763358076998) (lf 2483200005)) (node (lf 30239724216359) (lf 702645106632753168) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581247) (lf 8264961094718503436332) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 1153051256509267982) (lf 6376054815) (lf 6376054815))) (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 1008906378532012048) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 828747552983023628) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 130853024677926) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268876947) (lf 819738699561877528) (lf 10268876947) (lf 10268876947)) (node (lf 105564995961004) (lf 8265042148516679974936) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027382927) (lf 8707529810309797806088) (lf 14027382927) (lf 14027382927)) (node (lf 7852679219) (lf 17181818990) (lf 7852679219) (lf 7852679219))) (node (node (lf 828746454143238280) (lf 92369915904040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953542185) (lf 7379472335485979164702) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415315) (lf 1153049057083326472) (lf 135804250415315) (lf 135804250415315)) (node (lf 3416479) (lf 1107994371796418630) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 1153052360986968152) (lf 1543577607)) (node (lf 1384489) (lf 85765396856848) (lf 1384489) (lf 1384489)) (node (lf 141300197744817) (lf 7379517380278345973806) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589652176) (lf 9002893894868871446548) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 6715317487938654404632) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527527676485877768) (lf 1441819) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 108863999754296) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 47832446984199) (lf 774708756574732316) (lf 47832446984199) (lf 47832446984199)) (node (lf 64325255864357) (lf 8264898035527627112476) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 130851011411976) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 1153022670682914852) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606860) (lf 95668450787374) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717040758936) (lf 7084369466302363254814) (lf 101717040758936) (lf 101717040758936)) (node (lf 5973401673) (lf 108861046964236) (lf 5973401673) (lf 5973401673)) (node (lf 3408145) (lf 140753864360052) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3408201) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 1008893184392282128) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 900825483422728244) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 135249997512726) (lf 1925315) (lf 1925315))) (node (node (lf 10671480971) (lf 92369915805712) (lf 10671480971) (lf 10671480971)) (node (lf 61026049777679) (lf 6420223625954293252120) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 2097307) (lf 128106595131529) (lf 128106595131529)) (node (lf 893035) (lf 17181474884) (lf 893035) (lf 893035))) (node (node (lf 118209782210711) (lf 89620667269148) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730988573316399126) (lf 819740897712701468) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564352149) (lf 1062946278210371592) (lf 14564352149) (lf 14564352149)) (node (lf 7852597305) (lf 9002839861568947552294) (lf 7852597305) (lf 7852597305))) (node (node (lf 104464276209814) (lf 117658683621428) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564851) (lf 774711499985092648) (lf 1564851) (lf 1564851)) (node (lf 123709622395033) (lf 1153035863212032012) (lf 123709622395033) (lf 123709622395033)) (node (lf 3473693) (lf 7674737355146901635140) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597579) (lf 3457321) (lf 1153055658179723332) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 109956263641155) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12684992669) (lf 783720898263105580) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 972874286065451022) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370119) (lf 3440993) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118005452542083208) (lf 963865983540641808) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490512007) (lf 1008911876090331200) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 130852890460196) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161207443) (lf 734172511369134104) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 819738698689445912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 1071984265065775208) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958119) (lf 135254426697816) (lf 1958119) (lf 1958119))) (node (node (lf 10330573028832560988180) (lf 864777994370547742) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651826838) (lf 8265105201110486532124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 1153030365385375752) (lf 65426915254343) (lf 65426915254343)) (node (lf 17181819070) (lf 891820490170613828) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 1153056757825585222) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 783709901133381648) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819226783) (lf 8265006130714777223212) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 90169885884436) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624254603) (lf 3539313) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 1008911876090232848) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 10403037198) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 12349472824) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268876933) (lf 900803493190197272) (lf 10268876933) (lf 10268876933)) (node (lf 3691421747) (lf 6198817663272125448220) (lf 3691421747) (lf 3691421747)) (node (lf 16040681615) (lf 8707538817509052563464) (lf 16040681615) (lf 16040681615)) (node (lf 16443662515) (lf 792724804888477732) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850667656) (lf 783720904101576748) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825639465) (lf 783713200071098398) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 9003083039456151584776) (lf 135804116164807) (lf 135804116164807)) (node (lf 3547567) (lf 1098992670099800144) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 9003074085033454960744) (lf 2617368583)) (node (lf 31338833174537) (lf 85767007469584) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197695665) (lf 864786791067549742) (lf 141300197695665) (lf 141300197695665)) (node (lf 843843) (lf 1153049057888632852) (lf 843843) (lf 843843))) (node (node (lf 774704907278172292) (lf 3506557) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812884133) (lf 7895909108658213191704) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 13153894427) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 129754720993336) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87421443301523) (lf 85765396914204) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593337364) (lf 7084324429206577840156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223377) (lf 8707601867903835865096) (lf 6510223377) (lf 6510223377)) (node (lf 16577880279) (lf 8707908128071660404772) (lf 16577880279) (lf 16577880279))) (node (node (lf 990878240020267148) (lf 900827139535339566) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499763) (lf 8264961087021922041886) (lf 499763) (lf 499763)) (node (lf 6510288921) (lf 129751768203276) (lf 6510288921) (lf 6510288921)) (node (lf 3195157) (lf 7674737348549831868472) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 92364077334544) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953832472922519257092) (lf 109956263641140) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8929278100447367282850) (lf 972874286602321942) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745353871) (lf 10939170832) (lf 11745353871) (lf 11745353871)) (node (lf 11142328850567594852366) (lf 756688305382555672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107668906121) (lf 828753601303609382) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693645) (lf 129755660517446) (lf 7315693645) (lf 7315693645))) (node (node (lf 7896026205551489900690) (lf 963856087936163868) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015777091751) (lf 963856087936040988) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832836805) (lf 140749300629512) (lf 14832836805) (lf 14832836805)) (node (lf 1693418338862825528) (lf 7674737338654227218470) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 319523) (lf 123151745310772) (lf 319523) (lf 319523)) (node (lf 1466523) (lf 7084333443002902364200) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 1153003977508569102) (lf 761931) (lf 761931)) (node (lf 3408159) (lf 9002902928456405270596) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1106053) (lf 3178789) (lf 9002947964452679057476) (lf 1106053)) (node (lf 1400995) (lf 900827140072210486) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 1008898681950601256) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 107761669537806) (lf 680011) (lf 680011))) (node (node (lf 22541666230281) (lf 3359063) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289445) (lf 819749693805658128) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490495621) (lf 7379562420672666271798) (lf 13490495621) (lf 13490495621)) (node (lf 7852630117) (lf 1153030366324899862) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361882121) (lf 109955995164688) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015240155303) (lf 7084324427007554584600) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443769480) (lf 936849887965347896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315497005) (lf 118761215164496) (lf 7315497005) (lf 7315497005))) (node (node (lf 13745439023113) (lf 1008913529384468508) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 7896026204447548293148) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443449493) (lf 7674728314962298044424) (lf 16443449493) (lf 16443449493)) (node (lf 208914994790460) (lf 1153040263003439142) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 872488965) (lf 3522861) (lf 9002947965552190685254) (lf 872488965)) (node (lf 125905692598437) (lf 117658683621452) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 94563100688428) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 9002893891570336563214) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261243017) (lf 3162467) (lf 110512261243017) (lf 110512261243017)) (node (lf 3020251147) (lf 5100699664) (lf 3020251147) (lf 3020251147)) (node (lf 8486466154191170060422) (lf 10402988040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 101166210285606) (lf 7449944167) (lf 7449944167))) (node (node (lf 29139004465171) (lf 878288798956634136) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318524526761) (lf 7084369463003828371480) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827939109294114947084) (lf 792710509358055432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944145) (lf 135255500439656) (lf 7449944145) (lf 7449944145))) (node (node (lf 101715094462601) (lf 86866519416862) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813337) (lf 756691603917439006) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426780905495) (lf 9076734907762302648328) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 1107993272284790852) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 8781713142954398154832) (lf 13221601413)) (node (lf 100616656707719) (lf 83567984181264) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702584) (lf 8265105209906579554348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709890961617) (lf 127553281785876) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 15944059559947) (lf 3424633) (lf 15944059559947) (lf 15944059559947)) (node (lf 11068532865973856010252) (lf 123151745384464) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933166948361) (lf 10403086356) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 15570698344) (lf 16577781927) (lf 16577781927))) (node (node (lf 47830836387863) (lf 963877532842246168) (lf 47830836387863) (lf 47830836387863)) (node (lf 1089971177395601554) (lf 7084261378811794538524) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 130855843971214) (lf 101164197019656) (lf 130855843971214) (lf 130855843971214)) (node (lf 958579) (lf 882802294994272292) (lf 958579) (lf 958579))) (node (node (lf 221195) (lf 900814494413422636) (lf 221195) (lf 221195)) (node (lf 94298575369917379513745432) (lf 8264925058224903012382) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 972895731106496662) (lf 81373255860236) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326217) (lf 1098997068146311256) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 1153055660864077932) (lf 9597689991)) (node (lf 57727112224777) (lf 783713199668314128) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231119024) (lf 963865983540887598) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876163) (lf 107762206408726) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 83567380201488) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486540) (lf 711652307498156056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125705) (lf 14496784472) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960491) (lf 108864805060676) (lf 7449960491) (lf 7449960491))) (node (node (lf 118207768879239) (lf 819740898585133084) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633258023) (lf 783712100559470620) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761491) (lf 9002758780282980319240) (lf 1761491) (lf 1761491)) (node (lf 1112522164304265398) (lf 972874287676063782) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551816850382935736334) (lf 100066497314868) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516123) (lf 7896107270340352737310) (lf 516123) (lf 516123)) (node (lf 14564384921) (lf 936845488912203788) (lf 14564384921) (lf 14564384921)) (node (lf 3277079) (lf 9076734934150581715000) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 8707836088069808390212) (lf 1597573)) (node (lf 24741763391493) (lf 1008906378532118582) (lf 24741763391493) (lf 24741763391493)) (node (lf 4094074909) (lf 7896071247040891846696) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 127552879132686) (lf 1810643) (lf 1810643))) (node (node (lf 79790579942186610048679940) (lf 3359067) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222793) (lf 963864884028997648) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630279) (lf 8265042165009354391606) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 91270471270436) (lf 7852564517) (lf 7852564517))) (node (node (lf 1225023080250834952) (lf 13086851088) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 131404458762415) (lf 783709901536215064) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925323) (lf 936856485035114564) (lf 1925323) (lf 1925323)) (node (lf 130307833233580) (lf 134154378182736) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 48929945346057) (lf 878297595452440606) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642742935) (lf 7896071240443822080028) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269854691524) (lf 9002893888271801679880) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17249001711) (lf 936849889374634040) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 8707836089169320017990) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 123151745384515) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 7379517379178834346028) (lf 12953575607) (lf 12953575607)) (node (lf 1810589) (lf 9002983963562884136974) (lf 1810589) (lf 1810589))) (node (node (lf 7379454317793297612932) (lf 3244399) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 900819985864507408) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 1044920334828765192) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 118758396592166) (lf 7449927719) (lf 7449927719))) (node (node (lf 10182728842672787832836) (lf 89620398637080) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 864788446912544936) (lf 864774696439644184) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16040730827) (lf 9002650693891923230728) (lf 16040730827) (lf 16040730827)) (node (lf 202317522370640) (lf 17181802604) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 119307280490633) (lf 1008893184392585246) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772715033) (lf 774706000816341022) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511405016791359471638) (lf 9002983960264349253640) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260675) (lf 1062958375522631750) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 8707908156658962727000) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 756690501989793808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 175926223011896) (lf 963865983540690990) (lf 175926223011896) (lf 175926223011896)) (node (lf 1153045214430691536) (lf 17181081620) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 6346382606463792283672) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 1044920335768289302) (lf 57729796874249) (lf 57729796874249)) (node (lf 860261) (lf 16510222454) (lf 860261) (lf 860261))) (node (node (lf 47832446984211) (lf 711654507528044572) (lf 47832446984211) (lf 47832446984211)) (node (lf 64324987412517) (lf 8264852999531353325596) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 118756383326216) (lf 5436448841) (lf 5436448841)) (node (lf 958517) (lf 1062946280089419812) (lf 958517) (lf 958517))) (node (node (lf 1269899) (lf 963864884029186092) (lf 1269899) (lf 1269899)) (node (lf 106115288604825) (lf 86866519293982) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777753) (lf 11812306956) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 1099008063262589036) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824421) (lf 900806791724777488) (lf 97318121824421) (lf 97318121824421)) (node (lf 614467) (lf 100060658843700) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 127553416003606) (lf 1892547) (lf 1892547))) (node (node (lf 25840603766799) (lf 89620801110032) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841409253391) (lf 711652309108768792) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 16375832692) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 129755526299716) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782145171) (lf 900809546141335580) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 783712102170083356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 891809492369981448) (lf 14430134419) (lf 14430134419)) (node (lf 7986815065) (lf 7674674288259443916838) (lf 7986815065) (lf 7986815065))) (node (node (lf 86441664369572064459407374) (lf 10939367476) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 8265105202209998159902) (lf 1548467) (lf 1548467)) (node (lf 15101272265) (lf 8707691942095406694412) (lf 15101272265) (lf 15101272265)) (node (lf 3375389) (lf 1153051259327840312) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 1153049061109858372) (lf 1597575)) (node (lf 29140078338053) (lf 963875879145439267) (lf 29140078338053) (lf 29140078338053)) (node (lf 499741) (lf 8265105207707556298792) (lf 499741) (lf 499741)) (node (lf 1728667) (lf 17181032462) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869320014209030) (lf 3318163) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 6789194545579406164104) (lf 864786790262095888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217821732469624815622) (lf 7896107289032050409536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 114360215797796) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013707411) (lf 123156241842192) (lf 12013707411) (lf 12013707411)) (node (lf 131403384971407) (lf 783709903146827800) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710789) (lf 1044943975603830854) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927727) (lf 129756868477016) (lf 7449927727) (lf 7449927727))) (node (node (lf 48932092846101) (lf 819744752982736926) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651925158) (lf 8265042150715703230492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269451923604) (lf 8560181037701221892104) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17181884654) (lf 1071957878195994680) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 1153049061244076102) (lf 4630683653)) (node (lf 30239724199943) (lf 711652306021711888) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292335) (lf 7379562415175108132908) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1153056754067488782) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 900825483422728208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 882790748511567884) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 134151559610406) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537312403) (lf 864780748853870616) (lf 10537312403) (lf 10537312403)) (node (lf 105564995961000) (lf 963853888912982040) (lf 105564995961000) (lf 105564995961000)) (node (lf 16040730767) (lf 1153002877594271752) (lf 16040730767) (lf 16040730767)) (node (lf 7718199347) (lf 135256305746036) (lf 7718199347) (lf 7718199347))) (node (node (lf 972861642219094152) (lf 819747502097350696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542169) (lf 774706002426953758) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415303) (lf 8781713103371979554824) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 140750777352262) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 1153055659521900632) (lf 2617319431)) (node (lf 31338833174565) (lf 819740897712504848) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115557171377) (lf 7896026214343152943150) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589619408) (lf 8707800032884510294036) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 7084252369413516525592) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 1441947) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 114361557975096) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 84022336846697872777953286) (lf 878296495806578716) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 64325255864341) (lf 6420241642551826022428) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 134149546344456) (lf 6510223433) (lf 6510223433)) (node (lf 7986896951) (lf 1153029267752779812) (lf 7986896951) (lf 7986896951))) (node (node (lf 103914386137229) (lf 819750800632234030) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845495894168) (lf 7379517371482252951582) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 48934106505241) (lf 114358605185036) (lf 48934106505241) (lf 48934106505241)) (node (lf 3457297) (lf 140753998577782) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 13355901063) (lf 13355901063)) (node (lf 101716705222823) (lf 92362466721808) (lf 101716705222823) (lf 101716705222823)) (node (lf 1663171) (lf 105558217064500) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 17181098006) (lf 1925283) (lf 1925283))) (node (node (lf 11745222795) (lf 94568939094032) (lf 11745222795) (lf 11745222795)) (node (lf 11142112669538808283150) (lf 756688303771942936) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668971721) (lf 747687708499165220) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742797) (lf 114362497499206) (lf 7315742797) (lf 7315742797))) (node (node (lf 118209782145159) (lf 85767007789084) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957927) (lf 864776894657495068) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443400389) (lf 1071953477465128968) (lf 16443400389) (lf 16443400389)) (node (lf 7852466233) (lf 1153022670817132582) (lf 7852466233) (lf 7852466233))) (node (node (lf 104464276209806) (lf 117653516083252) (lf 104464276209806) (lf 104464276209806)) (node (lf 1564843) (lf 7895981175048344272936) (lf 1564843) (lf 1564843)) (node (lf 1008925627905540248) (lf 8707836057283482812428) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3490077) (lf 7969885260326791331908) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335443) (lf 3309867) (lf 1153056757691367492) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 109964249628744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565801250972) (lf 7895990184446622285868) (lf 105565801250972) (lf 105565801250972)) (node (lf 6510321741) (lf 1062946278613024782) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261111943) (lf 3473761) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034123400) (lf 1008901980485435408) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 118210990497927) (lf 8265105220901695832128) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 134151425392676) (lf 15906676901) (lf 15906676901))) (node (node (lf 7748434236364146507923) (lf 702645109250031640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 864774695634239512) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 1099005862830047336) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 17181638744) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573028832560988168) (lf 878307491057238046) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653868811560468630) (lf 6346436652957855711262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 7969930263337716285448) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510730430) (lf 936856486444400708) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 11074084997) (lf 3522871) (lf 8560262142076933308496) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 83566373568528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564847) (lf 900814488574951468) (lf 1564847) (lf 1564847)) (node (lf 1585320401457348696) (lf 11812372500) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476787339) (lf 3424627) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 109956263641104) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852101) (lf 738675560569667598) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 13154779204) (lf 16577847527) (lf 16577847527))) (node (node (lf 10537312389) (lf 89620398833688) (lf 10537312389) (lf 10537312389)) (node (lf 7717953587) (lf 6346391615862070296604) (lf 7717953587) (lf 7717953587)) (node (lf 16040648847) (lf 1153003977105915912) (lf 16040648847) (lf 16040648847)) (node (lf 16577880275) (lf 6789149506826970382372) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878684850651272) (lf 94568939159596) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3825639449) (lf 7084333437505344225310) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 1153052355618258952) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 1107999869354557520) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 1153051262549065832) (lf 4764852231)) (node (lf 57728185999399) (lf 963856087935844368) (lf 57728185999399) (lf 57728185999399)) (node (lf 869299194305118384) (lf 7896071250339426730030) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106994141370981130044981282) (lf 1153051256911921172) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 85771370446980) (lf 3539325) (lf 85771370446980) (lf 85771370446980)) (node (lf 130303739076749) (lf 8264843990133075312664) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013063) (lf 13154607172) (lf 119311039013063) (lf 119311039013063)) (node (lf 1049465172316979368) (lf 130854232637496) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615582834835) (lf 89620667072540) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 7379472334386467536924) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 1153011673687425032) (lf 15101206729) (lf 15101206729)) (node (lf 16577880247) (lf 1153049058962374692) (lf 16577880247) (lf 16577880247))) (node (node (lf 990895282651873428) (lf 95668450983982) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499755) (lf 7379562407478526738462) (lf 499755) (lf 499755)) (node (lf 5973286937) (lf 134149814779916) (lf 5973286937) (lf 5973286937)) (node (lf 3277077) (lf 1153030368606601272) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271623) (lf 3391821) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160359) (lf 963862685005709328) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681079912863791333380) (lf 1008916274136809524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 140749300744214) (lf 1876069) (lf 1876069))) (node (node (lf 783713206178758790) (lf 100066497314832) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11142328850567594819598) (lf 8264898033328603856920) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262142083443769540) (lf 1044926383417786406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693613) (lf 130855172161606) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026202252887867526) (lf 963877533110681628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 1008892084880834588) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443482329) (lf 7674674271766769500168) (lf 16443482329) (lf 16443482329)) (node (lf 1693418338862694456) (lf 1153030367398641702) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 352291) (lf 123158389325876) (lf 352291) (lf 352291)) (node (lf 1400987) (lf 8264925063722461151272) (lf 1400987) (lf 1400987)) (node (lf 761883) (lf 90169483231246) (lf 761883) (lf 761883)) (node (lf 3440927) (lf 1153030369411907652) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p32189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb148e3c8db104b22ec41251c58a8e150406080fea387237c853882790b6209a8e0c2a505f946fe31781dc8af315e430d51bd817203728ddc73b0ea546e639d86a10ea546de07a8022a36b0e041bd8400a36710dc1ca51b1822a05ea0f0c1c903c146be34e90e0843f07ec01882bf043d078631781e0a35b02e407f51ab817203828d4d0c108021d041a350b1839642c430d51a7826e46628d2c20504a71b1c129452b886214aa8d1c651234318442a0519f8c5619428cec3f107ee466e196846490970fac42d884a907b232441e51998c5e113a8cbc2e305d60abc06f41f7887a07da8cac1c903c1464e05c80dea323081c1578022a2ef01648bb518f879e05028c6c3630481462e3e087a78f4e21a424a5189802a19f28c3c6b5092b11b424a518588da019424b5183840a1b0c33e518190221f028bfc067229d45f614482e0901320248bdc8d10f8545e62b8861aa2ef11b424a809322eb21a446787c0a2e70ab418d51718e4203fc2a1516f8c6e1e8a8b6c69b0e1145ae35b86daa2d307ec8758222a2cf17bc3d148d5884a111a3dac8d50f6a226c31f516591b2231e3bf87b78f6e231a23fc46b08fd12462368490a2c7233c43451619d223b1c12d8ea4a2bf07ec10f515d80d202aa2b9c5730c35456e2088786a2b301e42a1515799e6339c3b78ce8a2ab11ac34184c108fd454e1668400a2a30d4c34280350441453e15680bf01fd0396220879c81c7038c00480e4a29b154c08550938872424a8a1d1430c7d452e3b2879aa293070c215814503d544ae212912aa28f1054383878aa28b19048a1c44b2283228445188568bfb072c0fa452b855a0ca419045258a4a17f4295513f8c4a1c04842513d8f4244ee21a879ca25b18d40e1814703d21bc62d6888b0ffd11a6287871b0f3a0fdc3784467840600fc3518289046102ce23483ed08cd02c6059800701611eae29a85c68f5300143d587a8a25302f407051278652431a3f6c8c90fd93aae21f879e810308141c1827f04a1014602a805700b2014c02880811c1239a47608eab061208148998efb224e1b1c78187711daa09dc1c1824aa24f44cc77d8205225a094c76a83930ee23c0a041c685043d0206083805500a6020473585351bf50206083805700a601440408ec31c163ab418486c9226643ec8968f0907263b5c3b88f108103041c040807f0106015c02c805300a243fc89386c9101e44b48948535226644ec70751298d9244b44078309225244ee70687791c0944b6102913a901f11d44075129840a1b241848e0f09c209ec894912ca27709dc1c18250a25344a412851398ace172289bc5b7094d44d62bb85890c3544ce10286bd04f6093a898c6950db544be1c38766a25b11d427086bb094d44ae205844aa25305a457d484191622102893c5351c0144962b3861a8fbb23443ee45bf8a5a16fc30d51238d4a01342464865912e2192877c8d11011203e2dc84df094d1ece3d9880e8fc31ecc3f040c3839e030a3fdd0ef0ff5448611280228f7b201432087bd1149443e88787faa23f094c36186c70f3d44763638250a23708141295119823605e288bc11502f141e63169078a22b0ab41938320a2271c8407e8320a22310740ef510f91c22262886c13f026e008a885c135027a008a884c6730ea5441e156832083bf18bc0ef51058a6e14fc77b5103a1e21902880c419065a117a87fcec31c0614d476041f7839603f40fb50fd8e421e7287dc2050d92094a3e5c8c10f9543b60e490eca1f304c443187df91621f7a87bc8d110bd43d63648250910f238444350f38fe2226a411c8d7104543c6840889aa1df2384469488b8f6e222a876c41b03c143ae4328897101943a620c90be911b217c468888ca1cf20dc46487f2a1cb1d3c2088788a1c71b4c1068f4ca1c31ba438550df8656431286ec8371192236286dc2ad0639436635c86d8a1af1a543a9866d0db11b8e37187730eea3b62371cedb0eee3c52370c6e10cc21b8a86acee11e361de479250d3877a43461068e92a19f0b84200820b06760d6a866c7f711b9432e06286f3217d22e6852870311b61cbc3dcc7b91171429620990a4a193420485b50c78832117a85bc40f216d43161e7845ea1870fec19250c1840e082420050bf855a0b9a85ec6d30e6142ee3b587691e2942e612d8ea08f7f1efc41c836ea16f18a43a78788a16b108c84b50b390a21fc646b87f08fb3427422347bb8f761f62858c11d03e920d646b8834a15f11dc23c861aa15b420c39950ab8e063b72854c1210e8a164a853c7030589429631487030f15428e0e0862903a542861dc874f088e427e3c3909da1022142590c3c307722c8262ac4250846315284dc2fd07d20dba84cc2351d49425e19e836ea12b18a43c450938396058c0fa509185220cda847c8071023233c40848598f7a2162453c7a7114e197a417c8bb105d423617e88b510532384414508b822a008a844c1cb03ed421e2b38592a10b1cbc3c59083916e420646b88d4a0ff070c213844b03da41f6427907b91c21fea401c8a3100541e620e81e08fef1eec3fb50778382033c0ea9075821641ce3f888d70fa9077e0e4813b03bd41c6339866b039607d40b281630ecd113e0e481de889b113c1ed844ca0df0704311840903a541b60e18633084e07aa322c0a7037d190e32285f90c8541ae1d584230899) (ReplayFast.packedGroup 6 0x105485346e38dc6435244bc0672531225635b92688cb7018432d48938d26487a448c06524bd223e22191d8810707ec04141d38382074a0f3c1c303cd07b60e181ec843b07ec10e422383f6088a10dc1fb043508860fd822083ab07040ea447d88d611f2241c46b0905220e1d190b483df070c0f741eb838607aa0f4c1c303d1090e0fe8242847707f411d449788da125a11fc1fd047d08f60fe823c893311b424c485b898a4a5a41fc85b107d201642d88048ff3216c3fc47db90b61f6a423c8a3108d220645188a0909b228c44147c7909a1f1a418c89710611ec644b87b090e3225c43847e9912e1fa23e8c8970fa121fe45d888090f322ec43c481d917620723ebc8bb0fad1ce6464873890ef232443b4837919220da422c8d710891ebe46b87ae90fb235c43f484991c2212241cc8e110710d0645883408a1b230428647a5919e1e9239cc8bf0e71197e456865e90f722ac32f460d912a1832424c88f0c19211e449860c908b2244306450d90f61432418c87d0a190fae42483ea903f211c1f547af908a0faa1a0c83106810aae40f82aa800b1ebc00247ad8f5a00123d2c7a500091ec63d88004a54719cc38551bf839246fa91dc05f24754a863168650a53f178c8cf51e58366479290ec06524390e7623a839c872312ec1c8421f8d16087a8c3c065230d45461329150a24f10c4893480f80ee203a83cc1c920f1047e0e6811e856f081c15b424f840a093a126c2050499076e0e481da83bb07240ee41e38392078a118c203046108b6101822c845f080c117424b840a092a253c475094d0d1e10483468457080c11541f3839607ca0f8c1cb03e1425620b9094891b11cc246439380ea0e4a935c6c524d5020603a80808607081c181523d80e248f28a5c43b229543ee03c90faa24711cc891529d804619bc127529b8ace1712175c06b040a09e4184824e85cb0b941f882eaa5330a3c0545277898a49da94bc03724ed4a5627384750b6e0e72949c6e90e114a463088542a51f1a74924481b909a206a376c25f0dd94a361bb8400a23b116c2004393840a0e4c88e528b8c2a1732944c2ed01e50e1610283850d8e0932914c20524514a1e13b90f4a4f342cc222458b88da49e22bcc58b0af149360fe82f5047d12062358480848307f412046ed83fa1aac92643038dda0c0a942c27707060f5a941c30b04a5462e354918aa5030404049425380ea08141c98252a4ff1aa424a50f5840a43d293ec029032a025293dc0f7004549e62cf8496a4ef11ac3418480a1eb0e0c87a5275817a186a914c6c7245149ce375861aa4e31c84755526fa2f60252936c1110316056a8f7c07723dd15d62ba861aa4d711d403b85c3094d205e0308816a4d30a4c36e4003800603ca3e6c8cf0f9922be46088aea4cf06bc01e80ae816b02d4079484391c2210c1f5522b8d7648aa436c86d247549969308090a4c71a4c87052618f8e2134439849388da124a92fc361243949760d7925b807a02aa90ac065242a487292cc20521e916660d080ae8b2b16543078598a48f01949235215a42a206a92bc41905c1495690191fca4a71254436c0f30f9e21b2916c69511a31ae436d485f90be2344032922ca4a310bc1ca83ef08bd48c635e828109ea48c2927c037022212040ad885d0fc7233c3f1465b8cb61964926c3610481492e30a85c4a49311cc023848ca48f1ac49008096a42f016490b8094812f07f404b438186f60e0490252458e821002921c6970a01490634b86da83eb07d48d6523f8222056a8f7c6bb08ea13948f7523d861244ca900d20110e148ae34b922aa40f16f430d4869a40e21a289bc4750d72139489b523b8d5a1252181c303059a02fc15b523983460f5291bc16903790e4602c86b087170e2c1c88400a46b0dfc20048a991a222a432f4251840a0942919c6bb09b648c634b86dea45f45ec048522d90d6461a8c6d217012102660fe8057012f1acc8c64001812e000404c522b89b61b62914c38504a1488e2359222a44f1fc43fe517ba2f6217a912c02d23f9488e0168480a44307f435983690481487e13d86daa43b07f435a824081031af4040521b88da07f435a8241092e48661af859b0ecd485e3e39215909a21cc8c346b188da1ac42ce8496a4270c2c8995211809606ea907c1b3241b0a3c058520b888217f2904c5670b99481e46787c10129481616b82cb0801480e87b886aa403225c40c47a78f4e21728ffc2db01c146f616b81d7237947f6235868d090147ee2f39138a3f30da48f351f7812a1f1644b87c4873b1b1403684a687370e6c1fa839ca3eb00ec8d551f38d2a1b7a8a8c1fb22a1479e0fe91e6a3e320543e7c8c10f9d47be2dc84a6a3db002c0038178a3d7001c0bd51e983fa097411f91810129479e35580610481205e0fe811103120d84120815b102e1f9e45887e6a3cb0a5427e80b0a3c7126c2e250f580f243d28f0c13b0c5e164a87ec43f21f9477e27686970db1477620584151849476e21d879a8303060472081951db106060c981991c8905f60c0801302f947661da91cca3af475c8ec8e9b04c63b6a8ecc26704d23a4a8ebcd511a8e09946a051d59e723a8c1ac8e4ea3a734cc6ab83591a81474610180450455473e2138633228547361e283c1163d472e08a81408e2318ac2f786508e1b1c44331870ca393189406991470e0e)) (q (ReplayFast.packedGroup 6 0x1b4c871845d1ea5437e21890dea88b00f405654438c1e1722a20c41b03bd06c6316841b089e10d43d081b108c550fe038824aa87b49ac46b8396a87705a41cc4fcd8da63f32a1cc7b90e6550de28880c2a86b1a7c11754338c4a1e2aa18c2a5119150be3a793d8a85b1d0408b542ba2ca4252a14c7a10ca9509e42188210581509630e9194a8471a7c1165421846a0bdaa0fc62b2741507620d9198a837149c301863aa833083416083e906b5505e1f883ed07de091418e878f072d505619e83a906b5504e3aa879ea823106c231540f8e9e456aa06c2a50589502e3129146a813101c45083e52141501e22383e306b950169da8850a8071ec443d52ef885e4bbaa00c8c30f014ffe3a793e8a7fb0cb49fdc3c908bd4fe642388dca7ef1d6c44153f58fb21e229f9c44727e342743c553efa73a14829f6c6d30f0104ce3168132a7d7050c0db4133a0f2113c02180d90266008a0d8c1b10ca54fa619e93d8a7cf08cc1b653d988224f629f2c83d0ffd4f8e350848ca7c31b0c12653df90b223329eed0810f114f6e34f8230a7b30d7441b88d90f114f5e3698732a7ab1ee439853ab88320ca49d553d38ace171a9e8c23506d94f3e2f58652a79b17ac32853cb8832077a9e4c07100454f1e3329388a78b155489f53c38a6e3f029e0c8dd110218ea40fc33d046a207c41782f8a77f174432153bd818a082c17053bb82861efa9dcc12b03a54ede208874f21ca04ac86ed0dd06b94ed684090e4a767117c9d8c3f705c54ebe21a87a108c94eb63018526a75710c423253a982920dba9d3c33d10854e962f893a38c56194a9d0c5e30ca54e7e3db88d8a73b213446e539b8d4608b29ccc8d90f6e1e0a9cbc8db10fe149a9cac47b0a414e4e34e939185c24e3e1588708a71b012c92f538b8d361d4c9c4c6730e114e1e024822aa70b091418d53838d3208b29c0c62d21d94dfe3169194a6fb10bc1e58462a29b034c07781ed229a4dee3eb8800a6f310dc9468324a2eb015c25d86b5012a45d424b52b9901213a40b480ae901313a495c400183264c9c4048000a11701bc84553758d6a08fa08bc117068d447e038911ea5eb1a1401587c30f8243bc408808304424bd420682a526e94dde04a805100014dd6355805725ea090419e842905fa20bc40f536b8aaa4daa9b9c02d033249be93791fca6e31a6436d5277805249f48bd9276a6df00b4954458180e216029b1c69922d50f1e0c68361078d2326421882105891976014936282af1f043f188110f8607f499283610222197411d88c902ad4db61a9821aa6d7217c23f536989d615829b3c80904414d36024934ca6cb1a4497b5363898e120239ec73d068d4d86352804d04614d7e02493228ddf1bbc15b535d805a02529adc30906654a06013805325010a0e14182308b6716cc30d530da61a08829acc2f525e94d5e2be857126ab14c430d53538d2e13b4924535184ea4c2299ac69726694d3e29d861aa69b0a2c984534786aa4d1a9a5c6950db14d26348847ea3031abc013810123014d1e3478220a5571a44955534589da1b729a1c4a90dc14d06357823ea67f4b2c3e046df8d2e13c436f533d8d5e015c082918185ea024c8c0823ea5534aa404a533b89ee1b8299cc6bb09ca1b7a99bc0b705ea03ca954d2a90f854cd626d848ca6671b241275331804e0404997c053247645d4048532d80d602ba995c7a50f92035a994c1a922b94c9e01b835304414c96030836104814c8e3518230a6431a64274931f8d761b7a98ec28d007e4c2298dc699045d4c6601c869109020d4c98bc8670f66088298ac0390d224aa2989d2cb100d4c462b5811ea61f1adc36c530d90161f7c098530b807e0b92875c69122be43ac24053098d3208c2983c04109de02b2982c069034e02a2981c03f04554c0687783a904414bfe035827901514bf68778220a5f701b427480aca5f3010427a80aca5ef00e424052f58d56098411f434d8f861f0487788110442457c11f8241081a0d3415284290f5e20ec1b752f380ae098493e52f18f46114c3cf447d806e11f288fc3190d86446a2c0c319223d15d62c0857482af04440c481568b17018c2c552ef8796117a976c63f108a226a15ac2b50cf94bae30a8544a5d318642a152e78cd61c22972c43308c94b8e2199088a5bf1adc96f51558a324552970c2ed06654b7e34986daa5bb117419b52db88ba0ce296cc81904854b5e1bc817e8ddb018437652d588ba3a8a969c03b01514b463158590a59f1e3c2a352cd8bba174452452cba2c6461a94cc03325311f3e3e780f2a593010424652c78d721b7a962c41b089d4b0e21981f0a58300dc8fe52bf850201ac05647cf8f9e1eb2901d203092d4af613c806b23914aee24686a10b254ae603688cea56f1adc2a352b580824ace34b848ca56322542a352af8f622062956d0f708f94aae28d847ea55343dc24052a7a0f607aa952c6c1094d4806900921ca533146c8aa52978a3611f28ecd1d9230d497e34e848ca49f0454470521f8c2a150a90dd081214947a631681dca3b321cc40d823ea3930c2c88fc6c3049d435601b8480a16b18ac32a50a78882422283bc7df000923860bd817f0872422246bc6c9094d233e35d84a6919303c43d448c180ca486a45fc18b249d22ee02b91e89163104c83b48ad882a4722455c6e922d9228e102911e9143) (ReplayFast.packedGroup 6 0x3382666c69100723332665c145199532ee0328cba999b47f41ac9316999300e4348915e9987005c8c44cc189da497a65fccb5032647dc4064cbb8d6a4762000c691000132d63489326995f1d942e64cad89ae497a1fcd1030f15000e0018cd6845f0114117400399d60fe4001489399a2096466943f98d2609541fc88d125be1e7a1c8c0492869000e67580030d3e0954111c2d50459000ea58822319fe32bc001800700e232fc1c88101112632ea1c8c25519f232b41118cff196a33346578d19000601e468b859f097633ec015818f00aa4992001c25519f232b41118cff196a33346578cfb005634640c780550c2e48a469085c91982000c3e08091095212ec46b8d16800716840c7805504aa458c3e687e30722345c999925905da0c241af8cbf0006056a660c22319fe32bc0e492c7197e040465d82db01c532d60e68617039601d41c9838321ea17140c14caf84ce3342656c223196a32b4a5194be995b32b4a568cae996b088c6558cf904aa50d416a8049008a001c012804d23924d6c6538223195609546608cc300a632d468c8d0b1976344c2638199016e0404048932f0f82345c3e69289266532d60298d1104d2332465a8d051a12065442d8101245d32ae67e8caf1956097c6564cc39a1a09a468e4cc1998609a46604ca999ee32a46558257195933e667c822304aa1864a5b91590d2652baa5bc2d50e19456612a861919fe531ca67861922b233fa449c1c9039e224aa57d339295d33fe67f94b7195d333e3b2839e997f330c1338cbe999b333c1338ccca963088c6534cf98446329c12a8cf905aa0ce4a5894b988ba33d2a58c2552676336c1348ce899fb52c4a5c4cf984aa5384a6984f7292633de67c826304ba33da67cccfd04b233e2a70ccd104ce33a2a5fcd0b04ce33e2a51c269294533fea5f8cff04b233eaa5fc26104ce33daa5ccd0b04c233f2a5bccab04b632a2a58c26904ba33faa56c26504d232a2a51ccaf04c633eaa49c6bd297d4b1e0e781cb061203fa8abc1a10151224e16d80dc845f1a7c16f822e8cc71af44494223a2ae088c66986bd1126335a111c22319b6095412b8662a4a7494c132825f19ed494e67c825b19f9455e111825519b633a4132866399a2494c66b422384aa088c0d98663258e48a48ab869329594b1e11181a70366095430b94a329261a4c27492c71011528ea4982550dc2095427d94b08cc70954033806b00da198ca49c25519ae52e49298cd08cc7186433142238446335a331d2df0a91088e12a9253044607340e58ccb00d205ec0bc83870706334433194b8a4a700fca1a46638dc2185c27484fd0b89088e12a94a3004a010401f803b007a494c331866b0e1a0ae46598cd119be1a44a5b8ce30a36524c111880d10ca4d2494c84a90dba33a2a49ccc706b24e2c6775253a4a61c3298fc693263d494ea51800719ae00f401f804104aa5384929845d2756093c12a80b119a2524c27e94b8a4a702c425480070076335c01e8041066e0bb4659949309ce13f427c8ce119d2533467180630d5232f40819252a9c3198438454a384aa528c05454dfa9723342a5dc1cd039e52eaa51c06d19ae225ca5192e8a973334c12d8ce8a94752e412a86130c2e02c427c94a2a86b0b54a1a54dda2f649f2351c6a30505536e42e82ed29b54c3634783592619536e408823ea9b31a6414386dca9af2a1406a8aa6a9ab423c8af449589621252a69c2912675534601d80aca99f47242a254cd8c32073c0e580ff06221502a63c30900e24724a6354cb84b2024aa64c1cf0396019c07f51e784c2479aa63c61926661502a62c4e70a81530e31484170f15530683e84489a2313242688d10a66701e49995077a0ee04c2a5fc6930db952f60c7859f22e952ee3338669004552e634e804109de1232a5bc6130c2e02c427c8590a92b525466f54b588ea1502a59c1cd039e11cc0208022a9631864a57d2df0a8152b635e86daa58f4b1c2e454ab8d7a52aa884d1090e1552ae13f86daa953073c0e580fea4a702dc929427584ea1b6aa53c0d51505125e02c8496a3071ba48c154a588e611d428254a38b2207340e481408f4f00cc3d38480a9431a74a4fc4eb0919526e02c82632935527612e949b83320252a48d491043d5266020803d0b21525e847821ea92b33842578ce8a927184c30b8590a92320343e29376a91f1adc8ef548d8c66519291fc59b06be01540c3923ea9171af412754898b6e0e62687c4750a9132e62138448996f32e428e8519196d32e665c851f1a1d521e0a381e8a90b03540ea54838d3a1a6c2c754818c424fcaa3fc62f0182186aa3ec623277151ee0b68173004551e62b385e50b2151de21c81750bf951d621c816303e151ce0b281f2a8e305942fe546f8c465182a36c62328c251ae8798640a8d31f6c45254678c2a1722a32c1ed058f443c31f42c3858e0f7c16154638bce5152945d28b0a91518620980cf03a9517e2d98542a81b101ca064f419aba3d741308f40a8bb128c2a443238e420c7e19183f7063d516e0629459827646fa8a3c61f2782451aa2bc245073550ee3b2943aa8ab04ec2c8545382ce06f2a0cc74f082a1c0c3c388d911b620dc4129418a8a3031409091e8a89f0c8413b8324a89b1b1c126544b818a076aa24c62121c9511e15288aca1c710d422f411f8ade047a7a9c20d077a))) (q (q (ReplayFast.packedGroup 6 0x5746034817eab9f1c8486d48bd80760b823edc10d0e621f6c45e55cd886a118aae5c4012b9301bc8a755c7a7c251343cc55c580d60942ae1c32d0165570600880deab7f036c17055bd828a0dbaaddc71305f956e60a185fcab6f189428e878aab6b01d494555b3a43e171aad8cd5f04b636d2ad7c839105242242fe80e702860bdc1f4836aab5b1e8c772552f888254baad5c8512255426e07291030bfa422438987550286039c84d55a988161e22ad3c7650f3d569668994611889568e0ae91b6ab431554652559f8e4a042aacec6d10f05566e07284412112566629b8f12ab2f126c280559581de0d92ac9d53f1a25564631a907eab1f49c4a9086c70639563636394f6a9f31d54a7c558b8da63b1a154c2a90e2a0bf2ac4c4091a25561e87e8336ab0b31940778be8ab0706ac2fe5581a95a2e22abfc49b0a8d55f61e0844caaf750cc60a5579a19a346288ac721222955de158840086cb070c83d882906ca210a3ddc7bb021955d603380acaae71c0c15282c0aae346dc844556f969e03bc5b9556daa7e428aa71c44129c555ae61094af16e546de07c91b6aad3054c31a9567888a41f40f55565837e06e403480aca3c3179c2b391e0aac717e431481ed169d5586314878a85e30fa4178836caabf10b40f6555da1021e2a93dc0fb24f5556e31484172a9e074a1bac2f707d20dd2aacc7a32205555e077842d29cd555641f88deaaa73814a1f8ea6aaa308d4753554fa19a4252aa6c8250fe9552e5c48d13192155265b98d1318d1551e8d680072355551631790ae849f01d41275543a0fa079aaa0c3fb063954fe859844aaa7b41f4225553b884e0f0ca6091d8aa7321442265537a0fa07b2a9ac0871aa554ce2128427178d54c6a3d85fcaa5f228c0389088aa5b10ec3cf552b82920672a94cb3b02a62bca687c4771a1d42c62fe90b102fd324e5958c93028e2f72a93c7031889549631286291735445621f94f7055a03f4944911507260c921b2c2f706ca079aa91c4150c5252bc866878aa9e71d8ca7947bb8f76215aa90c31d2a2e0c8239fceab0c361b1439f85bd0ecd547e1598324aa3b3c2474b825b1d59546e0238508aa2b113ca8a9194856b430415a8400aa330cec1fd836d04660c9298dc045263554262129508a45301c4914551780e20942a8ac04301c1544e8ca844f008646aaa88d0b308993ade7588eb90ed23adaa87cdcf1d86040c701550d8f0e542e46f8859089954262118c58aa0f041c6e75107887e441aa82c6650cc21d9aa5ac4772969540e60a8d1316a9540603381f2a9ff1c0479754fd80d6092aa72d0fd29c953ee1f482f8a9f3050c1b742b7817e0adaa7bc4410f3d53d63818ec8a9e71d7c33e53278c5e4c9aa76c7a318f643f4628912b10a2420420594eca9e3029c284549d8e0e5272a77c4230fb153b6a198c82a9d704843a28594a9d308848478240a8ab17cca2a54e78c6a07b2a72c3371da1538e0739088a9c3102ca0588ad11be0f9442c844aa81b2094a0654cf8286067aa63c143037152fe0a994b78c6a07aa856c7010aaa42b4a19c701286552c63698f28a95f18a4a3054ada14a18a48669460a9471c0c797549d81a60b120abc06102ad4536216914ca6d7156c9b554098e065022a1ad42528690dce25783729a0b00d4682547f839251faa40c40b2901526e02b949ca92712eca4d54918062524293bc4c524ed0f1e12e83c690db017c436518180ba460267cc68f19f1125602c8494a87710eca1d54638ace518aa43c635290d50661de9418a773103c9dc5377804e4dda979c4d125e54db601a936ca68b1a5c9a2535980ae4d62955c031255543ae01c90eaa5af046c96b51ff808e47fa1a0c20106810aae0ff82aa8a1b11bc286483188de20c29d0c4132741346620b8d1899fb01b467e534980724d22a42c27b29254dd60329374a44b131c91251bd808646f2850c40b214151f63ec915aa56b13d495a48d780f2235aa1ac0e52206424c35f8766a84b10cca3853c98c3e154432053a18c4e52129c2c623081e177431f90f328f94d6e891928f05c14c9e227919501724432963c13f03c54aa612291b29a27189c6895289887a03f40f84133883a04ca917c7a321f9480e3d180e4a3fb0f0c22646f18de207aa8fbc1ed26f6043283bc0b7005e41da8ecc635028e07aa8c4c0e703d9456621b9384a20711043cd416382c610e41ca4d21863a0c8405c93c89a3318a40ea4b2d9a32110421a8bdf084210fc62d8ab701de2cb464b863503da20043eb91029a3310d455b8d2107da4622596cd21086a346464c843f18b611045ef8ab701de10ec643842107da45643c88b2d22062adc8c4c0c5232a2e2c0688c94965b1f4c83d81e70286051459685eb2271440e62d8bdf156e03bc8818c94a2b3348421a8d1927423262881cab721eb15540854d21886a34643158c989a3b01c48d24d19886a2adc6888441086a2f7c210843f18b62adc077863303da41ec44c8d191716188c3204d19888210d45ef8421087e316c55b80ef0c6607b440087d70216031483d889907da50943204d178f7a07b2689c0d103a934462a98c949a1b187c3204d0b80d609e40564d09807e0a14a1a4373805a1a0c95486a9005a1a0c2ec920309010dc61b983e306e134161ac813099fb138ca684cfb89d24ad267cc359044133de66f8ce7095a) (ReplayFast.packedGroup 6 0x431621990c4ab0310649fd556b8256428aab1c41908c955763149674aa8311b430454578eca49c2957c07d041658628c4c4bb0d6a22ea4c0c3b9077e2cca464c43b2b4d1d4621783c908c11d263a487510cbd208663d83c316491ce61d68c72862b09148ac831f07f60c52304c065255e4dd20e2d56321c9052e4108b7f16ca07145a796530e06052c39c8b8908561824850965e8c13594c0e28821029610fc5bf8b4f0e722e2419e842b16ca1c0c20881c306561d3c1d4878711a620e442182a324e21c84304473996ca48bc122870316fe1044195874f0f0e234c83d873907ca588239cd2710e421d9418f91891739052e5b2870316fe10445a781c3130a26045b9956f054a10b4a578b9128ae2e2419e959507d61ebca1388c911a6200c4158219042e0324ab181e705520bdc3c6814b0e7152be895907f10a217e4aae5457887610b420881c307921d3c8ad88d310860cecb1d53bb83d2050ca2b92a90f1e5502410c82118561d3cad250e7884e58f261ec42b107241ec1b581e70466039c18d46098c120c72416d0c910a21be61dc844883e3105cb4341c5838a5a3c0f88b6517221c0c1dc874f089a42748ad431786220cd20f8d68f0c5230f41dc90e5213a1134b3040bf862e02fa0e2d653038a07c437c882d16fe1d3c381909315be0efc4254cd99f3244247ca484b9dc2442476e482d8df22086a5787f911be42dcb4742f9872e08cc17c46f996ca30ac31490e511ba1fdc849967e83e3594c37c81c503e11be60fb86f918a258bc5bf47398e9608da37cc41503ee0714ab58739067a1d3c1d486f88e73553c5c446f98e061e1c4698cd92b0118263aa93e683e330ac61a833d16ca18a43a783a921ce5094623875b28564f642e785d50242191462041c5ad1e07dc1d083cf0792439c20a84332d322dcc5c482a5067a10a43a781c508ba335438181c79096237c3c341c58e9e10a419e82a5130a26040729103038a1c4c3aa80e703e24eec41041c588520cf4152841501ca440c389875505fa20ac416883521021ebc41e835b0c1217fc0e281c706da085c10c87390f1a1be411b5699aa9e439ab4bc7032d2b3b2476691098d364422873cb65186a30ac586840f2cfe04ac19e874f21cd1efe3df88d2ad27109c2255653aca62fe2b48c1690eca47ea17fcff32cee3fb217dc2ff07ca0beab47cb7f295a30aab46c6950cdb1b6c3368752ad171a6417256898ff2237c85b556b8e9e55aab3ad675216d5a1e3f8908121460d5c84a56858d2e1652b3fc6292cfd5a0e1ac9094987b553c61e568188461122865c4170c521fc484090caacff4ee4a578b0cacfb00f40a055cf855a573ab3dd60b219a50caa5fc42b297d553e3a7954eab9f580cae750cb9a32432c3c55679807a004c0a053e582a618d41b793e503d559de34a8752a1cf439c1ae567591ba1fdc9dc56738016004c05456718c524f62991c045264559be27185c6ac23584476d566d88f211cc2c7566b820a3512889c43d222559a62a4849b0ac1599e20382c4accb1bac2a456638022001c0704d0b8076342ab30d4ad1879597ea568b90acbb47b48ae565b8a4a4e74a055659828a39c2b2bc70d1e5d16b62fd85acacab0af43c35653a95a2d5283bc417214641dc68c5651893656cab27c149028a2fba9bdd37b03cd19ce339866b0ecd233634d870a907f20fc46646c78d8e1d9a18ac78f062959361599436ac97081c102831cac93143c8925647882a1c0c4509645a38e1e1a18ac315072d05c634986db0cd61c2a0b5c17102d6008a377cd511a86096c6a040bf817e1bbab21cadf010e2d52b20cdcf08ba378ab1fd60101554ea63ad93a8aae342bcab8563d880e112ab1dd07b1052079c17b814304660e520cec7ff0fda0672b1cd0810fa928b65168a31004558de21c8396ac6b105416291c70f1958ce31287010f1958969bd8108a80708cc1cb48b58d3e4382410c703104222d4b124237847208dca01563180de05e2b17c2a5019e52bc3fa8825114158b603380a8ab030a94ac08429108558ae84e844aac53427484a53498a324d22b13c6d10e65589645081030e5d588e9998546ac4322b45cd55a596ca18a420b909511ba1fdcad2554faa9e52baab5cb732a9e55aab0fc2b708015756aea8d471d4e098476d55eb8d6e57aa463c8c710a558762b08f128de318d4378561b855a0c9c17156198d960a72b0bc2591b9941ce839810eac2b46b40039192ab8300ecae056138936171ab08c25b1d4d583e2198462ac1b0ec41e28b2aaaa703bc11a83b12aa5582e20b8d12ac13105c85156078e420c92b02cebb06c63b928c4c6352311580e39092710d8e5482b00c0692a0157fe2aa8526abfb127c9e955fb831634daafcc5fd00de4222afbc0a925a600f40ed55f59d4a380c17a8ecaabe7198497355f18c221522af7c06902f157b68b586db2bd71ae43cf55e9a29e46b417355e789361502af2c03b015556c6ad88d68abc703bc70055e180ce03fc0048896abbf16040f955dda7c251343cf55d980ce576405447998db645ac35c8798abb7019c05695d9801203faa09c7132825575eaeb826304ba3a3aaebcd4304ae3502aead5d504be09746a855d59d6209a46a1557b9e2e3c643918f14aa072d5420b81d12a064334abd41bb824206eaad1c5fd2b464222132c2651d1d574e03880751bf5)) (q (ReplayFast.packedGroup 6 0x55be4109503886a1e6a410d0fd104255bc1e795030235518e3179462aadf046c41095292a07444419a4cbf805a32fa410c11b0392540c19a841d10423b941e9956b87020782a81c32d2a05558e08d952988365732a8ec3c9068d330e87a8cc30cf9537e4c08400a9934b4cb1854b1ac9e54a2941c2252b7d49163178590a487036c09c81daa4730f4c77251538952485267fc38707a526061c696b0904326044104893a206106cb0784410bfa0e1c85380e503925ac420080bf065a481491c81da8237046c76846bf9b9e35140808e0287ff069c2fe4231886a558a0a5c03f0151046e0a582552b0e5ab41ff82c905a65ad41948419086a052c12a86bf07aa1e6c12a8435112633fc67a84010e820d1c00582310cc21d041a38767023615bc8a991d38bda584a8a9c013001609540568d5b0116561470b4cff886a4b4cb57913b080214dc65994c919c6041c6534893886a072c92294348d7f5ab41ff82c92d6a106421a8cf508020dec3cd43ff886a1e6cb5a814b04aa0ffc1ea96ad065210d4ae386bf29621b843cc86b90cca1d9c8e98cff22a6224c6534cff99fe356a8e9c49b0bda069c27d95b299ff474c0808cfea3a737fc12c8e00a2a759fc90246bfad6a052c12a83ff07aa5ab419484352b8e4a0c20c913b0d7e14dc29f91530dc21e6496f86650ece17b4b0a924322fe0ba28a9c14b29be4b4cb57915323a54b4e00c801301fd474e0a5951d2c2a0ba48bf86ef020e33feb0b8dca87ff10d43cd814b2d5a0ca4b5a8255070a52c41e5841922764b7c67f83ff11260ba49698ca699ff5ab4b5a814b06524a0c67f83cb0702590470b968f2ad655ba67fd6b52d5a0ca40a58255070a1d541e59283086a0e84af0913b0a6e14f429f8cff0f32490c34a85cf2c86329c1c0857523a5590e0a58255010e590c59296bb8e9e50aa8e9cd2523a65a3a67fd51d19fe1bbc08383811bc54a0e21a82550396440c0729283214e17f41c3853f0a6e0f54a1a9583034e1d0492186ef240a54740838de2ad6b052c12a96b52b0d577e12b8e969987330c00e80fea5074a0caef56b98a6644eab5bc34708015ad6b5684192b995ace14c8297014e1b62921c6e124861e62b58c11b2d5f1d041a353e588564f92b56d0fd029609541998ed0ab870f3cae154fb846a0ec4a7d93d0ad5707040e18b4ead4f427446a56a582ce019c0de4c3d828a30f2963c6d3215941ce317841d01b64b1a10ac0d120e6344a109c213042a4daaae0c4330bf947de07791f6a5a757049695551874a55420e3c40d05760d541a481c6a8eb058c18494748f0f1c0c3c3568785ea3daa441c14311055a0e38190a0acd3039caa5472d8d561abc396563385b60cd2b0dc40b0f15573e3179124ab5f0a9420687aea5cb106c97247878e9e1e1aacac33d074e56f2ac0c4f924b91e36208878caa9759a42a25549874e0d72a93c42f0792118a1a7d0810f0e208c3d7834f0581500e3fe88010f5e20bc19d940305ed540e3868f2f29db1c04a9341c5876e54449dc414b82961e8c0e253fd8e425a720e2d0fd038920b6207882ca7cf03bcac853bdad06428a8cdc74f1e71444e09581411c7d43d600d801501fd433e21d96a50e361e7a863c7170d9a1cc2401c07d036d07160a581c51722102c5b98425089621448409433173507160a594ed0296103c85b88dd11be1fdc42c8d132a9244ac64e414b8296071419484351006433cae7814b038a200c8678b550c52301c1948435218d433e1948435083243d48678b7f17122d3c3a7833d075210ac88984111066234c1ad961b22b5433eb5390f5086a106419482ad219d444e41c92710e421d549f390daa19f103c3a790b711ba1fdcaa58d19018a335c1d490cea1eb10d419495809007052c0e282ad0652444a305c41923350fae1d3836e838b540c21a814b08320cb49fe93bd16fe2dcc5c4874f082210a419e83a90c162d3cab781c321ea031466b90cf054656541f588d31006071287acb7f08221d3c5cd90f52c65182e0a58419065a4ff49de8b7f17120ea419e8b73085210d40e595af17365494208874f05721c042aa9633219e234c46c88db215a0a8c421883710fe1b44305835b21d61482867c411219e0b9c41b86f311b2456aad7d3bd17122dcc21a80c517362dfc1d484110e9e1554b19913f11a6236cad787d705ea042a9ded6a7082e5a1c0e08419065a5aac5e38c590e9e42dc19e842b0752234c46c88dd108620dc3fb82a327795aae20b81c1086a1064b448d19018a335c3a790b711a6236441b954b08520cf41d488430546433ab54c6f305c94e9e21493a6ad0f5a1cb53d6a319055a1e20c832d218a55aeb44956aab5f10a4ad7552b8bb254aab1cd0c108020b8cb438741044e19f287ad63921e94ff621a814b08324ff2b52c67d29e61c743cf56a3882e59ea3a1c7430ade0d1a9decd19277a0d6ab50c3a32d011ce6b50873918f55a861dc83a919155a7e19e835aad3b0c9c122843721b55a6e27180aaad3335f46f581071f815a3e5bf80d119055a1e33c8021068d59fe1a396618032002c06f565f8032037ab0dc6f30416586aab5c40f1a2655ac59c56538812112a9fdc42f27f558be24d8506ab271024ac95621882250cab0cc3b724f24ee2ad3c203040a0a6217cc3e906760be2863d0c7079659d457f50c7a18e052aad2c03b01bd) (q (ReplayFast.packedGroup 6 0x3be2b9bd7371cd2168478157378b3e167473a52bba5761642780c7751e015cd6b9a8f0909723bdab9ac4cb09663bea42fc4ab10be4d2244ac4f50d2e22523ecc4170fb2530ab99c1b3015d455e0349156ae63138cb1a572380665c8ab97c0590052064c04a409984ba026236ec6b70db955060fe9540ae5b206c1215489a4b2522446b572b80aa0634b905155805a4552b94c7c32e4f43dc34184c924454cfe99f927ca66f015c0809336a40348048c25725804e041c04957238a3e11fab90c4c926b909ce035803f04e602b2b8fc6470b655c763509086ae37154438083f8ae33106c0ed57178d6e1b0c14d42238d320a1c11157158dde099c1308e8eae27235cb88c52d22495c3e212844b07be0bf2b86c55d01de345a8a2c4270c664512b85c4150e060fe268bc6330c42345ab84c3ad2d0145a634891688b3301a401e8598ae0f019c055531b850e4c6aa65c02b29954c6e169931aae0b166c8c2526989f649a28c2c6b5230908be146822eae0700e49a357018d5a229ab7fd16309315bf67498ea704b2351a837d53f20dd5bee315858eadf3106c0f056f78c2a18442c756dbadb653428b4d16909055bd62ab855d157d5bce2ee8642aa6310cca98547d880a1c0ca3e56f1828a10ac16354838c5a078a843c62b0bc6421a939d48324e61c22913d609244e07aab77c55f0ca145968b295a8addb0cb420c92eeadd7102c38193f12c795ba639787b9113d1be620286f8adcf1b4c76d42518c62174431f422d845608b4003866104a15156317945486e701641b954938056524aa92c6212a4933e601a8cf8a9571a54a55564d81ee5932b25c02b1d2d0d3601a834ca5eb098497a4d21ac96348245fc46b117d0fe631083f8a87b01dca1e5279881249e2b72c5b92db936266c484c11b555b8e2ee8ae28827104c0ea529d840a4a7293cd27903a9539607794e4a19b4334a0556e1884e4762b6fd40b1511557e077955eadbb01dc25356db8022001c06e562bac561902b6cc3930b895b5e30a86110b255b5632196d3a282113200cc01900160382b63c2032d8d5b462ed85dd14895b3e044819ead9b351476382611d495b2e2649000ad9310240ea56c7840e0b8ab62d1ab03b55b0e2ed8972ad83502c53256bf881632e2b5ec2530b8942ce22090b30bf95aee4e496b5819e25d2b35c2032cd55ac60688b3eace318cc3de81e8a1671104a7b9471212659c485956ad97721c1c5f556a988760e52387c6690cee1c3a2c4d3f1089915de2c48577269d530620594c0ad1f102cb495611ac223a4a98cce431d2e3ba498c8ed68aff002400380fe8ae715fc2b9567fa9ee110493585fcace319ec3388766acd7081414b564f8fe24e82b21d021207e12f46cf564187421122b0bd6172c72375c0808d4cac73040c0828d24ac6b01b401f80acac57443c0f556179c1637140838d28ac1f380cb358ec2858f18cc16381eaabc3034c0678b4aab9b17742ed8afaab8f3c2476b87751e1d541e76195071a8916f62de934eab7f05942f685c6ab6703445ae558781de276aac2c6212b5155be2b391250a5a171a463c8c7089955ae3198640aac718cc4245561881658acad44f4ba102502a6f4cde9057e3d2aa94c633084e345aa60c427298207b2a72c42d291952c63578816a8cb18cc2139464a86b18542a453d19102190a9dbc5dd0f011eee3dd844ca5cb18c42d450b382ca568c33c866f0ecd0bbe21681c305dd224e2a796268f1b4e84859963c85ff1e3487e82fe903f0f5423143a5885a476217fc4350f3644ec389811b15562a0454f83a50392106c44992e514ea070c216841105fe2ad440f82a30802469cb5742ff955610d43cd875522961d7c56486350da61d3c17f877d0796230c4628a4b110e42040a385d90b5b16b487243a582362a0454f8aab086a1e6c3aa8a61276e2ad41d2833d08524f44864883aa76f046c5408aab086a1e6c3aa914b0ebe1b4c1de93b707960bfe555874f05fd4ede08d8a8115560ef45648a6114961764b5d52e588360e8423150a380ea171a48bc4170fe2420468c9561018a5aa20cec5d9028e06748ec478da2761c7438d90fd02362aac54f8917156a4b941d48a750386245c55a842915560cf421a879b0eaa1e340e4841b08221d3c85183cf1496565441d90812b5e1ebc8ad8a9105461bcc1969638a1472aac3a784611fe60cb48dd94e515211e3653a8a610c162a44152840f038610a419e86290e06210ca1387ef11a61e341ac90a2a5cb44ec38d90fd153e245c55a8aab07524edc449c89325c94ede5558a6121fa2a7c89d871b122e2ad419e8629286a0f3c9db8a4aa86b18a419e84350f361d3c7f993d90e7604aca1a8a4a922f246c48b8aab086a1e6c1e494f3296254a48498a612d56182c53a840f152210b4152874f0c52429438194e511b658d441281c72ae553963a787031fe61a6c7f754b1a2962b241e48aab086a1e6c3aa8a4b0bb2504452583bf2d76298239cc74f2ce10bbe83d88391086079c177836a82371ce408d94e4a3b747449c381da86ef10041bb831a8237476c08d956328821ce41ea542da85a10028edc11b083610d4232811b083610d40e4879b0e7243f4199956b2ac5324e09d81e28e731ce47684821a962324a39cd0fd104255bc39c833523b6444408d51dba3b60f4a39cd56f10421e6c21d87391dc9) (ReplayFast.packedGroup 6 0x14dc8538e0d1e3e1e3c3d38f1d0a2e00cc4ee45178fea261c321889f0f72226483d976b135226b431885a325da145c397576b8fea261c319842d01de07ac2d3891289ff19bc333847508e613fc05386daaca7109cb2957598aa25d62bb4c40b286541f6b70907d19715d9e2418920aecb5c2c4ab51718a9645c2bb0c6232ec15d8e310840b22895d862049144a2e311d400b8477003a45c42a056f58aa25bd2bafc87f113d45068a08448ac9f593c44d575d884a112a657c47508f232babadc62104a15d5e1d6844c995f05a46575755890625424b6c48312d95d469da889aae9f43949e8d3d111b95d3631188b0a21f443cb7951f7885a47da4a3c5dd0ba2251aba5c6cb0f055cd63a9970d8e9e3b32759c2351d65261e24189872a8b0724aa256fb8e9e3caaa75c6670cf21d4aa52d09d197149162398479248952562209470a7eb50cc38088db10fe14929f2c33d07521d6c9f242438d66090a9d9c40b27e9495636993b6a2e7356c12c8ebaa2d3575cb7e50cd88ee11e486649ff839227fa874c32921d143e60698ddca19b072c30d4f01ae6e39b273ece7d1f5939567d78f49057e379267bc419276527ce2189172921f243c67b84b913e612a4337866708e61b647764cf788e627cc23a8ee693e7243c25684c508ea27cc77d4a2b8c5a194a487c90f13e63c52487c90f095e11cc775431588760c52487c4751df123b601c91688f4f11d423c85c4890318cc215962a806718bc515848109061fd44c3890f0c3a120c47694a50d9612a433a866708ea003c239801d0e1225e406f87011dde3bf46ee8d53006604047088ec90e6648f445b8eb32102461c92a87848903120c25486750cde199c23a800f08e613ec3d3870912f2464c3808eef1dfa3c846ee868300661204764885d05d6458c8c38eb28f4f120c25486750cce11d40078473003a1c244bc80df0e023bbc77e8e111e42377402f86830d521e9a515c4830fea261c487847508e6140451584fe945b10f48444a2b8d9601f423a91a125221c4c07387db11d9243e2a889788feb120c33a866714561fd4316870912f21c04785855511d91fd6241890f145628b43fa85ef145619423fac7f512e618b4bad8650945b1fd4487847708f2195c2f789730c5a186a515c55f0fea120c487897313ff18b4857490f8cea199c0078473003a072466f80df12f21c24659851f19d51fd623a8473121d120e23a84730fea120c487c90f13fe33dc67084ab11d127fe4ff847708f228ac51686490c3528b623a89f32e6928ae23b8479143f192c30d49ff921e11d47828a1f095a23a478f490f9caa11d42398ef51dce337c259975b1dd5120e3fa84a908ea11cc51589f309063b9c77684bd09723524775890f0c86226c840909513fe06cc3ba8ed293ff005c00780aa89071fd451589f30952005c78084b1095a12bc78a8d51219a3b6c24180c51a3249743f887f91c8e226c46f8643212a0d5c4ff44838fea3c042578a2b13e612a42568f15096235448668edb0042005c007801d1bb600cca4a925d265202ac7238e6f030a0444241889b0c8628b2241c1f121f2420484a868d0905525633a86670a3e1c2479050cd802e003c8664f018fea27cc2548475002e003c77d84c9098a352c77c8f011daa43360d980aa9e031fd423a89f31df6131477c8473292a11dc2b987f508ea27cc7808efa9463423c9a34a2b8fea28ac23a847314623b9c25a8eec946312ac2608efa945727cc3fa4a1f88ea11cc77a84ab1e0927ce254866f0cce1b624a5d0cd2741250e0ff82010f5d246e216970c921318a49f794c291d35d3c671975b1e251fd648487f50bde287a3fac90f12361fd4474889b0fe2420468c851f298523a651889090c52190c32086330c6211d423c894311d256fcb5188f291d35a8c2ee88e892875a8c489491b9462250a487c021002e003c00e891b14591fd64878a311caa252c48486291a321fd43f8887f1136190430185232df5243e5188e55129627cc48784170c525c6ca1987010c064fba4f9c0d1146239544a58943921218a423996fb113653ac2f985e5128628ac318938513e55bee23a84790c8619049df85dd0c6628ac4a195bf13513956ba6974b08e6192c66f90ae9297252c31486670cf211cc4ff90e50ea623742ca87f7024258224a5ca311212199c33c96fb13fe1d3c3a985f303a200840078473129604ac0a08e54ae9b11cc77456fb88e65d347744a3192125becbab97512eaa28c2badc649215d5d56ba988dd0fee346428e86750cce11cc3848eeeaea7105ca195751aeaa173c31497592ea2226cba956fb92125becbab8a312eb3157448757538bca5d4ababc5ef2ea95d4eba9863eaeab152c239847509fe14040e8866f0cce008400786790db6029c3a981410b29246eb51891aaea718c4515855312255d4620b87f1210256dc68c54eb8fe24204a7556fb8a361464abc4a1f88e611e43158a1f0b221d14090955a943f11cc23c96fa9213287cb518908ae9f193467a8647215d5d36326974aaaf355e4a61574b88e63bd2a75d09529d65822a8dc03b2a3539f67e485a71cf95d2627d86e0a51b0df4946574789525d1634990d8ae870404047574180a604142678092ae7f0154015818d04c60252b9ec4150e0618843c5573b88364c9ab9cc69b23755c8e3449722ae6b5cd478a8f07096a))))) (q (q (q (ReplayFast.packedGroup 6 0x51644ba56b581a60954006801501525ba42178457127e021c65390c087d7095400680152d6a0facb6180a91252021c65396e92ddb10bc22b90c0add309541ec56c387960ce21f5c255018a0814006801504065bf41f596bba8b202a2b5ac35f2d0f3af4b36c2051d4a080c748820522c20954006801504b2351498291e5015a02a497d92f91cc63b1425481ad1d823afc030859f1c7e1a4445f562bac56255406889c8ac57034cb5a43eb84aa0814006801504065844b7e92f9015a3b4c27d8ed70a365aea1a2c9b1019e254a190c33d07d50c6e21b82ad0642072420e840106860d1418d80d901b6008aad1c7030e022a32aa2c4172a7f18ccb8d55318022001c06f509782a60ea43ad842b212d49e631380d124f15446213953d2abd540e0a385d3058d53ce30f84270e0e11ca686c5531a1953ae2a9861f228910f621e800ea9bb03bc0a181e68a571c842954f4b9e96226aa34d469021953562e9863ea7e3106c316937f27e2113aa66d0892bf245caa65c7610eba19f29f8d5c125ea4b8a85fc6332abd11ce20593f108950c6e156831b217e11cc17054b5a14e14dc072547b8f42540a883c721220d51960629078801f422400785fca0fb0f0c205907ca1531fc4840960921521e228b2c74f077245929e0c4c312e54d46015825900ae5354120532785a20b742005301852619a48b552e9a99a4ba297bc0a3013a008a97ac0b90086003a94ed08907da465293dd51128c1281e0c38a06a2f71a44503917b25ed009e02980272e8549167888e15020a356268bcd1707b60fe2845c8d311ba41ec3fb907703d90936361830b251a0932007c00f211548a6007953082d7003c0b550cf801e433a8f5c00f2b4546de007927aa323003c8db42b5801e0ad28c1c00f29e545ce00793269a43003c6904133801e04ca8b8c00f28f5442e007910aa21b003c8865121801e464233ec00f0cf9008e0078022a1b7130c9a450cd80aa063404750b388da5c02857c6ab00ae098c01590af048242cc1d98094a1671a1498087c2a15f015c34282630056204c40c90ef0f8a08841df80949f170b6c8d5496d80ae4bd44b64d0f820a45da65fc04926a109be1379360995f0a14b984c03a9ba197257bc00f2e752886035827924cd281e015805501292816355881693ff46e42c849ad8e061c04613499f8d261c2a4c3c06b0502499a4bfc6bd050257124b9d2ab22f65c924b6c0572995258e13e973292775bfc403492d8d925b92493c03d00d20684055492183e6170c2a3490f884e1024311953f03a924161db907c91d3159c2f1858e90db078c2c885930feb011c9f14667801e0b9c17180b9224113fe05b886c8907083416144799cca351c0c38e4088eb11d457c83b915ed11d61df83c3180511ce007869f23050de600591ea804306fc1bc81b6801f199c00795452ea9003e01087f5130e003c239862128c911ce07389fe80431fd44c380210cce11cc23a85d1135a518cbaa44758b9e008423a848308f204ec92244798fea261c2e8897e88eb1fd44c386330b9e0084007847508f232bc2e3814320da41ec427889911d2241427f854b0c421902482c5cf121e1fd44c3800f140e145cb6148e9804211cca3146798b4e3be2333c9730041145e2049708801f551400740218042199a007c00f12d9008624180210a2e177449045178042173ca7585168067213c65c4021801e19e4482855d0c86226483d86370042267c319893b2292281421d80330f461e723d3c55d2da919e631b802122e2190c452885923fa5d8c49346758aba190a337c405076e1122333c7f5130d0086019802101c915061318cbe88ef10ec3ce40218f46003e00788e90041003e3fa898700660084866800f2ece177430e847508ee15042a586431136420424190e512c5008649680330cce14ac4bc912724e248a4218892d0652106422f82ad004219e4a8e801d99ae100200bc4350f3d003e33a892d083200cc337800f08620ca415690df0f4e5482007c92d0cde008400b800f003a446cb76929c8ceb25cc019892d12f2199e33a866f0cce19e466189ff8066343a4f9ce232d0e3f4a4bcc4310652436a4abceb91e660bd470a492daa8a25e4496854b0fea261cbb3848312ad278e46e88812de5255e4ab89ddade6276644d89a9a1025cf24d1d5b104b2099c7c5498fa2e63a8a4bcc92d0a961fd44c3897328825d5431984832ec925ce019800f2165254631093c12e79251e20d92ee925b00cca5a4913887217f23d3c3cb224d00ce01989872eb21e9a019c7a7006627fc24189790a9e17bc4b947a7aa8a1e9a474c62f21991e9e01988e90e2600cc24189870b9e1e9c380897891e710649d747a7add2190a27fc47508e613fa2d1c32913e5145e317966c8a03106c22f403380661fd4bac8986806700cc28b85370fea261c487847508e61744789878f0f4e251c51084ff89fe140228bc0330fea261c4878475001e11cc23c801d214e145c4d489a30ba217744d6892711e61714a2a878f01be25440688de28a2f1c843fa89870c4200cc85385170c6610b42d18641113241ec0f680ef0ba2244a2d1c721214e145c21687f5130e18cc23a84790b8e050cb1545178fea261c23a8479131e17442ee89e3125a32bc2e389d902861202019c7f5130e1884390890f0e2611d42398ce71e0e339477c8eeb215e) (ReplayFast.packedGroup 6 0x81400a801f041205ecb1b817e944f236c46f882510b2599c1f28446939b18b4b7749c7a8662692377d7150dde3ac412c8e9a92df19c4334820504063a8c75d825b04b23ca476892691ab503767518ee506a603720f8c7f1210207c49de8e9292ab50cc4ba493f8cee19a420e87092d8d248e38189548c9f19a400684d7091907a629985ca81bb0d54aad40cd8abe193a042d6a313dd00ce207961880630814042820908760e5401980cd00fa00c44df80dd28ee058c0f4892302121f5441189bf13aa0a944504923810a00cc21d8031019a01f44df81f701b907a600a801f01ce238206ec20504120e540a18397040e264c06e89c72c4a07a431a876513e903764c9820913aa24a4152842d021258ec3e9403380660214018800d0406006c07080dc868b10e486040dd9b960d546e840cd810a081410496a9040603341028085053a00cc12a8031002a0d7c0288dcb1b9a3744692868f06aa00ac1108807101a20443e2921d013237546f0913724d63764254949a806710ec0198205010a08241cb8669237500ce00d800d010a00c46ef80dd00663b841a28923086e43d470989290772561c4cd4929932603bc4ea4923868a00cc1018e9f1dc233bc102820704120e54200814303ae392c1a989bf13d2264c213963d2ac2182642783eb8bf24a9a1a2c03304063a7c7708cef040a081c104843902c610040eb8e4b06a627a41e1892e810b0334018800d00360d7c1e680e1010906963a789be810b19a433d87531bbe0cbc1a281a5010a373c1478d24868b08146e682031b9609541ac8dc71b9e0a441478ddb1a4a1aac3b98057011209046ec88130b0a4c546e9432f8e9e24ba0d2c2051b9a080c6e582551b9e0a441478ddb1a4a1a14355805729d1033601883eb019a0fac1a286710cd20814006867b0412080c00d80dd039218247498ebd00660cbc21b82b5072e075c4da8e4106b20692304c3eb001a006c06e803313720ee44da43eb868a00c402882050406372c6e682571ba10d16018835f00a232cc1a2966d2dda0ce21a2c03100a203364da86690cf61d4c3a78dde80a3003400d80e080670724b43403187d600cc06989bb00a200cc06989df0062014401980d3019a429c49183c90c120d12491d0a71c0a182607789a4819b19dc33482032dd210ec00a801b01fe17f4334820307920e1ca7b833521c2355a064c1011ab5014621b803301a600c41f58205040e1c84a2b8325063a039c028832b13750146938875503ee033c06980c500a20324066860928b22532304d4c10c6a289a066d45912d103260fb8923144e24dc31a840720fd01460fb82ed019a0324069820503f2005400f818502f6289c0289487028e1ffc730888b0bb2051c31a912d08e2159430485b080a307dc4d2403380620fac4d88051079a0f244df89291386101449f81f7131600cc83d96e128ae273249fc03107d626c402883c9138610ec4df8405079a24a41af89bd084a1114427885310521fb449f9477139a176485385fd01ce050c1c396cf033e1e7c0838713220a485417d493f937a262c87a80ef068901460188051137a24fc21c898b21ea03bc702493f80a200c466d90c11d7a0cd422d8ee4834b46ec7704051840600c474982051d4e0fac4d886770cd208241af82ed086e4aa41cb8051102643bc10f96c280a3487411e823b1daa1aac028926b1db613a46a340318cee19a438583a1040a0824018843b072d00c60d283a1040a082449f8163030a0fac4d88203006212a4053829712de0cac4e183b9137d25be4c58203137a43d40778e111bfe52446944031834a0e841028209127e058c4c5896f139a18d41f580311a8226f487a95e29a83081466983a10412058c4c589b10ce219a433d843725520ad4747814308063326213953d03d500c600a86710742069449f896f094e0814104816307d6081c1af8d41086e00c44e3c0e72c0d00c61d0820907d606944d8835f040a24fc0b180150ce225bc2538d412552050c4e3898b139a18d43aa81e90ffe41ec445884f006248742ea85b0806310dc40990ef1d1e38f4018821f19924db49a38eef1c9216347954e8f93620e843348205040e270c19595a7261e0c7271ec20319a210dc86084032d2535064c58203137a43d40778e111c1237fca4b921c92df0824a1d493f834a24a41df89be834b0e840d2896f0e1e081c10482031a8224fc2004d579d920afc7484d4199a20afc675493f819e034c4ba893f083627bc1db8a1292df034c1f580c5040a003400a8203085e10e421b90f513760cd414b95a72a1e13ec0554345866a380a0d2c3eb28b60d14067820312be0694053896f1a8206840b481a912f6175474c83531c8935061d088cd840a0824b5441a58742081410496a9019a0faca2d8345019e257c0d28203040a0e8414e966b0412058c4a68677028605a44bd86351a820afc71e8d57119a354a71ec6cb129a040408381e9287220026a0c0cf129a0054101801b1a8204046ff81e901fe41ec195884f21ce25a20d2c203040a0e841048163030a005400d835506ae3a3c6a08e3d0202041c6ff8e9701fe14d417692a91d2a06948c48e98abaf0fb41ca43eb818a08140068015040609541f595d72d7658aab43c42f083643021f5c35f2d0e0fac33b866904065ad4b74ce93057e5b0e3858edcad6b033c06980c52d6a)) (q (ReplayFast.packedGroup 6 0x41c393896ca92f3b3c03380410e4e3ccc188949709e63c74a60889724dd530678e8ecf014e1de477194a5a5ba3ceaa4bc0411d9e02b41478ee30ef23c74a48c5830eea3cdaa1dc5351e0550e69e68f32a7bf14fc70a53cd8a663c429dec5331e654ea69b28ef290cb20344329364a6e716e478e53378e463cb2980c7791e394ab695387790ee63cec7718f3708ba119c19c8ea1057243aa953c28f24df1de4771526992e615046f091f9a5ea39328f8c195031e393497a8e74a3ab1c1cb2d518f877e1d3c9cc8786a2ef00b4263926ea2af131c9b9514d8016001c0bf51418c9a13dc2fb51138d6e536287ac2f5266e47c49ba4589882a1622304c4272c7a1824b7550e187721e52482c405120942e6134972aa16318cc8a640cd8c56033284dc03d22ad422e2f1929a91d318ac474498789fa261a837c2932e9139f634a91ba838f0afc0e3423783fa08da1b2c42906c939ceafc90b086ef10dc1bb4e13885253ea17cc3e305f128360e5957094130fd4a8c437588520dd2500c0372559275e21f96028f0f10343c349d587664ea24cbc3b32a55259620a957285e310a4178400184c600024acc42b2b2924cea65879a919b159c2f296128f2b450431f479399ae0d9e1038209065f10d42004163881644ac428908128660bb40b181e5065e255470b432f83ca43d20b1d12b10a24204334867b065e0d9c3c983871dca1d4c79c81631ba51e4e21d840b0bfa271a197c79b065e1e5a1b3d12b10a24204427883910523b441028ebb084a110c17686710cf61d9c1b38441214e17f407281650a6e14fc2dd833712663c4c7828f1f04aa426c259921486cf102c4e34331840e33d410484010406106c00e895913aa115c06e42ef887e10ec4ed89d708165c2442890812866277a00ac32f1e6a0cbc00a84551d95005619782051d6a0fb400a801f088210ec3c88f3305de0cc41b183691dbe39cc0bc81a3089e18b43d1433188422804205844b10a24204a198a0885df0cbc3c88f330876110421f82031d3a081475a842105de3b7c1b18a0112ca193c50681f901090bbe3d183a1040a3ad432789db133628044b4836706d2105c31482ef11a64394042432f8f2619dc3348205132e3ca4768830f086a10ec3ca832f0e160cc47978291119a2702197c2051d760c3c3ca8f3b0d6610d44cb8f2904063a8c15c832f1e5e1a2c19b93010522356c4669350932f3b441018ea3040a3aec12d830f086a110421d87951e76265c6ad802b1c2639f419a90f50572385c0418105100e3c4c96585331e09265e102833721ea0a3c70b88cd11fe275c07789969cfb080c75186b3002a007c02b802b1c26024c8bb87c11e0a20448fc876f1cee3c7c2dc81829c2712f42678f050a663c4a49bc96913d2003400f9113126d007600e899e9bab33d48604ccfa1723ae24fdc409084e18ccbb0844b020654da4fac633217e15743de49e7887e10024d2c6150a7217124c9c4072a21260e3f8897b91364f224bac40f1a25238e20294ea865f19dc334870883f3105c310906f06b25582042c9e90c9e27ec48e81f9010a34920b1c20504120e841e18163065d07e631188e3081207e4aad958511a6237446f907b11022164128970913ea279c6678993084e18cc72581ed20da016c088908a92bf07c4428493387860eb449949298e8a384a327c64f125219a4006801f0cf61d4c0a090868c9f24a44af86690cf61d4c2f5862b11d2421c0d193d30c9e467a4afc9290cd219ec3a9867112be1b6431588e923be1c424afc5eb0cd219ec3a986e2925f17c48cf4929925e24a448e495593be2694077890a925324a420489551d3e1f6438089ee92ab24a43148409084e257c73e844d10a242044aa878892bf109421186710cd219ec84990a70ece275c3a98dd529ee0c44766492987420eb41e083b912be10244fa89e711fa424c49495911325257e4af89bf136a19c4334820504060c9cb59495f8c525baca56842711de424c47f492f92be25d41dc892e92eb257c48e832f2a1642524afc91d2aba23f4aae808492ab424c6e9491d8c3a24741e1840b089a21448408954929b5b4c12848cdac0a3cea30ec9750c3a2594205895f21ca237c42c97088c3b19a433d88cd12f605a4870894d084e1d4c4af83b90e9e46244c193b30bd618749e988e90c9e4f328c4c62121e3102c1dc94a521c94386466947712f52336466909312992336466895f0e9e0e842058cb910a242043c489758c4a25d2664d0f104a1233631a840b119a050c66449c18e06270274fd62908913a562ec875b0efd377e0e58dde9cb336c474681871cb1333e21c8205041205d46674e8fa102512273ec4270846265a725c6330bba38f6310863e9c2704848434dff8c4255826efc4412181376e22493df0f01267e21a899e9bab1d3c4f34dd38e9e264a4f7c74f13dd03362f780cc9b9f1c0c4e444138c7e43cc2094dcd89de13e42ca4d41ae6e39f24cfc99f1a82272638089c89aaf19c433486da9a831c0c4cfccd721823504101820522c219dc4cf4d418cd219ec6a097351369350620d8669001a007c33d8dcd08b2463c6ab87531a81373633b95a7133f267c7644d578836003400f8459231e37344df957904061c3c6ab4dcd8cd219ec3a9820323a9350610191d512bd0076103820908320072692c74f11f933be38482e89967) (q (ReplayFast.packedGroup 6 0x134771807b29223c9a026cecf00f63c9c02686a90aee3c0a026cecf009a3ae413b826f1d4109de014804d1d723b3c13b834d1ab201ec793846723923ccc14184eb0b150a0e767804d1d7209dc014834d1ab2119c8e48f3300f63c9c13382831bc24a3c99b446780f63c9c1338e4d005201e403a8f031cea12f450387c321de135a1a6c04109e606cc99642838506196479b42839d9e013475c8277005201ec7938e4d19f2201c3f1834d08ce0a0c6ac4467895209dc25e8f03250e496446b923f1ce90d367268cf9101a1f140268eb91d9e15f46ac8a0726ee3cec73a818508ba4a12026c07b1e4e39340268ea104b60d342be8d5900ae119c0238de10cb23cdc67c8807101a1f14b9292811e223854965943a88cf0134750834d0afa356401486851bc2125c02b807b1e4e096c726802919f2201c40687c52e4a3c44275846723091a160268ea100f63c9c12d857d1ab2015c0148ecf1c9a196479b8cf9100e204411f82ed1e761174b198f2d0e523c4432693688cb3160c014457d80523b3c279920e869b013475080291d9e0d346ac828f05050d3603d8f2704b608cc02b84bd099e3c0c78885330afa201c408834d047d15f6a4b802889af33e424bc5831e6d119e0148cf3195a3cb423382b9057e378492486612cc644a42be85b3094d119e03d8f2704b6393401a82330106201c408823f0a660d3629a8956850712a40d980b0809b3b3c02686a50505023e3948f1080533b3c03d8f271e3a125c771808f00f63c9c76780291e06125c77185771e3a119c6ac8e4d19e21a1413384d71d72015c979834d0f82050c40881b704820d7c1e9845d1e75135e03d8f2708ce35641338ecf00523c0c24b8ee31c9a3c740ca84d1250e01e413b81b723922bec79984d70b171c9c78845778d561a9c75c8f3300f209dc8e4449780f64c0479340299c9a3c742338d5900f63c9c268805900523b8c134918b2e5d00a603d8f271c9a3c742338d591d9e00a4047cea1009a1a8c047402987420164354848f032a13440148cf10d0a099c04a87c11e76458c22e84970b165cdc1a68eb904ee0e0c1e844679e3a3b3c03d8f271c9a119c75085770cb23c0c3bc8ee31e760a3c36f845d10de21cc3f3881b148a39d40d3928507ae3ae41af825b24392916031859f24da0d7c1e846df80f63c9c35480410b164c1473a46599e3a01ec793804109ba1dcc9f18f368aef0104767807b1e4e12a425c8f0300da4a9c056446780f63c9c78e926f08ce023a10dd1871d71023e3b98f3680f73b3c2bb86971c9a01ec278821b011e356467d92b0811f39342bb807b04363c4470a808f0cb24adc36f46598d2e4ce2047c1050052014c12a8291050e09ec7718ea11d7246f41a9808f0f86055c8778e75044247bc32c8f030dbb12dc687421b89e238549a994d31bc23b8c017906f1ab246f436e8255050e09ec750835304351b769a98de10d2e4d1436e92330d7a3ccc7818eb904ba43d203dc07b256a356203dcf1d0aee3854726807d0052065403d918d04aa0a44143827b1dc606fc750835304363c4492284cd19823c0c26d8a4484373ae470a805326a63784ba187c30f8243bc408821b0442087c15c86591e5a08fc8d78956a31b385434b918d26a613b436e92331bc23ccc78184bb2661463670a807d1e2249142668cc124663c0a660c05301221f048b19187265e3ae49098f3280f7393478e8195005215dc70a805300fa001c03d8e7500ee01d47818eb909761ad466091f1248a46328f8c69726a613b436e8de126623cca660c4bb0052014c12a8291050e49f46878ee31d421f0c78890ef26a633049b68de1057e3cb203dce4d1e3a065401485771c2a014c03e8143036e01ec12a829104f63b8c75c8157004e023c6f09353248901ee03e8f1d23e23a8490b8eb900f6096435d84db15f64d142668f10a42f3854029807d0d7a01e49a28f032e6e491425d9264a3e3001c78e8e152636378408093350b965cdc52445778aee001c0388eb923e2485c75045778aee3a8402692179d9e0a1c98445779c9a15dc75c8817a47a3b3a2bbcecf23fe356412c92171e06136c467853f0a6a166c7998f110d5e1c94796931f05223b8c2bb8817099a4dcc73a52179d9e47fc6ac803519e60d1478892f9242e12ec9ab8f1ca42f096490b52f98326065477194d31e3947c676791ff1ab20964015806f00e639d478194bd1e3a16142c18e4d1e6e061c4b6c11126190d16767896d1e4e47fc6ac8259068a0a4477191f1095212dc2668f031e3a233c29f85850b72166c7998e4d296239d28f8c96d1e4e3b3c1a282911dc647fc6ac802b00ae09648de80950f8248ac8c2d2cb1e0515de76791ff1ab200ac12c8057237a02543e190ef268e3cdc3e0916319e6166c8c285771e0546f60cc81931e3a1614726434592da3c9ca6084db09e24a6c767896d1e4e47fc6ac82590056530426d8f0309e23c74a5e8e7525f24cfc726811500ae33cca7487c12e4a02546f0818523e246f48d8834502fd53a6767896d1e4e47fc6ac94c109b63c0c97c92caa67f3b3c4b68f2723fe356412c8f1d00ae4cfaa60c96d1e4e3b3c8ff8d5904b24be434b8a7b020e49246f054978b06393467c8f36a5f31a5c25b84cd1e064ce478e51ff80ce0a4c97c496d9d9e25b46f080b923fe1ca4796496d81ce33c4a4b8d59099e) (ReplayFast.packedGroup 6 0x3bcc3488c031c9a3b3c0248ee305221abc4b98de105b602d4a6d8332809b012477180011d72015c0148ef31e3a013475082591d9e0a44a698f1112e637840318f3300f64ce47818cbb10be0bb479682db066501ee0008eb90d5e09640148ef30d2200b40fe846b0d261a547968f3721b61b9442e8867114e1ecc3a5822080c73c740248ee300023ae40268ea11d9e534c788829100523bcc96f8f2d0dc2436c272918510b9013678e8ecf00923b8c14586e11e7611748b3404980023ae402b80291de600b412e804d009220643e288712936025478e818d1cea47bc131404d80c63a840148ef3095212c478186bb00f501260008eb904ba015c0148ef3005a012442e88670f8e526c04a8f1d031a39d48f791848093012478180631d42000475c825d00ae00a4779802d00fa013470a81030a663c449228093010239d432d815708fe3b3c7268519050e0e44796408180023ae402b825d00523bcc02680491e06040c0318ea123de3c749128f370102393460186891e5a3b3c16a926281034d7c1438ece809b012478180631d4200a477985351e223b3c143931b1bc2146cb91847d1e5a0e44726404980c63a8410180011d72097402b80291de600b44489375243a39d4176835f010221cc3e3949b009a02540498f1d1c9a0614024811504364644a64421b80c63a840008eb904ba015c03e9245020613dc8898ece8103000410d406380c602043e18105a1ee041213bc53504c7461c781410580524ea2081ceb91e66255c9a040b580523bcc0008eb91d9e015c016897321b63784796804324c63e2c799933d1c2902060008eb900ae00a477980630a82393412e802d29365cfc78e8e7523de3c0c0008eb926264d1c2c38f3680c7000475c825d00ae00a4779802d095212c426384c31e063c7478886bb23de14d473a934b06c23cdc9a38807102208ec29989568003000413d8ece809b12c4b97400180523bcc0268e4d00c635640818ea11d9e48f470a805300023b8c9a18540800300040818ea1016a018c6ac804d1c9a02041a294ab1cea218c79b81110fbe3412081cecf0206018c6ac923d263638540808de08207000405a80631ab200a4779804d1c9a00dc35e8ecf247a385402981030f8643dc87783451dc604149b88ea0820b098c65a4103a6860242000cecf009a39340148ef300c6356478884c3020a040c77180011d4202d401b923d263638546f080530a36024450087c2820b205c922410380c635640408e7500aa00a477984c3016a0134726803701221f0c87b92c11e6e040c6f0932326ca3a82081c029252e3bca05ac0631ab201347268193030e3b8c0408e7480c700a4779804d1c9a00dc98e806b1d42522c17680631bc2205c70a80b7015e3c4428d81031d9e4af479980b501ae0afc7969485095213a427f8f02816b1f2c430872525563cb42549484815f41bc767406380523bcc98e8ea10d2201aca4586bd2b8a10dc1af804d1c9a00ec05a80af247a16041898d2125f64afc0548f03095213f40af8f1d1cea018c13b40b589f65342057ce1500763c4405a80af1e0613a437040af9cea016c0148ef3263a3a8434886bd2b8a0d7c035804d1c9a123c25582771e3a13f44b18105015d09deb9b88be820b013472686bd0372041427e91f31e6d02d601d80291de64c7475086910d7a5714035804d1c9a4ae478184ab016a4352082c0291de612ac96080b590ba458c767923b257a3cca026c04d0b3602d46ac898710123c7484d9736816b02d465f8ea0816b02d473a84671e2204147718ecf06165292082c0291de6130c0c6826322f502d62338f110d7a081408a808100ea093c7718cbf05da0d3475084971e0647bc78e819904ee00a477984c3005a014c08293c1012a37843e080430f9a02d40114497997e3a840408ee3069a00a477984671e22130c016807d040a0164934924501264c543e14467809a1af40148ef308ce356437084f709c23c74781973700b20204771834d22ae44c479b4467809a166c4c384fb10123c742cc9736809b01347678f3b08ba49c4848434580523bcc99d94ab1e3a489479b430b86163ccc39286631e59013602686e080f75364767404d809a356477184a900f63c0c2728f1d197e0d34750881700523bcc3488d5903323854029936e80f7205c771804d1ab20d34254834500f50d361318ea100924c221a2c04d1ab201642548ee300523bcc27b8f1d092621ac43990f70f8e4894a498f3726be3a8203dcd5900b200a4779802d248a4984049404da1364c747508e75009a12a427d84e91e223c0c031807a84ef205c70a407b80523bcc249886b21ee4d2479686631d9d013601e92be805301ec6ac804d1e4e00a49188eb8805300a40268f270b0a3c7403d8d5909ea09dc781823300ca1ad41a285991cea5cdc76791ff112a255c05881ad09323b8c43983612e590d160268f2700f60a0e6ac82931d9d09de03d8d5919f60134793407b80520134793858500f63a849a68f1d1dc61634137c7771e6d01ee0158029009a3c9c2c28f1d0d2e012c99a848d1e0613b4788807b1d720964a5e86b51cea1b7470a806f068901ee014804d1e4e161478e804b266a3c0c2c68f3700f63b8c015827f010239d40c78ecf247a485c8c6407b8d1e00aca49835504c64d9a026c0290b1a3cdc02687731e3901362c280298052)))) (q (q (ReplayFast.packedGroup 6 0x1c2c47b87030cd219ec3a98d2520cd032647e86710cd2095436d86d3077a3fb205ac2070406107417440afa14223f2049c62108e502462b385e30b91023e0c8818d1a9d020670b80c91bc501ee2bc848b2975018e885911680af4964b6c4049871e0e24200402980b602dc3e7400180523bcc0008f27009212a425784c1099213147818f111ab23c7402b8ecf00f632bc667405780023c9c0148ef3009213246ac84c11e2212bc78180571d4232bc767405780ae3b8c02484a900523bcc0008f2709823c442578f030122131478e84c91ab2018c0d481af1cea39348a8880710224c9475c807b1d9d018e02b8ee3009212a40148ef300023c9c2608f11095e3c0c04884c91ab201b42628f1d1d9e01ec75c925d015639340059151100e20449928e750b7214d4470405780023c9c0148ef3009213246ac84c51e3a12a40d9920d1d9d01260148ef300023c9c0318d591d9e02bc78880490f8643dc8aa92991e5a378416d870c809300040148063009202bc2818f111ab23c9c02b808f0e4e3cca02bc001009200a403180af0a0614246ac80571dc63bcc79390b91cea16e401680811e225d0470a80952e4a06140c98de1196647e202bc0631ab200040248029015e140c76780571e223bcc79387271e665ca400080490052018c05785031de635640168081012614fc92240af80c635640148ef300023c9cb9480631ab2020402480011e4e00a477980af09be14d424d849d1e3a385402992772e4239340c2818f249e39d2057c0291de6018c6ac80011e4e3c0c02c927f2e4e21aa047c05327bd018e76780011e4e018c796808f010201240008f27005202bc77940639a123a8405a8f33257a3ae403180011e4e01244558f370ee63c742738262816b000479380291de6020402487271e2202be27c92ad1e39020600086d31e4d01260248d5900523bcc0008f272e4e0202048c0011e4e1a9c9de408180023c9c3698ecf10261f0c0248d5900523bcc0008f2701023c741b987791e063b8c79d857708ba015cb908185031e39d494383d31d720d7c120405780ae015475c92871ce902063e180291de601246ac802d1e7602040c2809500ae015402c8eb91cea24b478140818f8600a477980491ab2000479386cd01023c0c0488f330e4e3c4432685f70b7239d485c92f11dc502460148ef30092356401680011e4e14fc70a97412799020643580291de6012424a8d5880933b3c0008f2700923ae413c92bd01023c743bc8ee30f3e3aac1be94fc8103012475c82731d4209e4035809080f7342c13c93332c9a0c1c92c835f0d920bac70a88d70b3601ac10280011e4e28842dc8e4d1cea044402d920f1dc652240c4834302b6008c3f2803f21de4544750404980923a8403d8f2d1a123b3a03dc0491d4200fc0008f2700523bcc3948ecf1e220a146578f03015a01ec87b97231bc20b4cb31407b80ca21ac93f404980023c9c0248f0300f63cb43948723287101ee0008f2704b63b3c0248f0300da01ec3798081015e3c743bc8ee31e761174605844d0816427a057c0811d9e0124781806d0123499c7268091241e3b8a048c0011e4e00a4779886522a102060008f2704b63b3c0248f0300da041403d8f370d36204c14792a71dc63c743768e7525ce5b9203dc0291de600047938773199a1dd478e8e4d1dc60a3c933406380523bcc026d31510d5012676780291de600e40008f2704b61a0c024828f1dc60134435887321de206c11083a9243901360008f2700ca49fa024c0651d9e00a477980011e4e49fc01c825b10d621cc877881b01064dd415c92e08003000475c807b1d42018c0248d5900523bcc9b2885d22c60134274826280f701246ac807b1e3a13f4026c04d0dc101ee0408e4d269a01ea040c0491ab202040578f10810301246ac804d26423c0c03180011d7200a4779918710d643dc23e85190a363cb41178de080f73b8c026935f04dd018e9a1804d850601260148ef300923b8c02684c709863c7478894d31d9d01360248ee300023ae40148ef3009a018c03d8e4d01023a8434c828b22d5020602b869104b2300a03dc063009a012477180011d724d347508ecf0522020403d92df1e590206148869522d501ee767825900523bcc2e7805719e63cdc912917721d621740c2818f05720afc4088e751bc2045402181410666075c0ec82ed061e0c142c7823b080215a41af811680c701340248ee300023ae402b80291de6018c7968ecf00f602049a686690d2a3a8479b8259244a45dc875885d031e0afc4088e751bc24bd408140819e66018c79686e500523bcc34480011d721abc02680491dc6015c01681fd08d633c403d934d1d4209640408f37244a45dc875885d10ce063c40888a70f6608fc120873504420bccad7883b064102060248ee3052219b203dc0011d7201340148ef300c63cb43448e4d0cba21748b1805718060964750931b1bc200b40ca88670f8e02440808e15020e09dc788406380023ae4031825900f5018e031807b9d42088c767406380023ae479986af009a0124771805700523bcc0168cf30d223b3c60182911c9a018c788807b1bc2460470a853506063c0ca5e8e750346020415c931322bd0206037833306720bb41868457047e100440c92d710e25c1203dc2db00860ce419991ab0862547c0704063809a000475c80570052) (ReplayFast.packedGroup 6 0x187608b846b08de1c04312840b2866187446d887f0a42153c483466d8da2134a233c46b08de119a334c70108d611bc2a789088ccf4204bb445c9881618942e44663a16e0ee4a85465d8c5a107483c865b85de113a30ec40b0c4a187232cc48728f1137e0ba84de8c9f0f744ea461d88d611bc2aa85c98e024fbca19459986fa22242d5458ba8161c1c2bec8db10fe14a22bbca150a8311ac237855508cd146e31686548a33070c238846f0c1a20140f545038abe4a7a27fc56709d71d948f144e78c4a1396380847289bf1d9489c44d7857a164c3509478893b1bcc8744497abce122e3c791e288ff126c77c447d8c4a25da233c701121111463d08652889317bcb77443d86d24d421fcc691098e4dba1fac78f06490ed62ee96d48723223c23a438fa1e625d21c4c42928410df6237847110890dce20b83f886cf41bc6a74361875a0ecc1d48b1e869b102ca7795a8868b159c02185750b9a02f403c80228663095c04b404d80ca12b402686b086370c9c8ac431382d617f200fc039003d0c3e011814101b20782186c41d23290c2e1fa90c2860f1574a3643058dd25992031c03b00ce464c04295e4801b003403142f3801a24ca177c00d25e90bae00692f6857b0034a6542b5801a10f2007c00d001d0a1e006831a850b0034a664283801a4fc213bc00d0ccd09ce0068af684df0034914416b801a05aa133c00d219d098e00691ea847700345064221801a46da103c00d232108160069182840700348b94157801a52ca099c00d22e10376006910a815f00348864085801a04ca018c00d0cf9008e0068022803f4d943489316802b0184910400d801a09546ab8015001a08141019160803b00d44b6400d801a005433b8669127e1c2c6e78ec8801b0054006899f08321e4a006c221015e0074018800d003e05040428409002a080c7488e3f06a60d6474f40af8062005449b4031806227a400a86690cf65cd2018c01d006200543388669040a080cb59861d08120e842248851210242dc042401d803a0054334867b2e6a021200ec01508420072018c015040e26e476880af040e26e447a80310842108c06e82628063081c4dc80311362055c11d4031840e26e4205844b109e00541018e9119aa0ae40188843057a1c3c764403191ea00c44db833d1369098e01889b68477102c00a820308e6112c37988512d8e245c20e8952840f00541038203133e08ec20c893f05c603144a986f32af108ee00a82070406495c4cf422f8bba450a111cf4104463e2412c8db28447099c12d8d64844324744b4421b8e021f62104cf2904b63aea0fcc3bd239906964d195b11e8609847af41918e0642120b1c44d213a1e1a0abc6251375041683581452a8503760e4841d218103263199510816b1d3cab040518aba5c2a00dd4050899005600a80510192006c057c64f0f45006e00a80c902ae02ba00ac01b019202bc33b86710cd219ec0e4841d0e12005450987012182377c21f899b1986276c0778e10802b006c33486770e1202d4062841d039202bc06e840b1bbe430421080150896214442a90810fae50cc4e389df12aa567ca5740dd803610740e4810480a3006c06480af00a20374327815792d25a8c50940dd82361574789896f01ba26e419389db123652d44cd40dd9e2625bc1018ea319ea081475d8209123a058c17790c1240a0b646f180851e5e087c06e81f9100e0e842118811089a08f442a86ab0d5e4f52028c0c9003619dc33481c9083a1c24028816305de4302028d4ff1425006e00d80510e0619a433d8753034a3ce2028c6690cee1c2c797401b81921e8c0ab819100a2003400d89bf034a086c07091e8843704844e481d683e3236446f883710b2501a0ebc3b9081642848ad83e321b9014633486770e1602bc33d87030ea601446ee80d313de3caa0c8c0c90cd219dc38589c30e0619a433d87532df627a20abc0c9066a02bc0ab864f0321055e0ab8191938652b44b44157923a52b44e8855d2ec2055a0adc62b2851032606484190836116c22b86690cee1c2c1018f2f0e06248c06e89be81930d9c06486770cd2072c0ad8ceb00061c2c196898882b7072c064870313160cb4a5c81cb131219c433482050cf6080c92986db1ba61d4c792415783ee262a064c6690cee0324194870b065610d40578031218233d4675845d0e06270466d83b11361045e2af87108193079421a80af0cee19c4334867b198603240778cbd2181040e2fa96ee819319dc3348205040e080c198845d01922794310855d0c661904b85889f137a1f5c19689b322d201f408780c519dd03263d08330815f02bc064890108a2115c22e8dd4819302bc1d080c90846109421388ff11f623bc853920b06220e1c75540c98816111c42890812866242a057c0c91202040c08b80af0e02242a08bc4271bbe23ba081c0c9020623f447b8703066a19a433b870b1202082476e80af07460edc21388ff11ca51d44774103820623d406489010816080c193841d11f6247447e895f2255040e06489010816080c12a83390206107448e88fd076a07c4a9c41038192095419b8103020b19c4334867b041210fc15a4103840a080c6688cd304ae336a064c6710cd2081433d82030192116c08188f506ce1b6c3a98d2524a6347a081c6770cd20cb438588f70e0633ac1b340c98cee19a406488f5065a)) (q (ReplayFast.packedGroup 6 0x146408b8949141e0ecc00d85df144a261450d8513017a1d141a64513822e14644a480c1135e283c1d981450036177c5128985039218bc2b3861b0b9e11ac23683d30a2602bc24f8ed48a270044289911722723a0424282bc8183146408b801b1292177c5128985039218bc2b3861b241615f400480c10c750d36364834c8a33188428c866d0aba196400d85cf0bb617444b8897d0936159c9e995bf028605a44a7848112cd19b628c88ea8cb3146400d85dd123d162625185c68afb18bc0b98133015e196228cc01b08d611bc31085190c5e1774498857d21ca46fc22788db018a107443f892b0cfa25022bec6210b9e11c423789310bb61744872893d128a234c36e89250386558a294c7030b11146600d857d0e8a1464310846b08de077ca2c8403018a1e2446d887f0e0214a22bec5190c421744888944128b247840628a19139e1c1c2be4519a88228540ef8403027618842e7847108de19b40e18633084e14644248143109e59040dc466da8b203140ef83ed2222188438594710cd91c2e2e88a288ddb18bc18646df87460d3236ec567026e04fc31d947f026657f4011463b8ace18bc0e481f3253a49d409940bd8c5e159c05e461daea218fa2c5c5531221078e0f1857c87c30314b7c41e38e0e274a00dc3e103c6006a1f3c5e523c50e7e3b288c90a72173205ec5e50b25006e08b80bd1466006c50c83e709b626aa00dc1171466006c4fb40bd817a0f9c05e839f11e21884235846f2416429c30e80c5017204cc06d890d0b1623e230ed1bf088257e4853856728fe02ba1cfc0bd073e15744ca86212e9d0e7e220827308360a12139c273022e1e8a139c46d04e6482a1a2c7a30f35006e31083b9003502f63648117068a26bc08b80bd1436109c08b80b513f90d1605e8117143627f48b287552ab102f63648117086a106c0e4862f0ace469c0ef92c521da186c4fe8949024202f43a783bf015e4f6419d833d141e1d944648177073e0d144d245c98aa217222d5c3e7135619d444d88a521022164b9e912b139e44544f04599ad4e502a23ec64310ee22721f0c117130a0f844a783e78c6618721f0c117130a0f842a8897687c30f844b581e312fa045c4c28643113222944148859214e039c07e895b089a5c3c38988c9075a259a1f0d2e32416078c4be8117130a11b4475855d220a005c2dd85c31df109ce88185bb0b8640ca0f1c11708e211b40f189850c6209cc23e894f2416050c2d583e711120f8484087890e9e258223ec1e3038609cc08b89850c6211c4237884911a643944b043e783c609cc08b89850c621662139c47d03c709cc364813b2882078c31883e7121a1544235846f0c76451c44d86dd11f10f9e31886c908d611bc1f38a150aa618ec8a3889b138a1b7643e841d2896148a1f3c63108e211b471e83e71132226c443908125ca1db4ac241e3a88204ec3648117123228bc08b8a1b0c5e078c2be87072222274a2bec46b08de15f4b0d41e3822e031406981e3083a274a364c1170c421894517466d88d611bc4c6858b134d18760e1846f08e2188497644f38866098a139c273022e25243108117129218c4336861d09e62492336c117129218c4238846d0b56222c44e863b0aba239a279c47108de070c97642738cda051c139894f0292259c21c95b887cf11c4237863f07ce22641f0884884e719b40a4814709e618c413986c908d611c4237862108164bb41f38cdd19ca06242c28cc48d93050c4ce891314051af63108cc921c90f9e238846f0f2a0f9c9764273883646640a3863108d611bc13989a70c5e187c87680c50cd21af2139c14304e64b0a35ec63f2ebe148a139c27300e611ac2368ee70b0a3be233ec7070a5119b6279846d08e218c42d5888b113a38f2279c117130a13cc4d781c30c6a051c08b867d145d13ce08b8441050a10744e984db1436246408b94e1145d13c621c828489b7106c219828489b313c426c84dd09b636aa278c4f31b2a13c46cb44f389e613d48164669822e15444d7461d8286482a2bbc23506e1045e30e81170d7a28443348a190aee24e42eb89eb077e1d3c20886d10f0623148409433142915de30e86bd0aee25ac3348a19022e284488885f1138a27ac8cf854b0baa19b43c3908110e915de30e86bd0aee240a35ec7a10c561954329913d2d7214bc235846d1dce33848bc46a98a5a15d2352c62d258a072489e87a1285228ac29785748cfb18942cc466d88d611b433646698bc61a9c30e8117142219f4316896b0cd2285233ec6a70c3a045c50886510a961b4433e85df1272285438084670d4a25ac88889c48d4f1e84a0f467d88d611b433e46a588d611bc31293ef28151a3e4d3942512811666238846d0b311876353868f0c3a1134428885321021edc35289410bbe27c43a7959c8d4b1a9430e89f10f0e44444e546a78c3a0ee44f846a58c3a25dc35296530a2e11344d38a0b0786424c4a046a58c3a2434347855b0da225dc235846d10a2215443c84d30baa1a2451446a390a25c2234dd5eb0db114fe853853f2cfd1a3e08b861d14391a2684087f12c1224a484a4685891a23a20b2d47302ca159c3d542b5883a41e406c844f01b60ad2341c74f077218949d9467d9dd63c549158ef88cf7010403680aa8b9311ac23785c88cef109c27346718c5a1074007d07901b2113c06d8441001d) (q (ReplayFast.packedGroup 6 0x108c5ed437d8aba0ed2064c5ab022e162c269840b01920df2269c62109a6317a2d5c11717c62bc45f585530769162e5988b190a33102c064449f93f6243a1bbc37716763214208849f08620efc3a785192aba10641568b9d0392144c20088d9067620dc1ae851d8242507228ccc850e9e311c3819419182e0cacb4a449f822e2fbc59d8c85082231ac077842d093e311caae8b9d194a50cc85688d30da641ec60b81e7065a058c410449f98d6045ca238ca486ef045c28e85190c66127c194912706ee2cdc2ae84818e02345c23fc0e70a550dde2c58621039212041bb847e893f18cc08b849f022e188431985ab06561574028864117ee49c444e87550f6e0f1492a45ab8c42162c0e4863308621404240805106ee30ca2c5c6330b16106419486210aba190444d9081219615f22c5c633093e1884319805116c61574320889b0fe24ee4614457da1ca2df228cc519022d147608b85190c661474633971b0822313a28ec91b022d14662ae8af10c425bcc44d908121ca2f421bec6211c96226c840837c8a27104421cd43319490dde31986210aba190444d9081113241ec028841b08720ab41bb80e71a2e07b438083db0f121d3c6404315848a0c5407393ba890305142ae848089bf42fc2ae910e89a703bc21685dd2919127e0288b0a88ff1884725889b276a31c221ccc29070b1884ba88e4a86fb439462743459ee257ac36d86930d2a1a5c34c8f731eea3db479f87010e9e23b2189d43f049601d496141b18c5a4dfc227804308720c4c05c908882c710bc1e48500822f0d1455d8163022e297a0b1c1b114e60d1455d816306f90e063c6870501aa4e841f2954d2ccd0df6564834515760df454e84250a32024a1bed22f068b06c453983450506297c24f83450f4206c4539828314be10641c24345836229cc1a284db14bd0d16564837d149206c453983450866098c005800921262acc20b8603158a1c04a1985512af2236446e8909018a20dc3fb888108f6582432181210b9e176c560859505d61d1402781bf04160e84b4f8aa886fb061420b8ac9259a2b14a19855127a10d160d88a7307022b241be8a5f05062aec0b1c3452416429c524865d151e2aa41db816286fb0df455d811789a62a3c0d88a73222a045c23f44d38c5206c4539834514920f0c294437d86fa127a1c2c8f327560cb41c28a9c86fb0e0456481b114e610640fb8a9d0f420df44794381958a5c6c2088aa886fb0cb41c241b189a60df431981b0822f105c08b437d89a6137c0d8cac90a2607241be8abb086a4e043d0947b03625044479832d07020f52289ca5f0c52144c55d84270a39150620b953c8a3b11cc28cc7011589144e26987a10a264eac54e451394be144c3d084d30832570c1c244df89be146452f944114921884725889b2102439455444718fe2420423844df9576102c26f4519882e137a1c2c4350f3629fc1768463070a3aec11a8ab30796144e524955d1551134e54784d31576109cb418aa889a72a3c38184d3159218cc547841509bf5c6c56244d38f42595a24fca8f12962b1223fd5ab153911f63d090fc88e3006c20b86292c120754a198111005e4caa237d121286d11b68ed8e9088d7593c9e4437d9552102c1dc8cb910a24204872862515890d160fb8a9d21262acc1d6840b11aa214408bd08128662b12060c5950ad259da00dc46b214e0d1406081170ba224441be8a1908d6006c07e89e1093e28a21a2c46b088251c423581170b9e137c06085dd06fa006c49c893512820eb4211927911cd09ce4d29124822f0304236863106fa045c50c827308d5045e060846d0c62045c2d58910822f006c060811706fa11ac22083450eca11bc32188a510b2145c2e48a0a88df03042e4811706fa11ac22083450eca006c06087550812282c1d6842329021ca46ed446d8036030431181c108e211bc97643b587860ed2235c5130a39119e21d876506890df61be801b0182188c0e0847108de1464976863108d65094233446b8182006c311847108de070428c92ed0c620df4289846d135611ac4d085ed08fd11ae060846b08da1b442ab847d09a5146628c851306fa509428ec63b0035146628c84678182006c514858b08cd0df600d80c10c4607042be854106fa226c28e86408a8318342a0463b934e19a4233460d803615f4aae89f08afb030400d855108cd150606086310a26006c4a288e70a821a3a28ec0c10aba243228cc5d10181144e00d841700360304311863308de11c40e0884711ba530c00d80c10c4618cc2378471038218343fc81d506fa226c320851d00360304311863308de11c40e0884711ba42dc4f842f38e360bca275c4092ad1127e212959283c70cf41d487be8183045c00d891913fa42dc46e87f712ea28ba00dc519022e261400d80c1146617644a49441143628bc3649459222203140f1434d8f46046a060c1170a32261431781c90036173c2b3861b018204ec8f094630d4246ec2e2834d10da0fb429c879e869b045c28c898501824784a3186a12376159c00d85cf23c5030628c81170ace006c2e789490bbe289427581170a3203044d781c3003625242ef8a25130a072431785670c36173c507842b028a0ecc1a6841b086a144c09089fd067a1d3c208835d106620e4421832105461d5420094670b8a127c88c45138a32045ca0e8984869b) (ReplayFast.packedGroup 6 0x10862738c8121424444272430d861a16ac5c7430d993631e4208862d061906ae0d580290842045c3a584390cde5a8c3d844398e4a139c3d88b98884300a408b810d03562e3c64d841701a242b42aa93f50d961b44369847b192e303c2fa80a708710c3685686d10206325a0d5c1170356108439a41ab8052045c62f8c790e9e06ac61d83352d2d06ae316830d0ce2326c0628be30c4a1c042aa857c805300a422181aa805348bc014460da3123202014c029035604346358425022e18345ce959319491836888860c805306ac08b80290e4a1f32014c1ab022e1cd40d58117021a1f4c3d180e500521ecc21287308fa7110413187cf883a490a3e6c621081615748a284e717d51ece3318c4e8e63102c2ae87131bfe112c42a88570f72220439887730ce91ec63318c808903471c4504421a22204320d5c1ab0f62043408b848128821082289c55b2c4d120608b84810a26157408b81f70f6618cc5dc94ad16991ece31086410f66226ca36908121ca30a2240c1170f9a07dc19484190c42157424090cb0dba226cab544818aba2d345cc863309011f3619482ad083204344a390df0f971c844eb89788f7b20c43c947b380a22d8a3d8d22f03551eb63108f4b0c811c3e2ac946c8d9345a43d895d48a27510408641c58c661ef485f41ab821a045c0e281ab2882144c210cca52d462e720d5c433021a045c3d690932a5e06ac7618f131d5a117476b86c9065a1084387825704be3a5c78487b18d3257b2387cc132d462d4a364c70d09ca3c2a210c4330842098a0d5c10d214e039c849952f241610cc08b87ad0ac2098c29b8025014644eca7b90712a0a1c24a2081ab0f62139438786c8835706141e781ab08ba23447628ea521fe3514b6691748f63106422f832d0f625a8c60995ed2ba91ec65b88b9916a62e1c3808eb28a271ec4289891b0db91ec65b8891b16991eb62ae95a089cb1c043818c42884304e406d9718838b317c64d94472d4630ec8888b8e820b109c082410d838a03240868117166e108433b8af088435384585842116320ad4b518adc8843189421284e4838b0714210810c8e971d2c387d4ad2d46310a210c40b084250cc62187871901071608687b10e1e045c3e587ad0c521b740e284270f65134e21384d28f97045c390840b0f96109c2118beb17b642b4b4e86d317511f2e9388755087e0ab40e4841d08020cec205844b109e214483d883509ce2fac1e18c81016a1d3c2fc88c706ba062c0f547b3ab2632023d8c1f70e1d1eb62058b99286610861e1950a856b18b415a402988422e6200dc01b00511eae00d90768e93006c3a44237803608da3d4c01b0f59001600d80048f4b006c3d24793803621ea32fc01b0cbd1e3600d88a68f13006c3d8475380361ea23a5cb9929c22d8a387c10d022e110c064870f0e6b1c3419a87350c4a1c04a708473084a307a39ad4f518851c3e08b870f0cde1c94205844b10a24204a198c6717d654442fc80b519011c96213842517891c3e31481172d460714640466f8cde102c2258851210250cc32c8b988cdf10942118b7118ae172620e81b08843102c3128701278a11cc38984210f390436064810d166211f408680c916622c6408b8b370d4a2b7431487010aaa172457892e301ce0f7c389913c8b9303442be410d821a19bc2e4467d8e0257fa337c0c908fa045c33e851301921c2c36e811701de44f438987a12d4619bc0668ca08e1744f4971853702b51b76b518bea8cfb19f4064466f8ab619ba33ec1170cfa2e62364cb99022e2d8c38680e321f119f633e8b4d227a1e8487e871316e21a3e07783de8cfb4b8c073913d0f421c4c1ef90fd16e10f7e3808555227e1cbc1ef83db2119172608685c9171d19be04486d10fb510e62af8508821b043435280c887af0cb40b1410d819210e4086866f0cfa17bc064862d0872043408b866f0cfa326c3808555087e1c841eb8c3b0e1a105406988ad208242b47dd8df105461b2c3bc83392a3646aca278fe287af1c8464d855503921074839868f24e63eec1568327181e021c1e28da31fc6225c9bc83d68d1f4bac2b582208cfb326c38081170aaa325c36892711e165d1c784466f8abe325c368866f0c9a3ca463c90d7233519be2af8c970bbe1b4464d870124e23c5cba38f148cdb3bd419fc64d1dd5043664d8be3022e317c3128555288e1c0461d841d0afa0314a418121003618942aa842d01de285c63c8411077e1d3c87290ad278a4f6446988db0d9a1b3c38a83e9067e0cf483d88290fae0bdc45481e7021a204c8f3457d81de042c3e987d520f621f49d6955e887307dc064828318be045c14186711876511c64d40c98afa032459d8c9f190a0edc205844d10a2420421c46698c524ee2306cc4729c23292064c57d0192045c3068b310cd22c6488a8b0b29c22cda334c42501261c0459b460d822e15741da860c8cb31074142c441050918ee20e82848c1b15f463c80c9022e326c208855d0c1a44fa190c4290641183638992028b93045c2d5d6a31935162eaae8c788afb03242be84db16762e743149675190915f6064857d0b16136c56e458b822e5a8c59b457d89b6045c2be96a32aba32022bec6210afa15744f14513ad46319a17dc82905f50dde208971a81930ddc0648b3b193e2fbc64284270cde2144840851281930ddc91780c889a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4cb45471d8bba22fa340c133123e06bc23486810e3a1dc40338419284a028c8bf91ad2bd24f6c17047718e3a247c3408067026611a420c80a90ee215fa38ec91f0d02019c099871d035e126c234845d0fb62494a1291c50aba23d49b18922924b019c38e814b0aba248e75695df1dad1f6e234845d123e1a04033807d02661c7407381af093612a44919425238a157477b8ead0fb63b5c923878f0001248e03384a90152052c020803d0aba4c62340c6810aba3b0a38ed43f28ee1c72340c46908aa06bc09985e50d01247e48981ae91db126c2a346818936141cacb95eb248106be34081ae8ee310cca12947707aa117a38ed3330b0201c48e241af8aba06bc76146818c6e1582125c3b3077e30020d7c6370ac204cc23486e108ba06bcb7a8ed71e121de42f38f06835f04cc0d7846908ba115412595db01ce1b84b7a8ed71e1235341348621117e063404496711749092e3708469284a57e42fe94770162092caea855d2b9a3b5c7848f070b761dc400041af826611a4370845d0b364b8c34080b12dea1c740d481af1cd6390c47692bd2c4523b67848ed71d5a23d4502471d9e123b5c3bc8f068d031174370961705a6475c2ae8f0905b63c2c3408e9705723534b25915f101a1f1470580530e3a061436880948e3b1b84b0b82d323ae18842ae8e971a9a0b6c7858f091dae23b445f8723032606340448f0d1c8639ac857878f0e3a161c1278eb6923b469c06c4919a34a446c361928a9227126c2f288a2826711a419684190266438a488c0ab00da15842a348bd844a22f2486c5672932243c05545978bca179c2b3890d0a1e089401d8041007a165c17240c3855e030a487c06900da4f4a486d329015601b42a341e991921d940f4490ba1ca2d9a484c49b0b96584c483c78f2869151e2a3921f0b9b1e3c2e6490389364a42445c2271115228e2a385430f1e492a435c29f10d60a5a099c1330bca09ba2cbd16d0b2d20c614d97172235164e4ff8592826720c423486370266106419683cf0ac2159c22983c92c26478c12989811206228c0e582072aee0894052829b0dae0af2481c3c9079e0cb420c92e323da472c47e86bf05123734b9c919691fb47b4a9888fc8267159c234845307920f3c13781331146240624d92cf23c509be234832d11f1081e2fe816d040d04ce196841925c617f40b6813325c6541c05c826f008e565a47fc56f224215b2099c0a505121cd409980b905c1228ea649612906311a419683cf0792114c41881c90832159c3179073234e228c2279195061e027c44496af2aee100415e82cf0dae0a6a451c8a321f6428a418c469083218dc2b0862f20e6469c227830f09b622243c784a310624f4a356d0e90d5a0b8a47ed65f02f10996b0888fd04be099247ece9b04ae3ac2083cd5b1bc6041c78948fb831a34ca47cc63711ef1584b7a8ec291eb3c2476b825f1d5906060c08d331a8e065c6a748f1a5c611a2477cf1504be3aba476d61705a6475c2ae8621117e3b5c78381991a9923ae9c882e491cf54c4af248e5a1f650fc9f0824b289a56d22dec5bd27a5231e1828708917f2bd40e28ae08e8701a4afb456d8e861002018c56d0e8655dc01848a9867a04acaa448a789a213146c348a1a2de566a438c8711e51225e3899668912b108c2128a94911f46b4174488b856200c2444c5670b8a01dc89c487b8c6e1e8c07290a70aba566243ac637245d21ce35d85ca87371d941cd4871895e3c12437c41116ed21ae34c86d88c3b18cc30e48478bb62ada356c0452325124677b8f09095e12f477480411a9911a62cd856722de211c2f388670952126c8f1961302d23c7c782849110d643dc356846890db121c2824469a1fa0af4234938b1e723b443bb87731dca424479446ad895219fc2428ef5244643546ad81a11c9d124e020925e8923124c8c3849100be3aec3568e17223e3cd2433c63710cd217e31b885e90cf5bd4b0e48658082012c0db4863855a279a430c06f222d217e2b096f51e0d0a7687d829d066d211e8a5884706c30d844134831a992151a1b0c361106121760bb816f0045211e8a5923890630f0c1dc8b1c904f0d8459383bf18d9205e380872e900b177451b48038bba291a05ed479237202f23f3d30926c214123f1c2ad064e0b823edd4690c851f5627b829a8f9b36a471581011be915662ac8d108f970ab4193841d25051e562e787948f671014b504715914a216437c46f782ce1c5206cc0d90ded1ec6036969a8e974804757474181564ca4a80473587ee57e48904731a7c2513400b47258c3e0724200833b0c5e4b145738121285d1c560b080228dff17b401182eb28a511be17082e50d264e3a09bc13708de02ba37ec78910311bde06d802284331bfc10c82c28dbb101c2ae861f01a61c1437b93c90c06149c4428859104e1b7237bc4071136229441188590dbb52741f2963c8d9f0abca1b46c7a3963902337c6cf0dfa1cca2fac7150dee1cba2d5c2ad0f950e2e1c587410d8d1396401810e89a7103c0ea4439a17e41ec44c86331a1906ae33292a2821b106419690c4805300a4086830d0355108636890ac861b1e849d241ab805204340d5811703ee0c3421086dd084e564c3d8442189a610e4389840b08424f142138bea89a72d3433b8b988873102c21083e5084e134c5f590ad115a1b4c5dc969d1751) (ReplayFast.packedGroup 6 0x34cb58456da866105c2088b428a8f187cba9890a8a87150c06880d316ad150ea538a5289d70ca42d544dd885613aa26bc6250cf9018e03191f485d30ba489d44a1881e22a21cfc615073d0e462218390892318b4081448b806200a2234c4dd0cf50c6e156831a887b101c51343f7884e559a1f3c3b31d290d9e49094f6845f188411742e380622a32117c40b045d09c61d58270801b126c46685e500de003426b85c48593229442c912a85331f7c00242898f5a502c3838603272d0a1e06a8a8884ef101cb84427188125a02137d44916ed095e2058598846300c419a916f1da106be12a86c883470a6414f803f015505860e495ce806311a40d78030829743ec13785c6823f5124549409da89229a2033c6bb0b8900c6234809d083210d423180310d5a1e6c118806726fa509408f944104ae33d443388cd02c2069c0a5898e813b11a403394250062047c20c84350ace179ca20969104ee095c04e845f0d92243c0d1849b119a478c051828702c21bfc13281cf0295068e3708270813b179c2b384690832117447c88cd23c602740d188d1245a5a12143d5eb0db641bc34c8693114645fc447409d99ae5b3404e80a3034e23fc8e942718c6e5bd42b088f484af298c527954514f9019e0338031050e11a2127c8cd0ac1052e16491a880cf00c4033933308d21cc446487650d86093c90440678062019c0a582570bca1b8405896cc84af11a421a841900ce117c2b38031023e3b14b6888cd23c60e1c1ea414b80ce00c408f86371472177476285e50dc229ec2ab86d10ac23c22033c56708d210d4018811f08ba09c403386c90b9e5b4448791e3093602a4477878f23425262033c43508ba1b24058849b04ae22fc27e82650296019c034854684af02c424d8ed906ce3abc45182572c5a00fc74c427791ca4ccc46486c3049e1732138c11f147229f42ee85510c86226c840944914ed09be87d96bc806311a419680311da1094e196841927f500c6234832d08324fec0184207a2464d6c1714031806211a4196841921c500c60188469065a10641298289040e019c1fb420784a6081c23483cf006218dc137827111da13e44844271813e11a4af791170ade09c427784f909161642138c49b065a240c2a18597114509beb2e891084a711a41e78031065a094ca6488cd11f1094e12988cd04dd094e1378469065a18dc24d827704e209fc12980751062552c2f2924a84ef11a4137891309360cb431b85670bca1714245878f2a96143c13b829b044e0af213bc4ed1cfa163a103c469065a18dc10380a511ed081e23483cf006247b4112857f000e0cb4103849b11da242448c87d4840f11a41e7803123da08942bf832d023e0ae431b96d10ac25bd442f8d4d1cd63a5c2a390fb094216dc14d8ead0db20004359867f087900c6a3b846908660cb420c845f11e211a4219820708d2106447884330bfa05b419695f9006209dc11288bd0866072ca9788f908020a6c36b93892a3904ce2b383e6806311a421985fd02da1cd411282b104aa0ae431b952f0062029414a80410ac25bd429f84911d2e43ac7744031844a11a421981cb065a106414d95eb11f21b5c15e803107cd047e234811f026644ea12dceaf04b63a6224cc6f723a50fde8a791ad05c10bce35a8498823f047c29b81330aba3c4a174c43505e508a620c919d05c5047e08f8133046211a208fc46907ee047c0998419086a452c3cd871b057a4f2c114966119ea46a2114d4370266452c234843508320ba411486f719ea15b443342e9a86e04cc8a58469086a1064174869d08c633d4433871d0adb15b48e943f788d20cb40998287a29610d420c881e823f0fdc14382cb055e0fec08f471d834e068c02786f6823f04cc234841908c6378c4338e170202356c0d681a7023e0baa356d14b11c90a1e1fb8469065a04cc20c914b103d092619485a304920a1a340c6212de1092e19482ad08321ab20f4c06f223104ce2348133035f10c419482ad0832515c29592710e4216ac07d875d12f2449c13887e319ae1004a8e800b123a464a099c469083204cc0f492ef284a092c96986810a6e06bc21a80172d5e23340b395c9295210020f4c4690266509412592d30d0214dc0d785ed0832117422a96a52952453c20085ed03d25abc00b424b835e04cc2f684690832092c2458909086a117c0d185938ace164c8f144ff82d22332125c46908ba06bc09985ed0c6e24240b381610bda159c8f1878f2a96144417580dd037d04ce34084ff0a6e232412584690832438c09983d489ff06bc125813308d2106421a845f09fe23941c188cc89ff092c2348419086a117c09981af0d02152c38e874b09fe0f523a5c4f909ee5b3238ed2e30c421c742f28ec484971a04234845508ba06bc099824b0e9614dc00b88c91a3a1b2403388ef89f6052c13248bf89f213dcaea43679db23abc477825d06cd1d2e12581af0d0211a422a845d02661d2c47288c9239205dc466474b8d9213e427d8265029601a4484424b835e1a04234845d0a9604cc3a5824b0d0214dc0d788c929922332125c13328ee11a422a85fd2bf206bc340854b08ba1d2c29b8419002e16ec10187db0bba092c76c47db959a5a8c57e474b893612a42cd92e30c421c7445f85670bca23342e28ed91df2094c1d9874a8917126c307848b2be107a60b481e88ee3)) (q (ReplayFast.packedGroup 6 0xe141248277179e0f745f042778642226483d809d0c6e48bc13b4249870a1884190889b2102226483d82af2a060b8ca4383db01ce1e2c35e89ad049231321c2cbeb070a32021b3c60d17d50abe35e8bce82d7027402b80290732188402b809d02d600a4190889b0fe24ee41578c7684ef5b841718c5c82d709dc3108057013a00a4190889b21021fc421d839927723464a6180c50de626b420c8aa70aba13c460283c9065a05ac17389170ebe1d8c44542778c42015c04e80290642226c84087f106ce540c17183db0b3211fc0ea80c52e7a1e2c24e827688ff02741cc43dd8ba624141db87a714e10ed6215875b0de10e6635e8b7a86f70cb43a84323841a372a190c63129a90b462a89144813b0ed404e42af87862532142c551050a11aa10ec72114c65a74535409d843a027431b870d0f4643f419a87011fa1027615784db013a087419186310c3e174c2a9863d1136154c3d6858e843b087404e855311420aba14fc149064108761579115055e136c30f809d0916174c2a986310c7a226c8408547013a0abc02b837b0c3e122c2e985530c6218f444d9081113220e410e86312c425c6c5ba83db0c9d087630f848b0ba6154c318863d113e1ee444d90810bea106415c844103961c04b1087850e5e1ccc4ae874d0e8e1c4c38b86cb0eea1b44369878d29ee2de45a88807065a0f2410e8f8f1f223e547a284f9264e0b441c5829e86f7187c04e848b0ba6154c318863d11361fc4b0542af813a0abc19183990ba618c430f85530c7a226c840962117950c8e02b8028855f015c01483230732154c31882ae86470dec30f848b0ba6154c318863d113e1ee444d9081113220e419196212e361c041ed83dd27ae27545d083d717910c8e30f832309150dee30f848b0ba6154c318863d1136420444c907b0ada555ca43847f0a8d0c8ea8183db0c625c6a04ec09d00ae0c8c1bd81170c3e18c42e985278c7e226c84096de86f7136c02b81170c3e18c42e9863f113642041bd96c08647027430f8057022e18c42e9863f11361fc4840940b0a990a1638293ac84df0914191411f82fa398a04ec09d0c3e015c08f826f083a045c2e98aad2de20a14536426f8c3e09bc293411f823e171c88a861f0c62174c31f889b21020e64b108a68823f015c2c5811f022d13c61e284f0873318c430f837baa060f6cb8d409d8c3e015c1cc837b013a171c31883771545171e02b8116813b092408b80e70c62174c31f8899113641ec8409487222a02721bdc05706f6045c30f826e86f70e6420c832919ae218c893837b24e116ae1df8aa2823f187c31885d30c7e226c84084db023d09be31885d30c7e226c840826e8733187c02b858b0b56045c54b82e3073229b22e1ce8f113516ae30f84db00ae045c2e986310c7e226c840811f813a0b8c08f458b80ae045c30f86310ba618fc44d90810d7a5d4c52a426faea609ba293c58b171d13c644e87b7113e1ee436990bd28264eda161c0d30e0a1ccc16192af021d0e6620e84f0855f1eb41bb8bae82d70b9c17283fb055e08940b5839885c710b4a814231880e10245b040578a4e0b8c11886370062291c58480510c66015c57743af810e0ebc0cf42e3846207dc01885270b562edc1718a708b57170c2ae86330062149cb79889920f619d42d545c38a4e08c431088032de2515c55845ab80a216aa2e0c9d91c9516ae5db91491861122652e93b9154d0d9e5a593b9179d09de2e38b6082e709dc520416d8846139a02bd28928ae49c439080fd06ce552c0b681730b8616ec2e085610a1e144401182bd0912015c19192e30671122624480a50dae1412293c23103ee149a2a6ca5127722a12293c5270b5615345758031146e5384571454d8b56149c1188031146e2b8c38280d30aa210c4b51973d082a22b48568acb11ba0a8c20d854d0ef21c922d5c5270aa200c431987ad06ee2c0a2c8c5530f59149e2c885530b5600c429385910aa6187cb79889b21021ab22c8c52700621544b79889b21025b02293c6330c3e16442a98641113e1ee43eb889b10fa18dc293823100621644a2b86330c3e154c320889920f645241bb8c228b23154431987ad0b21149e06987050a4e042c397850b112d1ab68728bae8cfb293406a8a64876b15441da467ba1ce2d6233ad4570461190e2a891468bbb4e6487245978a1605822a6c61f11022134a0d42e98a9a154c54542318b2e00c41188c1d15362c5c171c55d13b908c631080310b2e08c41718a47161215740e28aef295a136c56d42e38b2e08c417485dd05c65394018867509b62eda171c2e32e7a23744408e4b09b629c2174c5dd0b2e08c417480310c8619d64d4889b0ce9190e5b0955d184d0ba652e82e3214a23743fb88810ace582472596f3024229c42a596f528ee0ba42f291e315621d143aa83b32855171e9dc8c26820f576408342e98bca159cb6b8595092e12141744599989a4ee45b745978aa216642cb85ab81a60a2630f82888b2f16642cb82308b3316640188b012de6226c8409449183116661188599288e1664018861f038a16ac2e384db2dc5171e2d584db0c86226c840861f038a51245d745ab8b565a8c2ee8ace8b57190c2c7889a8b3316442cbc94b28161eb446e86331102190c40284db2de628d22c8c03114765bcc44d908128922a122c7d0810fe2582ca248b588aff) (ReplayFast.packedGroup 6 0x5cf446988db1052209427982fd05ee25943898235041653dc89d8a772d5e0f3c05080bf223a0a5a2a6c2a1003e15342ab9425214e00a407385650aba5d34b518c268acb18c45ac85d10aba2542294cb7516a217442944557984a2ddc311855d29c622c22a6c2a1003e5104612944718ed151e06880cf184d0a86150801f0a8e01fc56996a31645151e03f84db163d0ade14980b2817f429c22082b7017e41c4a7b42f18eb60bc2294c6d30a510ec6369875b076215dc41f87808a531d6c1d882f1280114961d893ec8713155cb8542f1907220a41d88e1305e20e221a7d73d14a1024ea708c4c803f024c1a7801f006200a4318840b2e362a6a00fc34f0126102c2218a830c4218dc3d1833501ca1c0c7e8871324c622d48d790851f9a3d447d48557003d14762458a84854301fc51f4093869e109404982a10915024e21295a3012514562d38f0489e3122c21282a18c4218c420582a0869f110c43d42a18ba2450a098c565026109261ad835d041604841508249037d097e0e5844101ca440c853825f24150d2e3a7877f1186231444390810b590d2619e840d10a20d2441a969e8693213c428884321025952160c411069d071e152870305820d240e394308583509c1a59645058111d626e847484c3002c003818284bf02fca6f425d84c2097412f82691ac909767c4825d1b65137626e88a702d5137625f84cb099a362a24ecf171aa6065472442619fd6360c1308f728913391471c818f1a6511fe6d096430972364a23acd891b3d1186025848c887736b482782611f090f7e8a691ca8283001c0a0434387de575a09ac343026a4c421eecc07067a30221edc20d18110f5ea9280b485f30be442143c1828606f21d7c3b911a906ee0a181ba8733179c94d43918ea61f0c8664201875a13720ffc1ff0402210a1c2c1cb0c564a7c298912486431054856431d8822105c569431bab6e14549fc42b38e0e502ca0688da84e7153c368872a849b514421e42498b9e5d2a117c417215108262f1802883f30fc415995148363224c0b9d36f0a4905ae801903f098e3682083c1f908e9014e0298107167205ac3868b0d0e02502c46d87b91d92292c2aa944727ae2c6c1958afe82d7041c59c8a4b164a588446d87b90aaa05ac02984190c4a1c0421a874f27ae2bfc196845f07ae0e84595851d27d105ae0838b3915be5a8c525410780a6041c386816b0f42528c584416b80a6041c38687a129fd048e09180d301a22b3a091ca3501aa28ea083c7a10246041c57784190866119419693ab162e118cae092e315fa44f4a3d8581070e3aec11a8b28820f1e8435281e5148e44f421a93ab162e03bc0b5832d1c2e585429b810682d710642308e232c2a14dcb4c917f22fa5762091c6a50e021e847978cf5083244f421a88f30dd2118c19682d5059a1c241268ea30d2608243ed8a38819323243b2827280a7014c0918b390192237c42c912b245e2c6a091c12300a504a608887aa8247048c523812902d62c5c8958425109e41ec0b98aef049210ec117417381de555c0f38b370123050c3b2809082d7048c094843b02e62c24386870302d62bbc51685fd1d920c5c5918eab07720e1c76e416b884e05aa0b9c17315de0ad40d841738816109c22588530f6e1c84938969d0eaa2bf436983c10efa1d3c59141298246291c0b9812904932c24386833529e904a6523812915de1104117c63b03632b6c3318b2282e7102c594842308962144840817316121e1c591417382524454577412988162ca4211844b10a2213c41c907b03ca52fc59b8129162e54442fc80b5164504a659484230e4249c41d6862b0bc61a2456d81c902520524584816bad062c8a0a4c1c9083a218a094c755141207a42de4123881650cc46e88df0fee21648958677024605240948ae5147a56242e48ad0829318940a48a3b0a520ee451f4149881650cc46f885929c211341dc8b02825319dc0949115146d04a6205943311be21649e2844d0e265a741c84123881650cc46f88592256048c0a4816b025205b4588416b82da2c120a4d4e102e504a6205943311ba1fdc3808625056a11cc2118a412b122b52091c16d15d1014e5998b2f00a62b5cb518a4280a72cbc5218053160e107409481b115d6052458980ef07be1c4c46480292aae1ff48408122829310742aa81c90e02218c1a18b1f2c42236c3dc93d715f20c6c3e5822080a72cbc52185550e02189406984152816511c8ea88ad215a421446d86e70d9a1b4c36887190fae22cc085810f0f8e014c9ae4129825219c45754129883a2c9c52185550e0218940948b130afa0314a418121163e209c9ff4129964e10ac20e81c9087e218c19d812910721c84938875502920ab4193831d0466209c1b6414995f21b4c8568411163d04a64698123ac422c7a064d769166501fe04e822f00fe136c02b802902d602742e986bd049101fe04e816b00ae18dc06486210642226c3f884890c420c8444e87b70fda226c84087f11132221c41c88290ba618c41cc938518de27b40a483b3075e1d6c4cb83e7298634640cf83710b62048c09486870e8e031c080807f0d6a1e24aa0879308520aa2124cc6f0d022f3a0b5c16b013a08be02b863700520924917822e84ef220471e422f8c621af411784251899092635e8c7682d7092426d816a8493188402b809d02d6))) (q (q (ReplayFast.packedGroup 6 0x3f0a07ac3a9067a0922072c6330c3e035420940c1809e03940608c391766309430f86331512154c2e186408183030407a81bb0c66086430f81ed01a6154c320889b10fa1744097802883db030407280f50b9e04ec31788470ba207b4014421981ea173c060813b0c5e03942e885db005232540f6c567017a478a0ddc0e5009e2f840dd8a6c825f518c23d85970a4503d607a812f0377034c144412f81ea187c072804f14da18cc29340f5809e03943108be10c3a31da072c12f037608640dd8633025e187c11580f5005207b407286410aa60ba427f8a8683db101430f84270c660e8c3ca81ec81eb101430f80f48457187c0dd8633025e2a142a981c50c8254a404e8899114a039c83d885920da55f40a18bf1045600a4bab9457184508ae09781bb069e308c39083cd048a0c2c95441ed8c3e109c31983a30f660fdc4278857028641ec44081ed0c82039c2a5965105d108668c48c26837704bc0278637176e2ebc30f86bd0e9e00a436f8467176104be20381bb0c3e0b440dd812f0182013c115861f07721c142a8844d10a2215c43e88810c82180c9ca9462837704bc060804f0376109c8f087451bfd06ee3108bcf23c21d14b4886df17b104be060804f027606ec10c91bf018a097c319812e84bf2f44b5683b9087a502a097c427281604bc46e85cf04ed08aea708a68843306ec31885d10c8506ee0278367009e0abc2038621037503d62e880f4837717448e740f5884e03d2097d40b0e0e234ca40907b074206ea07cc299025d030602780c101f203040278b5d168e18cc52c8591171905ce35e802882bf17cc0de40c181820864319817301ce109c2a081ec8183013c10c817301ce03045db8baf14ca03444ba855320e9030610c804f0182107c2bf413582be04d210cc2190c6605cc073842703da41ec42786f90cf50866027825e82e7013c14281730c4608645d98a89187230943198553071d0866027828502e6038c2b286330432033ca368dc50ab2154cb1c8c77014e028c606822b064508664a58ab881f303e45d98a8918723094319898312e903e607c8633060e11ac55c40f98c4603e453688850ff251820b9c285009e18dc0c28a5916ee2d745a3863301c62e3430f855301a619046e2889b113e03ac411887d0fae29645c680d31bae158438282190952043c2418172850b013c1a3862308120a1424f85572d921fc4428889b2eba0a2c5db8baf175a154c3d984870c810a2e311849f009e49ec1dc828a890f2ec4318945700510a1624386330a7a2a341428a848a7b121c31983470c4614f407286412dea109c204844b109e41ec836814304a215ca29ec381154d121e1a3804f0aed0d1e02784870a7a153420394eb068d15ce46680288a9b2d644718b608a7b2d2c36e8b3e890f013c526918914a90d1e8c48b7a85172d0c5d7894b179d097e3108b430e9e1af436f825e82cf059c2c4428581ca4f2212fcb4d2d222d1207ccbb317c2035414240f58c664382072c4270e2903065d78bcf07022d0a027c6370182510427990a701c6039407a804f2dea03e2027c13d090e028c027828b0a1103e6060944109e65094014863701c6429c07280f50ba23c1a072c0c103ee02fc279800b2882038c8539093088218dc2a685f32b061584b7a85c72a0e03e4072845b1e2503e631b856101c6541cb7a90a70882072c88194f708b614f42008573068e199498795c681cb1104a3884410396482c849815d0b79030622080e50a965bd42f980f9027651641318047018103e631b825e81cb18dc0fb8335214e1e8c9e180e481eb03e407a80dd0ac214d424380a310da013c145c1bf0516121c2ca939b009d171e38695a31e1516f633996af2c3d0306a2a80c12a350e3e1c786408b5b1c0461c441f8c460ee493d425f883e1e8c12f4191882a06422ccc7fb2aad074e2e881d28b1f29345a585570511162e59f94411765016e46988dd20f61fdc0f5907b038607b40ff805a8aff0e0453841d38c6618fc44d81c3082e250c0e9457794ca15b64a58a708acb252c5f045578afe57845db42898aa60a2224ac05910d212522a6c1a9241514a60008e6b0b4e3bda292c71f0ec2005a240c4b720590ed60c488fa8763393c0c98d5a815301ac054437b8eaa50aa18cc3192b1a545a1a7d4bf02a641ec44c93bf04a217ec31c83b4868b39dc732845d1cc50b8e31082e285fb00c44bd82f7ab464204a61834e858f1b4c1a242a180b607aa14bc2a509025cf20e9c4170c665234163863f21e6016a0e2c553038906eea63906c8253234c46e907b0fee07ac0dd960880ff061403f409d989a02745b38417003e54fc5de409d8252444404e4129983204a45b3894b189904a604e82f71832007c5de94f31899016e02d812903a5007e14b801f0542312ca128c4f05fa2d9c3118251113a1edc2e8837b021a2fec8498c490eb614921bdc01f052e0a846259425189e2a4c60c82fd16ce188ca3787f11136094217ec01f052e0a8417bd44118950276587809d18990bc620c837a852f007c150829700620bc45518117021a29dc849920b1542050c2e883b085e30a5c150801f0fa6122c31882f7021a424c85380e70a52188c2ae86411132227c3eb810b01a231bc1788c0485ef2ddcb518c76852f0a8400f854d154610cc54282a50396424c853920b2a5e2a84073815d0852) (ReplayFast.packedGroup 6 0x28aa018c047008a166c0e4841d010a1f3c43180130061011ea20804680ff104422393b30bfe0d22023d22f008b510403f804518962a4c888809318310116a20807f017e0944849862d030a482c85384412a5e1f4c0ae83350476124401281390e1a26b429f91e91ed23ebc8fa8047008a1ad46ba8fa31e9e09640b0425180fe094412f911108164f9c5e79447175d097e128807f18ee4444a238c2484a301fc5518aa700fe4444542945b056502fe03f81f1003e02fc03f8aab0fa630aca238c82817f510403f801f18f6007c2058aab27ce2f4a03fc07f017e0a0c84990a7088254bc3e983350922098c09c91e923ea011402385f1037e16541e890d7053505862588494817f007c05f944118c20584a84868318d105ce00f8c91288e30d20b0d09300fd02fe05f842502e502fe00f807f0392424c905844102ba05840d8841b04a21f4c05f94ed0e1a1004b57875b1e59094600f8c91288e1f4c61a41b1803e0d3203fc1b128b2031403f911104be09c4128428b8e0610f43c342898baa5672138c411092209c45e08421178509c61dc8411084a235405a88510c4a208ca048bb684bf094403f84270c6a06c43168411027617c4a2c8651018a152c225884f10aa41ec3eb81eb0512043a128c25100fe299c212968322222992128c07f084e44440e9d5a3214106c600f807f2a6606c405a862517d906c603f81b10c6a007c20890f12a22189463441b1803e01fc54f911128b22a4406282b3158d05ce00f84430f46046c05a8625158d04c600f813080ff06c403f9441036205cc316911118361c0c3c3941911a6236c5fe88390f72425c62983cd027617c4322865118b6152cb1341b1a88206c48888bb3054a1d3ca2d9646836351040d880ef2222516419a870d2a8e387c0e2c7030b5906c60d89441152d06c6a2084112222516454480c5054a470c3c34173803e058408d94410f45058600f9441157904c61ed8c3481db007c17f40c190a209c204ec3132aa101fea208bbe80af05840144051aed22ac2027c721087e563a018c221009d007e00f803110e9013e93887210605007e0288057003e013c03f837d14d101fe027805100ae027400f85190181013e02b809d00a201fc14584f1009d01fe02b8051013a01fc245975b0592027203fc633009e2c0c4c98a3e80a3015c04e801f006201445e584df1545014603f80510c46015c04e801f0062094444d90812ea62f844fa8ab880ff015c018848b009e2c7a028c057013a007c0188131091601fc20e80510c42094444d889f10fa1f5c3dc82e9018a05cc5368be10aba042c08787010cde03b49eb81b082e7015c04e803112362a8a03fcb4714b210e45c6405180fe18845978aeb14860714589403182e60144018816586521064938872112f2335c0b2886282e705cc02b807f009e2c0c51f825f15cd064685d800082e707dc028412386560f24a0b93fa80af048c027805702e504c60278b0316462b9c8588a3e80a301fc02840c194d20b8c2e0851c80a30144018802901821af400f40c180a20304018813105320272098c051006200a431880c10262246c573837715dd04c601880290d7a28fa060d44100a2030404e8123806205ca060c05103220304018802902461af45a140c18322014401880290c62188406081c102461574320837311361bd437d87f121023464b0490950196031c35e89910c621884320889f0f72226486387470f7a197c42487e10261048e3108122832301440c8803100521af452a419180a200c401481910d7a29a20c8c051006200a421686bd03a5048e2e894e480a30abc26d804f00a22b4458094ad147901460278051159e28ecb518b0880a30abc00f804f063a1884381973d054a0a5c4698123148e548c2ae8051032218143188713274e2b7400b876515a90abe02782af060e2c0412f8a3c860f013c183891b147d0c1e319841112365c6c52342af809e0aba171c2e314d10c0e0b2830a85fb029c1e042f7ab6630e2174c62f192507768e8938703b90b4618196b6855f2b9c02b86bd15e10a6635e8b188517007c57341d38c46074a144c07d27d50a162b7849883af1d3c0eb4277863250fa132c5cf09b9092620283ae83e30274628400d8ace00320f1c43f062902f631780bc837717942c9416587f60e2a09bd073026d03d62f3816481cb10140f840c18aa651acb05404f809e03940609441049218cc07a93c911361fc417b960b03c503d6072804f01825104124863301ea2a345b08c270aba06ea124cb3f176e5a8c53241e386ee2d620ddc6412192226a07ac6230c3e2d82072c2490c6603d418381bb0be6013c12480f501ca00a42b391e30eaa23340a186330182510417e9691154e2ac4b9e842b03c503962e886bd01c903d620a8621037617cc124863303860304a20973d04be236452a8a5d106e1edca0c874f0c86293c2e883cf014e03d4322802914a60484b48842d038e4fa452b425f8c6601420ddc2490c66097c0dd82652dea51b2132c63308d62afa0ddc24904be18cc38786230376176c3da90b684bf092431980c12882097c0288a5a84bf092431983888493013c12494ad0ad909260609441009e163a10cc6e10da60862115c075226508661068f531ebd07b6370826481eb0f3c87e90df0656505c07a8a5683770e2455240e594d20394553412f9bd2)) (q (ReplayFast.packedGroup 6 0x4444183846703e20eec76e82db0dd9086622d845d02f60c1c15c82192882119c1e281f123b6434210cc219090505ee195832d02f6120c08d845508ba116c23a848304be034c132425f88ea120c08d870306120c4423581c9082a1c0c24181f10f0e1d3c46988db2c8e41ec3dc82a307ca144c20081df04be1e7c38993c504c9097e4c0839508ce4764466825e872b072402280a704be02fc0da4311aa46098a184c4750906136c10cd4ad04c505ee196832b04321a943868c1d0a8605ea0cbcdc91bde065c6fb42198f420cac315913d0d4a50a438986530a9622e42e785f10bde2b445b38b6d0da2463a0e6cd531bba0404708417b81c6377438187011839055e23c8d39032638e207dc7010e062eda001ccd706220c2400181cd07fa072c21880fb29720e5403788c902f503ee194832b06220c2400181cd0396055cb1880fb03960c6417f8ccb05d1055e0ab83d50162186430982190abe5314b774219893e336a0abc3d50aa5000e001815719ae03b622e80ec82af0fcc9d780fb862244f2001c4a907e610c400190df08c603ec32686e119b6339c3bc8ce881f7000c2548560800703ec25481c919ae0c24195832925d215640ab96db2c6a24bc2a88003196e0c7410c836c8ab312a466b832b0652154c497855184ea0a0c2ad8ce28953335c0e682ed06120c441958329044207340e782eb0952061430980250206156408d845d19b6329c676855119a51566141832500061c1421c455399524e0c65545518d5e22ea1f5c3eb288209c21f5c48706ce0e9c26d838f028a104419e842b0e9e5074090835d27d20fac419454d8bf24f722a0c53d08ba3b2201dc03d00765c6229ecedd1aa6064c72445278e0210e2291c4d7273a588203fc1b100fd147618c814705fd1466380826489ff14b430d427d88164fca054c27d01511086262885b111a1082278cf150b3e3bea12ccea51a8a5b3412c95ed0d323a421eeccff1d79007e00f83dc80a7007c02944e5803e208208dc01f0235137e00f96aa89bb007ca76449f803e583224cc01f2a11125600f8af28923007c586448b803e2452243c01f1569120e00f8a9e88eb007c610446b803e2f1a233c01f163510f600f8abc8873007c5634421803e178220fc01f18b1104e00f8b88880f007c6394403803e32421fdc01f191d0fd600f8c8a87e3007c5ce43db803e2fa21e0c01f169d0ec600f8bec875f007c5ee43a3803e2f4a1c7c01f14e90e2e00f8b328713007c64e437d803e32621bbc01f13f10dce00f8c2a86db007c6414367803e2aaa1a7c01f16490d3600f8c7a8693007c5954347803e2b7a19cc01f16690c9600f8a908647007c5dd431d803e311218cc01f15fd0c5600f8c06860f007c5ff4303803e2fe217fc01f17550ba600f8c0885c7007c5b242c9803e2e42159c01f172d0abe00f8b9a854f007c5bf4299803e298214bc01f16a90a2e00f8c148507007c5404275803e3042138c01f1495099600f8c6884c7007c5b9425f803e31aa128c01f144508ee00f8ca2842f007c56141f9803e31fa0efc01f18c9077600f8c4083231a2442840f5803e03d45c086a7171103d607a8ad5078611344289081032103d60ee80f5170a19dc5a241dd803e4a7c5c44191aed22e12049c1910125074e2f7859482d70ec477241699ab6061c72740b98172569203dc0110a2201ea0b0c65d2415057634c827482ab01b4253413b8a7616ca09cd7370cf2000207cd20b0eb6220a049cf1b01263c9205ec0bd008a00a48f094590fea518a05ec045005217b409d8567017a478a072c169073502fe3c887652859024e3b78000810b11d4132808502d6130c8064085899e5b2a03fc01f15560ee455e4047803e1b4c6044045a88200c403f9111012603948ee804503ee011c5e784211799011e8888047008a00c403f809328b2077c1f785f1027643f439081f7135a4774386843f0c5a07e42cd863520fe3b240738339289e02fc04240e5935a2a9c55297692106224a049d1dd154631dc2108c74810b04eca2c966323d206e400c818280ff12440234031a88200c4023862d027617c488881df28b2194420180c50a96024c07283b90e9e03e40428139084601fc9d98625176d04e61dc828b176102161dc8635010903e607c8a6b14ca108cb4140f98e9e109c07c909710764204ad1915a81f31d3c1dc947d150d0396023862d0be21944049854b0062516406281df0806444402282ed03a21d3c072858b17aa266438194192c8e0cf41d4875b0f0e0f9415388d311b2236c41c88370f720dbc1b6941502aa053c396823f042e1bf2072d3e5185a1c0c3c388db0f721ccc3688491190d024e0fb8044810b32e41fb885502861f5c2724031808e424c316804503a206140188093027617c488881df28b228ac1f783f1018a02fc19c81dd07721044042828b176e4b1c5cf4093808a43f401880470822011409d85f12222077ca2c83ef07e202fc19c870d01261c0ca0c8fc30baa1244605409397e64b1c61c4085838618d4213907f19720fdc7488e3f01d603a4427814d03fe00d407c4031808e424c0188085012629941dc874f0f0e1c0c21e945101c9024e02380310126021205fc437048a0f341cb8645037e1e3c03183248127109c0e94085808a10dc544941914f209141e681df07de0fc41cb813b0be251640df91f507ea) (q (ReplayFast.packedGroup 6 0x33e0a5848706de0e3c14c81c1091610b41b3840f0c5255743a790b704e2556c46988d911b623741e581352d2204b4093907b10ee1edc41287f7022e346431a94b729ce054407380f10f4a1f2406782170da20a242ea83bd06a60e443bd89650b4a169c06b831b09a9033e14c88dd0fee3464062836f071e17cc09480cf05d61b3c192414b85320dbc1c7817105da0d7c0e08417086a0d9c9f2955d07521d3c85b811704e2234c46c88dd0ace179c9d388370fee052c15182a5282a3464192820b018a1064170845d058d096621a845d04b105c615d82830da601241b8817106490dc6241835f09d50aee14c836f071e0aec14c82712aba0d9a15dc417090610ac0e083cf06e20d9c19e83a90e9e42dc46988d911ba210c41b87f706b6346410580c505761f8c1924387864a252c21c43718832116c19283670e060ea43a78cd886df05d41b7807f2b59095e12b848286df05d41b7829907a6525421e848706ce145c427883901f2045a1b7c175070e482a163c2b9065a0a0c11a82c682eb0a641b7827106ce04ac1df8629216e1d3c39c88d327d20fa41f188292416429c243817501ce03f408b84830bb250ac3aa95bb29ed0dbe90581432126121ca12811706ce105c3ad833d075242dc3a788d311b250ac41c88370f6e17541b783712d3e0f143be8217085208cc10582830d96029c024829a8a4f10f429387d8826304c4203454181c612a46e8451380ba204422244a987ee033c18e44a18746136c153449f819e034c26d83b0893306140e8812b0d8d125600b802885f30a9417c439f8a2221741cf44898236110c3d14387870e55621c2c74f1db2161c7704357a58a1e8a1a6c50b0a450b2621e82c90712105c689968906990c4614a86e086130c241ab8311070a3652240c57527450f1636983bd0ef90c661e283bf077a0c621e2c315078a0d3a1ddc3a305fe0eec24a447fad1a3b320b8c7031d8e05c47644475aaba125206ac7030e022fd2067c0cf0872035414c40cf81a6033c157446787fa1a12222c6af24990eae22083aa85ef0fdc17b80cf17190ff6474804b210d0fceb518b8a87af579498543ab802e4a7c00b9089039614c41c5c62b2249005e00b84db03620fca05ac74f03f1005ea3b83d7055e5254029838b07560e9c19e80b507e61c04b10855511a6236c41c87b903ee098c21488170a261c4c159801729f223321ebd49500a60e2c1d586690fe620dc3a784a087575254029838b2aba104a1c5c36d054e5a8c1f940b587e652540fb9477016a0a9c1a781f1080e0d3420b84250756111442887f12b120db205ad49528ee07dc1eb8347071618a424c80b487af5574a3b81f7059212641eb43f781a2034c0af43f388720d9ca4a827107e610f41db84110c4a439446f885903ee235424143f389b60a64a4a827106ce04aca3b8487067a0e9c39c425784ae10e21cac0412421007e1748315003e1efc85b4393872616043cf438586ae12d46d5435786120c4426584b31b2d0c4626784cd09010c2623f964309a212ec81141999e323b7c0cc8d54860339c46a981871c910b8e333885084cf0e1c13342a1833239b20c5c4890316061c0ca8e6c8317353c0c58d3884d3102cab6425f8c2219420cec3bf033909760e485670c5a186c2f1844125420866298908884271e848a542118e9e102cb5f83f70a9a2142107c427105906d6a73953b0c6a0a820bdc38525c5057e171815f0f420334107815f96ba05ec56783c302be11320bdc17b167e424c5ad83ad0846102c0af844682f70b8c0bd87a116ba109c2738b6082f705ec56793a505c505ee0bd8b5d036a083e5af82e3227a1c4c5b086250e0209cc45b908121ca2d620dac17b16ba0b8c3d080cc82f70f0cb5f815f90a24204bb48b60820718ac081408b9dc25a3476d404982f6022c194815f0432083c024849128820ca402482e32d460c72024c20f00920d3ca569441054d01260da804921a5083e0da804906520974109811b08b6021c0c283c50da63a4c6a38edb041e084405895f700764bfc036906f09ea3a9c76a892326d63b4a109c087030a046c22d83c50da63a4c6a38edb016257dc01d92ff00da41bc27a83731d4e3b5449182131da5097611683732aba0b8a116d4ad045750641534219811605ec0da832904320c6418a83030e060efc3a7884a8433022c194817b0606057ca2094ad052d085614b84db05fd057e0bd808b0652057a0dac32908ba046c192870308ba046c14184310da63ca43cc86931e5d0126194804908ba046c0afc325050650641b34049865213740af811b06524744a11845b270e4c0c2a0804923b64e0c0da8297019e37720dacd531dba09a47904049a84633ac981938727060c0c248825d036a08b4180804882bf0ca40af87030649057e1b3828306524e6c98193872706508c12e822d0602057c7f78e5f06ae419a0afcceb08b6150402481b504e1022e241811b02f6117410c825f04c607c404583070da6103c241815f0be608540df415f860e1b841de8eda811705ec22e821904be04f40f8817b060e0ef40bd845d0432097c24183070612351c04581df0be6057c11591d72baa4ccc3f3422ba61208ac8b443098432098c0f8840f0906085603e82650aaa085212fc26309060c1c233808703e204ac1dd8e411a8e59ccb3e4219843211d422e817b0a32) (ReplayFast.packedGroup 6 0x31c051803521be0ce2063c23b0aaa00141be93fd048a0f2416181dc801f003c3d080c6801f18b40028c95020a316c0a49447186e1074072800f17bd0396002810518b632540a49447186e155431280e528ca15f20a4c005156d04160028105156d04a62b39272820b07240728005192a07dc5ef80bd00a6041420e862d20f2113c06280db0252088408c8c75069a186a094c1c901ca00140fb8bdf017a014c0829079220e0c9c16d80b12a6a302a082c005192a155461b870d01a61054a05913f11a6236c456871320f61f5c43f83e523b2043c08584d70052039c28586030a9215140f5971f031e3c5a072c0c70f4200143808c94818f18b432985cf039200143528b2d156e19543ce879b017a1c8429b852f0eaa014c62d90a70c362f7c2b185b501de44b40144005818e1094002840b0896214484080cb216e139c63e4005800a04a422180bd0292039495090a724162c840b08537066a0f74a7b40e5817a031c212805301ca0f0c226884f20f6031c21296e10052055c1e1844d109e41ec212812901de04140f38091014505262218129017a031c212800500a60f0c0a480e50a7e429c9058161066a3af476083d307b20e0c1af8255242a3a920a4c05307861134427907b02525b8410440c7800a031c0a98bc0818f001454c80c7162a02f4065909318aa564c63140c7800a47f442890812ed2318a05fc5f100a500be225884f038207fc314866310a21fc483d81b4800b001401780c70c52032c05e8609017e014c0a294570145031e01784272dd60012017c00503ee00bc46f8859089a0ee45e6402fa8162f92002c1f7000a00bc5da400583ee001406580c7084e052419d80bd0816112c427907b1072014c93896e10eaa00a41e194572b7a028a063c0bd018d00160b681f7000a5a8c5f2400583ee05c40149653109e41eca5f800482e304a4a2b80a30322145a0b6c1f714de109c0abc40b0896055c428402f805e5a3a0abd0812ed22afa0a9c67718c5052e49780528253110c0d88216824f04a4830812720d104a609487690ee64162094d0630ed64142093c76f20ad049652a83f716f5044e2a394d681ef155c33e8a7081e3062c02940eb88f20ed40ab40e589ce2f92065c0cb17160acc072870b169103960728b9501962e2c159947b0eaa2de4074830d15b103a631a81470bb20efc1a540e581962e2c07282b3227a1c4c52d8b49172611f43478b6c81cb032c5c5817b0565032e0658ad90786039422640cb81d22d2484980cb0145039642890812ed22e4a065c16d172500be42890812ed230fa002c0cb22220ae4072802901d218a431a84270386102cac884e7089609a42399561109e214437a907b03fe1fc40f58d1902a2053405b802f000a11c43c487a927ce0aac28687af108a1cdc1a8834081d3109c2738b9281cb032c5f380451692198c5e640cb817e031e57691fd10a24204bb48be4817f00a483e80528147028c64383fb017e1a945c140bf882e2abcb3d8c8c81472abc64694e1185e0fec27396a3084e31545c182b517ad016eb8e848c806b051419e842b077e234c46c907b107220dc0f3895906d65a7c1ae80eb01d21d6411f8035024a1bf2027c3a308ea0f0200fc3eb019d000e02d801f0006510407880a3009e09543698ec72d1a5c32027c255017e07c4156804e817f101c21a825505da08d4aee8ea481470954067804908ba0ca405183a32aa6101a051c255077a1b4c045405b800651041e580cf04aa016c3658135077a022e3a7808a80b7033cb7383bd0269007e849801f065203c422e800304aa0c4c21981af09e6028c01f81ec803f10cc001825501e21064977845f214e0ffc13b8258800751040788435003e0ca415681650e421494a2b9521079e179c1568329083214ac938800301ee092c05f973910c61654b578981072a0a14103401f818e016c1e59441003e033c06583c104c603943fe9081021b549487240e581de557caab85f90052439407288c911a608cc38982fa8197016c00f80cb04a60bfa065c0c72882033c065802902965a8c13240cbad22016a063c05b0796510400f84df086a033c20c82a707460c540f880ef065a10b406394e72d2200a2063c629082e1ff43f89081122e07543c58227018a1bcc17382a305620814a01405ba882007c26f8435019e10640c2810d079e0cb4094802902e2049c1bb82a7074607c407794bf085618d40a984172d4618a43ad87fd10021ffc02d92270fe220bc41e878b212a075415483750df61d1c06580c704721ef411b81131089049e26f812727ca0f020b8c3af0826101c20f814b8b3242da094c0cf0252104cb5184028253033c0948135854e04b6b51836c82530ea426f80cf0e9e049c1e0826301de386c6808f9925a61cf42f385670802059c8a741278e9e10441d4833d216e18a446988d911ba20dc3fb835b09a6082c06282e10546210c9d3842b08d5043606782972d460a2a00fc0f1086a0794a12810d2126429c905821500520c54174839302861d6c1d48001003e1e3c2148979060d03c6888811b019f0a6406780f106ce0e1c3a784350c161e6c1418755216e4e7c1e240f1887a0a641b7838f084e01fc29340cf8f460dbc14c814b090e033c241804906ce03c4a2b811681e30e3c31a838f2aba1d3c85b827111a60f2c83d81e305060ef406bc6d30115))))) (q (q (q (ReplayFast.packedGroup 6 0x349c49d821e848b1ae4102823523be3e72121c2431ae208147d5424383da08446b742379f661dac7da41b38dc21aec7488255052a09fc0d98d61245635b40bd80390d2235c429a8d2b0db21a4c34a8d751af208c42998d76846307ec357805d0dca204c40d874925f906ce0d9823524561aec9a58fa50ed63e9c11386bb0db219949a58053079e0f343b388e90f4506ce11a922b1f5106b6244800e834f06b418e81a710a206cc5db8231186208fc014875b0bb208da11fc25d0d12057a11bc1a7035a0f0c42987b7046d08c618e8a8d034e06cc5db81ad0786214c3db87ed088651dc01485d9046208fc11bc2370efd08fe22087550f3e429c18b8ec4846f1d3c61342318bde482c04494ce83670c740d3884f20f606b4b708c4310a218ac34485e302be07240648c31028a06fc613402f884e00ba0d6c053017a057c0d38851210242dc61341a7889a0f0c1d68053186202f484982312d262eda0accd471db2063c732415190021f5c084414d825a1282084c3e1021104c6a208052822318b402293cf0051040e3828061820a0704399403b8a0a08e2018c03b00621e840d993a3006100ee0988103029a00ec01881a7036606b41d0818500fa07046748e471e2a39bc0888209175201845f141118c5655bc94f4061822255f442a88531d8e20743db833704da09ac176806102b2018408887e50fd21f7440c8d050efa0da412140d1968e03445f040f781c603da01dc103047e00ec0a880410062069c0d981ad0c5608b432980292aea241c09c4151808201b4056403b847e040c05e80310366053411c803b00da4a9467e825f017215120a6c1030dc100ee11f8103034e06cc11c839d000200a411b82510a6a00ec2d0822f1ccd00ee03680ad004a0e7400088d71cda3834757803b1bb205340a880b703fa1bf400a423984723bec78a81df1dd908fe08186e1006206cc0d6823f048a06b40188103036608fc37082571e2a3bb40bd824b1e11095e0d68031020606cc11f86e1049609461288215045e3c1a128ceeb03863ba2125c185035a06cc2cd824b0062069c325956e8497331c66f8ce90842339a122cf1f1dea08bc794423f8082016a11dc4772a0908e611c81ff045e3b9a11ccef903c63baa11bcf150b4239ba081c103006108b631592ba8263069c90540bb89e239ba01dc8d72c6a096a018c031079600de0d8800e80630f44a208003260600ec0078031034e06b408d845d01760dcc36980371c7e3b1c1ac847e8177003c1168030806f1b4c1d0807d1ca239e47a6826d12fe1b840b2881d1e7a13d42748e9711960da47a38f490efa1a3401b936a807700ec1fa800302624c0c96a8e908077110c1e8403187a20c540188297001e000caa7830280630c5400181a7036606b40e4841b2e3200ec01892c50052510c00c80e12d5e02ec197400589aa001211ac4c7000908ce2648004845f131400242278bbe0012110c55b0009085e2618004842b13040024211899a0012105c5d7000908262ea8004840f12f40024205897600120ffc4b9000907e625b800483eb12d400241ed896600120f5c4b10009078e257800483bf12b400241dd895600120eac4d10009071e26780048387132c00241c18da200120dfc3b9042106d626d81b080bb017422241af80ba111440a88af05ea1abc3728718833310540e3415d8c5208ba04ad4a903e9016602c8d550976131c77f922b1de101666aa8255000a13dc27084ed0daa3c640cc8eff1de201648bb802d1e6202543e0881122c61ac4000873b11823ad40ae83f91d39050634b84608027004c0a0419186f2472a0bdc4bf000905c67c78f950e523e4a0b6c11b001d059627d8310827304e478040fb855a106421884008113022400240f78e1a03dc07d8ddc8277001425480e30e1a13742b0855b1be1049635d813b094d044e089812482c30f0c2d5415787862ae20a9c1bf0302014a08cc119023a03c60db80f08147028c76341498bb20f0c0cf4085810a142400241058a9e0012072cedb01ca3e3a074c28d0dc103963938f96819f18542b780c30045032e036852d0716129a063c00510e23bd205ad67924b502360468004806b141c1848004803f16c430085ae801f007c0078659019d003e007843d06ce0e3c87886250871007e192800f087a0d9c00f838f084e5a0a00fc1f7064a003c21e8367019e02f413883b704ad003e06784db071e070c00f842f06ce51041388411001e0c94a0c87870e060a0c46988db079220a43dc8035022e03a43aa92710f3e120c389842d05f100d6067862f0392232406484390e2617941398004801f033c839800f00520e7c02b400f819e510413884db071e166c0b28483085a47643fe90812c4210e2002c005006a02d400783f3156d02d601a80051929028e76187271d9500d601a80a3001e032c3348aa5001e032c051960b18f9028e05187a1018e02d43fc88df001e032cba98be4816b02d401a87f911be1fbc83d800f019643f401483a52ea6318a063c70b014502d6a0f80a2806b00d402940a3806a0ce400780cb2aba07e201ac30d001e032c00181dd295a085a007c00f03f202d410b800f047600141be8701281e236c3dc85550ac24f5c13a803503be511c0ee832d1d8500d6007823b0e02503c46d87b9000a0df426d83db0aaa4f5c13a8411104a1f5c20d825105da) (ReplayFast.packedGroup 6 0x1a5436b866104aa3f8c802904900720d549a388071016458c42082fd055a21ac6d1827f03d6235c03c91ef226e08ac8fd818d00a50ab61408f81055a166c2fb804505f50ab6160876d055a409217ec29304f6368c7c081eb046a0f1c11542fb801e000c07184a91bcd0afe28f82bf02b50bae1968cf685673f647f082351afd0ac61588ee884d33e3c7ec8fdd05260baa122c2691ac5025e15980651122487404b835f048a54142dd8d3b03d63a1217ccf8f1f3e3d947d581df00ca224490e8fb9012e39ec1af8fbf0b76541215ac2b51f3d09b6136900a85e700e47c793471f79090e74b826304864d1c7ec8fdd05d707ac6bf42c987da4ec2142c2c9050a19b2168c2d11b810ba611a8ea885cf3dfc0f58d6885af092c6a7866d03d63be2125c24b046a081477342d39c4238bc7138293046a34ba163ced91a8e08d4769405980b23c62162c2c705890b4680e81eb20750b2e6c28dbf1b8236446af805d007228c20d4c1a906f24ca2164c2c9040a08d47ff42c99b3a077c6c842c7858e363c0ef8d9a858f081411a8ffc858b404481881eb1b5d0b0e29990548583019417942b3856640046c382051fe90ace159823503d64082159cd9303be367a13fc2b3200909a67bc81eb1ef90136148814b009a3b0a114c5390ae905d60c3801c809b1b5c2b086d70d2e1a6414a829102ea14d4026864d04e5013602682691f5905d634c82911d2209fc14a86970d261a5436b867f04aa05d41e781fb0582014c32682291d92568c0448d4483f71b5c2b04175852209fc14a86970d261b5c0ba87a304e614cc0fd417582ea0a440a58ec282eb05d4148864d1da105d634c82911d2209fc14a86970d261a5436b867f04aa05d4160c04d1f8e3d9c7e18d731f4200b40f58fad0577387411885331f890ad66b881eb1f550ace81281eb1b450ac66a681eb1ded0abe113874f0bb90ab694a8f2c855735240fc8ee68553085c6a9415b834e30e20a5c6d70442152c34b86950d96003c0ad81050442152c55c800f0296102c11383c3055229c40fb8a9b11aa214c3db87830e9e2a9a154c00f20fa0a9e4748028854b048c32682388547352410a8d50851f3b6c1478d50853f085c776429999ce337c11a81ac8487090c8138da503d6401a14bc43711ae50f48d9428d851a0a5c0ff82071b590a5e6cc81d5205d0a366d9904f040a40d2144cd5b1dea0a160f58f04850736ec81c81eb203109d61388dad1b1a08bc6d9427184e2403c0ea901484e308cc11a904e84df09bc6cc8dad03be3632137c26f201e08147fd426f846a07ac81742639d2e592c01c8d868487090c7fe81f91b1d090e10b824284af081c6a6424184823532115d041204a5b9474441ef9a9e07fc6a541b38366404c82182171b6106ce0d9900b042236420d9c17b046a36a20d6cd5104ae353a0d5cef51e260774782419f9dea3ca410a8f1282eb06cc7d08fb9042e35ca091c27102463bb40ee8efa824708540fa8ee680ff0b2401b800f00fe113442887f12b1206b2086c12b02590276044819e806f00dc00782a7013a05d40d5800305da01240918413067a0d1c1d382ad078210c461e88d3021905d604e82ed00920a9c3a78174835707dc04e4175ad2e057a04ec1ef0782098c1538123082605d4115845d035609bc196809d052d09be20982a7068e0e9c2a041ab83de0f040ba822b08ba116c21981cb054e048c001815f0e0613cc971800b04de3b740d582d084df048c1d484128457098c0f783c1054e048c209952f0e9e0ea484c829704de0d1c115849484df0f3c75e422b8eb60a7c41f83e683df098c07781e5054e048c209811b075206640af8003068e09d41a294c91c061174702419988221e1c152836511a5048e091800f02360a9c1df874f0332117477080d7052e0cb40af91092155035e12a80d68333048c153874f077e3af476683c92d1a562c14b4123868e08ac007811b0332048c1314199854e003c001815f054a03f41e080ef085a1c0c1e584df085e066416087fd105623148e0871311921e7c1f887550e9e18d43bf81ef0b9e0bf4104422b8006057c115829681fb03f414b86d3001e0abc8568411054d03f61418263009203f41374283879210bc880800f02be511c157427786461c0c191849f00920c8c15283a3081a0b1441288db07461e1c1914275882605141e042739f523edc0f58d7c84e33bdc77481e31e1109b66d481eb205509ae9708048824b01cc092417589b6046c0ba412f825e081472a42699ae607ac7d041ad835a0e2212fc0871a8a329c16982d705964a34377425bab0259ba12ccdb5045e364212bc22f1a9109466d88db503fe3672125cd4b03be3522022c04500510916804902903d6369a120cf0904663ba211bc2370481090e6cd81dd1b4909066a48d5103c6352a11bc2371dda07ac77d4237840e08cc77341fb863e3f444f98518836706cc108817b1ad906ce6b882351f3d013674881fb03661b8412a829504fe090c122804d040a08d47da82371ec63e7434a86b326a6523c6f28fb1269619ac3848faf1caa1a2c10f86e526a2201c3ab878c809b090c6b08d6f1af601343b58d6d1af21a5c9a9948f2696349c6bb866b04821c246ba42418d6a01940fd868b043e1b94403881121661d5c1204245848608247489745048a35846b78d7500ca1ad40ef8d6d26a6)) (q (ReplayFast.packedGroup 6 0x24408b407f806629c4031820f1571018e040805300c6557452e40638d4a003a019c097156251dc08b8aa700fe014c00780331572136c52e83bf0e9e17640314097954e01fc02983a7067a00cc55c84db14ba04ac39c407f8066020455c4033954e00cc558909300a6110403f955d151a18ec52e40338882108c04b86292416050c553803300a651c401490b72aaa4fda04bc00f14ba025c538920b214e1974553807f1519025e52e808f817a014c0a281bf154d0206186800e80ff5a0c22184231562424c0298157001e1c0c331878703ae093452e40799d0e168481e406580ca045c0348a8900f228ec05e815f0816003cb488a870d121a8a03cc0691512019408b83c3081601fc53296bf00f2214203fc00f04ba51dc11f815f01822a1a034c065022e1a9c007406580ca2a240348a8480df1a6c00886e080cb2a14202806915120ee4007874f00ca18b405e8a3b0bb201bc4628079a10250cc546406f801e1e0c22481c080cb01a4544815f00ca42dc54388d3040220e407c8a6480d3003c034830d147501a61df85d90e9e003c352947b06f6057a032c15f00ca557451d4065a126083c532406386f651ea00ac0690029017e0468d4480b3016426d80fd2126014c007955d0259016603f81b5001d01361a7820d0921010e26d832d04ed00e60868036805b01a403795310d7d005631580ab229a178c486401180b2005400896b9009a1a5c34986d7005a0adc141402da27614dc0b686a501660a4c19680e30102568a00ac0150dae004402c86990d2e1a4c34a8255005a40648338f6100724d1c4038811008638d429a828305263f42021cfd104aa0a4c13d82831f1a14cc02e9064805b005400880590d321a5c34a86d70cc209540168043011e018c74880791f6e09cc403805f050220448b18f6b066201947eb4063811e004402c801502da198436b86950d2e1a6401680430d321a5c7488e2304e6018c3b882bf1bd5023e02c8697005a3ea2021c2550a6a14cc021828111ae3ea42968e911a0601e46be8039101a08d43e28fcb101e5c7c73f811b2199010e12a89f31f523dac0478fd30d5e0174021823d24d60d8c71b408f902643bc03cce912e063f52016c0150022016402686990d2e1a5436b8255052609ec0168d91203a3dec7ab802b268e201c40891630132407c0328fff0a6a14cc9358043203501963308665243a4864160402d8d2a1a6434b802d05ce0b440478d5f1b3a00e49a3806500f1023e142816c80f3201c4089163066248741608dc306be166ca82402d8d2a1a6434b85350a66025c01682351e6a14d434a86990cc2023c03c8eba811f38c470c880f011d01e602e80791d45025e69882cb1ad1023e03c80431d7501e640990ef268e3ce2021c6af00ba4c946fe40158dae004402c804d0d321a5c34986950cfe09547f98f551fb63fbc01c8f9b052609ec6c28f7703d63f7c29a85331c4a08c47f8401182960164349904b02da1a5c02c86950d32052c74b804d0dae19fc12a80111a0e3f947ec82691f1e00e4149827b056635fc7b791ef1d0605d47298043100e204400a8fe70b6e541411484768087341c10f915f1bda0ae402180e32cc646ac070862d119e1444a2f40118d2e016434a869902963a5c33f82551f820a4c13d82630022087c9a3915f1be60ae428d80e280231a640a5869704c6016436b8255100e203440887c51b5206cc1368f8323de0264745904d219a063489b80530022001c03980bd01be1f3202cc699029601e402c864d0dae013434b869504aa023c24781250276090c4038811012e091413d82b482771a5434b814b009a01e402c864d0d323a5c12a8293035e201c408813a835f0bcc7cf413b85020a4c047848f00f20164326804d02961a5c36b825505f10496047848f0dae1a5c0a5804d00f201643268268811f052c026807900b2193476b869700f20164326869902963a5c32487a10dae013434a82551dd23c3c6718ef7007247bc09293471cd6382c40687c50276014c0c68d4d0502023a09dc1850bd602f440488cf1a9a54c40138dd6811f47bc40485eb07360d8202cc0790d2a1a4c36b804d02961a5c12a813b00b20a4c140808f037a0a5c75f8ea503be3b0487f8533035e3b2a14bc7771f9d06f636b86950d261a5c34c804d00f204ec02c808f05020a4c33f82551d223f0c7e38fa11ece00e49a388071022458c0de8fad0a6a0aea0dec6610cca019490e82c106620d7c2cd87671f91023e1498f9104120a9a02cc6d7009a1a5c16380790276192c3d086d7009a1a5c349866100b233ac13781fb037a014c0478d3d011205820fdc5bf2db9016636b86950d261a5c34c804d00f204ec0fd864b05ae14d4299852d0592095402c829705a606bc16242c984f6235c1648cd7240e1e7a169ce07046a34a2162c2e91a850a5e12a8ec51c1a09ec0d78eae83f7192c3d081fb05ae14d4299852d1d8a09ec19a92710616339c90382970e7d07ee0fd82350eee09541628ecd0a6a14cc13d82d31b7a06bc6b341fb8c96089c104877700a600a41628d150b7e06f209dd19f00f31b5c0a586970d261a5403c800f03f60bacb7b813b09ba015c104904085d7003c02686990d260bac0d8407983f601e2156c0450bed09fe21694dc80f31e8c03c804d0d321a4c17584dc80f3110c34c814b1d2e173c02686970d26) (q (ReplayFast.packedGroup 6 0xa09bc467000504d6240800282630e2c001412d8426000a095c1d3000504962818002823f19b4001411b867e000a08bc6890005045685a8002819b0334001410da8f6000a085d08b000504264748002820b23cc00140fda33e000a07cd087000503beb77800281db507c00140e5a53e000a070c7110005037e89e800281b717c400140d98bd6000a06bc5e9000503063158002816b1e8400140af8abe000a054c6570005028e3298002812b1944001408b8c9a000a03ac64b000501ce323800280e318b40014059925e000a02bc211209d013e2f78002809b1c045f040499cb20124afd8d3e809306540c78e3a8087195400140398bc6000a01bc221020a00ca016c6a50005004637080110db100661258d4f1df207ac775400f8e9e4e648ad400d919e001c9594003801e06c400694410362003400180e309521c3426e8ddc801b0034029401781120884087400d8362006400b8039001a06140168e3f009e01641ef920a805b006400b8135006e00340c280ed009e016490580df229a126200cc185002e07940068029028e04d401c8019009210b40ce40199cc6064471f4017801a061426d8043002e139408f40178032005c0a640198032106c021800d005206140a381630632013431792c50242066c3f5907b290e039cb0787431cc5005e00680290822006402185d9077e1d3c00b83c91ad63e447cc82ad09f213f407288ab02e1005e26d82ff0da642b41d8400d802e00340c281b1009e07240a6862f224a142cb7c80c50a460ec2006c00d005a04d4aae8036805b166c0b6862f00ae0e7c09f8356801b06140f281b1005a10d4021850107aa006420d859b0ace015c31796f90a22143c2279515015e128c03888cd001a027c03a960e80e3159c21a816d044201bc2b080a31a9a249c2e6402d82da06140f28039005a01c404482211a9a02d472140718ace23342f291ed092e472c30881ba805b04d40b6818503ca037c0d88567007200dc21a8561049e126c2f288fd23da17148e584990f1e26046638dc7037611640768401095257c4016914e80871a9402140478342096a021d44109b6011c1968073003205440238043009210b426d832d00e605b40f3814300e1011e0b6804704d6000c02480ed0032106c26d81430e86351c1dd80ef085a4dec084401989b601f40608019008a014c04380890116025406b804901da060405496f901b2010c17f40d982fa0d7c07780e081af18bc26d8019008a03640be841b01ae196cb7c40d9803201140298029012a022c2ec8e6c812b022c0608019008a014c043802900fa136c0a1818d09ca14741e48158811702540608019008a014c043808b01b6058c06c40db89b60254060832b2df2551c06d40e1a3620bbcae980771c02454c70440d989b6030400c804502fa139402980df0689025604a80c10032011426d80d9079213940be832d1cc5036606c809481bf0efc1d9840681b30cb420d90e2812b030400c80450c5e173c029808708360c6418a8095070a113a04ac0c1003201140298087062a1d3c317841b01da113c2c38ecc80330064a2085e50112014a00cc41b0032036404a80df079202a40bb820281bf025404380c10116025426d808901b20064217841b0392159c8f19613071a572a04ac01900fa025206cc01900fa036404ac09500a5036600c80c100fa136c06b80ed030202a40b7817701b6036409b40db89ba1c340398e1081af030403e8163009a583a00cc0c10836136ca2080530112038406d84dd0e1a0064a89860f2c2647b443096c48033014c03e80d7039a598c00c817881b7038406080df288205b403e80fd01f2036c35f40f989b6218407c40fd8182093a07cc0530836136c0e481530316114c0f495ca81b7014c0608ec501ae06542b38e3f00eb036c062841b0392045418781d900ea168c30d850b0a5e57d40f8852304c90386060944100a605b403e84db039203b422a8153015204540bc96f91112598c4c0920481bf5104060816d00a6022424d841b09b6469c2b393d32c62240206bcec5031e398a060c131011217bc4e68088815301f40ac818d0541025602283cb246d013602684db05fe05b418a874f08220a2c380943311a641ec04a804904fe011a04acec927163b32045c3150e9e09acb4b8302809b106c026826b02da000c029845d008e0c6404387431a8d013621789470116013420d81c90a0241ccb7c805326120b3c12f91b501624c1427c84e30b963504014408b809a14048398053010e35140b280a922c10136045804d0da6021c76386e109f63512045c41b08d901ce02480ef04ed011e0e8920b08ba0124176800f0666000c18c8053068a011c03982ff09421d3c06b407381de051c702802907361604464404786320744176873100e605142038047011501ce17f83af2aa21282038c00f065a010c038800f009203bc0398491069206641a74073801e012438684dd2cb205ca038c00f0092010c077832d08ba116c22a835f00a601c40a380290736091c38684dd04063842038c00f0092010c077842d04aa0bb46fd81e710025be43eb80c5012a042c0388073044239848a98e688133075411a9016812f09646d84091879a00c2047c6e10103004486c407f99d207546734063877e0aba019caa700c62ae40198a71001e01fc52e80bd00a6023c558907d037e) (ReplayFast.packedGroup 6 0x13c05880bf011201ce0e08d5080bf0a7c120405d8482071c14f40138116356a003c04f000e022c01b86e10025001e0038114808b35440fa8d4a800f036c01c805d00a6161402780b1000e10bc21983d502fa03aa003c04f01b602c402e912300e600e4029804508ca017c9d58077001a528434e95f3000e1c2425386eb060a52a403a40778162356c04487010065017e87e8332808b115c20c805f008901ce23186e10832475c022c70d0089017606d83d901b6041c772405b8556077410b8d4a80af3034609907d174d011606a800c804f390c0c98ed6801b00340058d5303f23c2a006c00d1df9002e006802700160a34045905f040e40e2005c00b001a09bc045828280171a5c005804508c21274029404580160034013805726a6448c0a08045237e016c370812f05ca0f3c03283f702b5002e06d85850d2e33aca4f800b000e02fc180853d00ea00e40bf837906fe086202bd3531bb9009e0068027051a36b46cc808f1e5a042c2ce8028808b05040a94027811636ea006c00d015a11ec13a802719d60024296857500f500260398077017e13fc0c28008804f003401382a91b45009e00682171e1500360138ceb008a14b402b813119d6026489185350a66235c00682230106017202bc027015a4052022ceef008a009c6758057026233ac00680c1208a186c1088571209d015e8918045004e14ec29c805711ae003482282230422413c2c1858500bb3d74719905b1f12417472d805d211e33e202bc045004e00e404b80572089025e95990d7027501160138ceb1b1a36cc34b848d0182001c4679125007214b404a402799d6009c6c680451b5a070c6d180971b7202662969134812f01143b98dac810714b42bc4045808a16e42c2807b860202fa022c6cb11ae359467591230b0a35741118d350182160c2b8934f1b72186c6968cf90a72201c2898db6804f33ac0e3807b004e0234022808311ae448c2c280c10b0615c427f8e57030e071c0ea848f19d63e0474b904904564d3c67c86c11c52201c823881126b1020e01385b90b0a0c02022c07b004e071c0ea904119d614b42bc849c804f071c0ea86cb017e410404b88d708763e1429a85331c5a014c8919053008a3d649ac8813103243bc01587c50106009c15c80e31bed025e0ea81c7017e4104675809381825c4203dc6cb04e2071c802808b203101d60609178807f1adc0084031812e026482882332025009601290371ffe08cc6ce4025804a078c1038d90804b36d40f59016800757cc00880030043022c01b801383823c22001c0b502ae000a004c11d02dd000e018800300a6002407e802104aa14d4299870d05720364012801302960a6401e87b0804b030430b85672e2600a4105811b1d5e3c6478a823300ba06b440987b121de009401f80831d3100c600482388007002406780310012033c00184a5094601d2001c0930012033c299852d0a6a008438695f30006129c464832705b60b5414e80c30e3a4e2c03d40938012033c01080cb0136024a067c08501f203940368093abe6129a004c69d01fa008438695f3278e1c24949812924be001c0048493271a03c406796dd060a046404980fe823303c40fb93fd023104a69c5813680eb00440a8815500e9033e9c6849302a5024e89794f680ff0de48ae407580ea05940d640758116059c0d640318116055c11c400399ae000ca1a801380ea022c939400380060044010801302aa235c14d401380ea335c0fd808b2add000e66b802100ea0b7416f822503c200c429681fb0006004ca2e80ce80270044045815511ae129c078886b002615ec1e685690ece024a018c69f118d0086018808b00421b8401dc1ad03820592010c03b02da00c4045912300421c349c680f102a61a7403f8459278e099c1e8407fa51e4e4a010d38d02a61b8496d82cd05b2008403f8ca68043497c003938d01e2054c0108129023100860109234807700c404581f700764e340a992dd02da00c401d808b271a054c947869d2246424c38688eb08b20f4201dc6e1011614fc01d416f8a6a16fc470416d80a600c4370808b0382354478a819502ca4e34723403180ea05b4018861702de57cc0fd416f89261b840458238806305b4493808b016200c4ab28075293105b6058803109261b8404581b9288a01b411c416783aa08cc08d41659e2a08d4776416383de07541038ef882bf3c8c78c81d51aa9055eaf98010827f030448640f981f2055a084c6b7027e41bc00c92b50282016a06ec6b90001028606080a280b7054c14886e0808f032c02380a70142016c2c681a100f503667038e0d045e383a065c0e5008e0424053809b01b2159c0a581a101ba44e40e786c50195042606c8567029606849e940478212011a056c6bb0021011e06c80c101ca159c48794990296011c056410981b20394487930681f304240e180f8821304240f6817b1ff1042680181df204503e60ab81ff045e3fd203dc0f90212159c06c81672c26037403d813680cf0044047806682b3159c0a5414d8022023c4394129818204a208cc261030604640a6415782ae40047fb81f52019055e0ab902103c640fa0abc1dd042a40b2001ca1f0005005600a800282a30a9400141118222000a0a6c22d0005052e9688002828b114400140bf817e000a065c0cb000504fe8d1800282770ff4001405b80b6)))) (q (q (ReplayFast.packedGroup 6 0xf401480910ffa42045c6962116ed00f6092805d038200f44378068805f036c023802f075a1134427907b297e00a4092856700ce0032023c40b2d2200a421380b709ce2dba017cb69081602dc07a80288007000c06a8047005d00ae01b802b1bc5011e05a81c101b23ca2017c02f084e102422580a110a2486c0ad402f83a2012c0718de3005e0184023402f806e00ae0648dd6800703540178003044e00aa001c02f000600ae029806100e9000e001802f030a02240e0802b00b60c9c37080b11aa1016e0e08089006e105c0348c5d001e02a431a8028805700dc7628ec301163b42001c05d00a60224015800300b60cb4370807280b700ac001805d00a602246a2400380ba10640e880b111ce0cb4067805b000608943d88104800701740e888e701620cb420c82e505c2000c8ce405ba24603e2015c05d00a610640e8802b2246016c05888e7065a03e202dc089006e3532015c05b00ba014c113803703a202c4473832d019e048c036802b00060bc40408fb8819f0174058832d01d203aa040c1e501020002064c0530112089c0458dd911ce353a017c0c9005e00a2064c0cf0072159c03380c9001a014a067c02f024a00a2017c409005d0326204953b012f003c014409398722e340e28092804b102c04b400f804a003a04ec09d001d031e068800e8113022400740bb8f76003a05bd3e7001d02a68fb800e8143564c007409fab12003a04cc6bf001d025e9e2800e8127548c0074091aaae003a043cd13001d01a6856800e80cb52b400740518aaa003a019c087001d005e0078be11766034c2aa940b0642475446d86cb08f61f5c00b810f015e025a007c00f016a014403480332816236c3dc80cd0205014600780c101ca001c0a2400f80a200cc0078a5900c35d4c46d87b90e020182007c05100e202f4029806500661c045518161001e026c0e040658b9e03bc113405180a2014c1e1803305c61132030c0d500c10146032909300a207dc44a405180ca424c0f2809900a2237c42c8093012102661d680330436019484980bd0066295c21187010131019605e803300ca19dc526406580660e0403286272ed2237c42c957d2eae027c10e90f115424ff453b409f80665da446f88592256299c8788a92813300cc31283ad04f9024e1d683b914d2424c55040918816111a046c0c102b9020e06080c88103036c07f407b815e55fa03cc0db228101d602e804680b300e40ac404b85ee02340194049873a0412013c3c9004d011e06080db012a02bc01ec00d011e004401f80ad2a5a0e6464480290eb60372006c1c10182036c02c8ce91e2a082400680290b7e011c0674031815e58ba015c3d70155008e052809f004500962b38039030a022411381c10196019c6d5401da4e22daa005c04f02b2121406081332c920af2000c03100160614000920d1da100060c2802b004a0004005801d007a1ec4063401d803a39da015c00b1cee00ac018818501620a5400e403180160244029402b801602ec03d8ed0804b002c04880530016000473b80a90356067c03691e524ba007677281891c9d0006050800b0082036c234807501964acc000400b8016036c00e800b01b6014c0128f29015a0a22012c00b022a006c2e786cb0056009465886a8805708cc08f401d8b0a014c00dc1691ced002e08a8e7700f200c4005801d1b62414400d9051040e40cc68d8099024d006e6d882072066346c29a86c5012638c4029912311ae129c2998f5b1f0e415401586ab05ea006a00ec00b00f239dc00e825103aa081481b401d809200c404980992246235c04181a5009607546af8dc1003a34da025d0611ebe007472e404999620754691400b80f200c4024804b044e00c46d89051040e40cc656800b0e460b0a03cc079016e05340148081011e416205bc0791cee167c0a6802880f302b40a68029011e01e202ac05d00a5006e0fe8055022200a4a988df9020202dc079801b0fa2053c96c40818b4e16747464077808258fa00cc07f005204e408280810161000605080db00020414014804503520104b8380371e264b3c2944001818204142b8808b005233d400c861b0352010403b949f0a5e08ec00041078ad6052a082c2390246022c06340a388ba028a04ec227013903fe2dc817c81f34e4c17240f184aa06141ec40eb883211ba072c32d020902ee0d08090803300646ad403b815e00d2006c0af012200340db40199e52081c782400d818204f40518003001a00ec00c816327a64acc05d8028807702bc2968533015a00ec0af85790e4633a2048c091015e0162048c091008e036c072800300da4a94467957b008e082401440918122023c06d80ea8123036c04880eb8b9604e4014409181ca036c0a88865091a036c9e986a12a0a0244371407980f240ca072c0db01410366047803f0f2d017606d80d880b7016c056805c81b303040a240d5815e0382067c1631aa23c541028efa819700e409f409b809e03ba04bc07d010902361438a58808b0114046405b80b60ac2022c04503f2071c77d405d84820174151408d9dee095c784407b852602c203bc5151ced01d6020874080bf02c4036880911ae068a013c2790686549a004c0271a99001e03b8075007200a400380db009e02c411b853f0382354402f8ce9001239bc029808d028e298a03bc04f0dc101d602786e101b6) (ReplayFast.packedGroup 5 0x3600292e30396030407e9355001303040028433000e061430a85671ce5001e060800100160014006800f009e001c1e4816b0002002c004400f8002002c00280a3030100360608005001e0f240038095015e002c00283c9000e0032007c001001600140c080b3009e002604580370011003611380891a9d000600080b50009000600280c10002072c97181350a62010a000c0cd030a003407681910001003601680048017002c05780e10017001400781850162003400580b5025a01fc013400f800a00340c280b10526003c0c280ca801f003c086400d830a0014065800d016a043406c800faa0a4b24024400d830a002c065807f016200141e4805f24a20614058806b050202ac02081048017061406a80b100160efc03e81c1001a0a4c147400d830a035405880052b8200541e492e32e0e0104493805908664fec02f83ef020a023c1408396801703040c2800b000e03bc058400b800a4b8c26d80b92b820614005804f01c2029427791cb02560164083938b2ba2094c1e489ad0226065a005c00525c6136c05c95c1030a005412981130055001606a8185000a003c04482270016110403780772c020414952839d29ed002e01b800c800b000c0028be10c4a002c0e080631795002e001804f000a2f84028804d00322d1c0e480c1030a005c20e80cd015e002c01485d91d8a410493982db03b615ec5e5874f1e35001606a8004801b00346ad4019803a0f0c22688510fe258240908021009e00741e1844d10a2420442786292b52045c3a280290256176400c807d030e007c78a84ed01c1007e44386cb0ed2007c247803a803300741e1844d10a21fc404f8021009e18a484095a90e8a04ac08b80290bb200bc046856b0c2a346406284090f16214c3db87ed003205240a180330e5202ec07381f30186015c011818a80671e042d384d8805f00cc36980f11b0213d47f44021803a001601b822700090076001806117c203541138021007e023ca7b401983a2006403080928033105c00c40058786113442987b70fda215443c81c10112027400780050f02169c01440198786113442887f1010e01940d3400380060064038809a8017035c46681330106002c430878f00f5006600180bd00a600dc00180bd03ca089c0448021015a025c2cd8147003a003403f92b5003201e4735401d800201fc6ad400d9a9a022c6a740038006003401780d50052089c010808f007e022401b863520fa02a406f801c805f0494007800c8043070479481c100423c52006c003005e00f421f8053024a01bc006403d81aa0046014820900a6070406d8f15015a00440848ec4805f014c02e802f16d6)) (q (ReplayFast.packedGroup 3 0x1b4c59e80a72866236c43f88d3110e1b2c31280510e02036c0578031010a00d4014847b091e14843018607001616a2007c0030012102c006943311be21641248b42801b000c0048b4a80171c8c3bc87732a19002600080530012001e0038001015e0042004d69108120024b84811710a10026001806117b1001e07e8001017d001602a8001801a013c002800125c6072c006800b01120304004934f000e004c0224007800a0004219806e8003003401c80070002002c002818502fa02d400d400d801a0304007400d800a0004a0e8007030a0034005818b11fa335c00a8099299207a407d401580060014000941d01ee) (q (ReplayFast.packedGroup 1 0x2f84028841700d24fd436586d3038211ec5d180af29e100260008009017a014a004c0010006002400680250e26003c5a08eab0eaa102c03481c11596) (ReplayFast.packedGroup 0 0x383ab0002000c002800915d602f45a380db018e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32189 : (runProg 6 (evenMask 217) (s32189,get4 s32189 0) p32189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h64 h72 h80 h90 h102 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,Z7741,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4470,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5340 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2302 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z147,Z3675,Z147,Z147⟩,⟨Z1025,(R Z4794 u72 72),Z1025,Z1025⟩,⟨(R Z1736 u42 42),(R (R Z5619 u90 90) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2523 49),Z7343,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z354,(R Z4006 u72 72),Z354,Z354⟩,⟨Z1175,Z4952,Z1175,Z1175⟩,⟨Z1866,(R Z6450 u24 24),Z1866,Z1866⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7458 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z563,Z4169,Z563,Z563⟩,⟨Z1393,Z5127,Z1393,Z1393⟩,⟨(R u106 Z2175 106),Z6832,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7607,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,Z7769,(R u65 Z32 65)⟩,⟨Z907,Z4568,Z907,Z907⟩,⟨Z1553,Z5426,Z1553,Z1553⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7115 u24 24),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z181,Z3762,Z181,Z181⟩,⟨Z1041,(R (R Z4826 u72 72) u90 90),Z1041,Z1041⟩,⟨(R u103 Z1808 103),(R Z5755 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2556 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,⟨Z1198,(R Z4981 u90 90),Z1198,Z1198⟩,⟨Z1945,Z6666,Z1945,Z1945⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7474 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z593,Z4215,Z593,Z593⟩,⟨Z1413,(R Z5195 u90 90),Z1413,Z1413⟩,⟨Z2199,Z6857,Z2199,Z2199⟩,⟨(R u127 Z3300 127),(R Z7645 u24 24),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,Z7798,(R u65 Z65 65)⟩,⟨Z960,(R Z4739 u72 72),Z960,Z960⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5468,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7191 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1117 u24 24),(R Z4862 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1830,Z6126,Z1830,Z1830⟩,⟨(R u113 Z2613 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4087 u102 102),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1278,Z5059,Z1278,Z1278⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z6779 u16 16) u80 80),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u113 Z2934 113),Z7496,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4322,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1431 60),Z5225,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2231,(R Z6882 u64 64),Z2231,Z2231⟩,⟨Z3351,(R (R Z7666 u24 24) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R Z7841 u64 64),(R u1 Z102 1)⟩,⟨Z999,(R Z4763 u72 72),Z999,Z999⟩,⟨Z1654,Z5537,Z1654,Z1654⟩,⟨(R u113 Z2506 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3881,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1142,Z4921,Z1142,Z1142⟩,⟨Z1850,(R (R Z6314 u16 16) u80 80),Z1850,Z1850⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7441 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z542,(R Z4139 u90 90),Z542,Z542⟩,⟨Z1368,(R Z5093 u102 102),Z1368,Z1368⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z6806 u24 24),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3042 127),(R Z7560 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z721 u80 80),Z4399,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5259 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2264 u42 42),(R (R Z6944 u16 16) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3420,Z7705,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,Z7746,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4478 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),Z5358,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2308 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z159,Z3718,Z159,Z159⟩,⟨Z1029,(R Z4802 u72 72),Z1029,Z1029⟩,⟨Z1754,(R Z5654 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z7372,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4012 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1180,(R Z4957 u102 102),Z1180,Z1180⟩,⟨Z1870,Z6506,Z1870,Z1870⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7462 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z568,Z4190,Z568,Z568⟩,⟨Z1400,Z5133,Z1400,Z1400⟩,⟨(R u106 Z2179 106),Z6841,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7618,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,Z7774,(R u1 Z37 1)⟩,⟨Z928,(R Z4599 u102 102),Z928,Z928⟩,⟨(R u29 Z1564 29),(R Z5437 u90 90),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7147,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R Z188 u72 72),Z3767,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u29 Z1057 29),(R (R Z4832 u72 72) u90 90),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z470,Z4062,Z470,Z470⟩,⟨Z1229,(R Z4993 u102 102),Z1229,Z1229⟩,⟨Z1949,(R (R Z6733 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u56 Z2852 56),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z600,(R Z4220 u102 102),Z600,Z600⟩,⟨(R u60 Z1417 60),Z5202,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2210,(R Z6862 u64 64),Z2210,Z2210⟩,⟨Z3319,(R (R Z7651 u24 24) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,Z7809,(R u65 Z69 65)⟩,⟨Z979,(R Z4745 u72 72),Z979,Z979⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5509 u90 90),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2473,(R (R Z7197 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z250,Z3861,Z250,Z250⟩,⟨Z1122,(R Z4889 u72 72),Z1122,Z1122⟩,⟨Z1834,Z6190,Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,⟨Z1309,Z5063,Z1309,Z1309⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6783 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u60 Z2950 60),(R Z7503 u24 24),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4334 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1444,(R Z5235 u90 90),Z1444,Z1444⟩,⟨(R Z2238 u111 111),Z6912,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3372,(R Z7671 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R Z7852 u64 64),(R u65 Z116 65)⟩,⟨Z1009,(R (R Z4771 u72 72) u90 90),Z1009,Z1009⟩,⟨(R Z1658 u80 80),(R Z5554 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2510 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z302,(R Z3976 u72 72),Z302,Z302⟩,⟨Z1146,Z4925,Z1146,Z1146⟩,⟨Z1854,(R (R Z6326 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2708 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z548,Z4146,Z548,Z548⟩,⟨Z1380,Z5103,Z1380,Z1380⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6817 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3054 60),(R Z7573 u24 24),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4426 u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1477 29),Z5272,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2273,(R Z6975 u24 24),Z2273,Z2273⟩,⟨Z3428,Z7712,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7751,(R u65 Z24 65)⟩,⟨Z896,Z4515,Z896,Z896⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5377,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2315 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z163,Z3735,Z163,Z163⟩,⟨Z1033,(R Z4808 u72 72),Z1033,Z1033⟩,⟨(R Z1786 u39 39),(R Z5675 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2532 49),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4027 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1184,Z4967,Z1184,Z1184⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6542,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7466 u16 16) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z575,(R Z4201 u90 90),Z575,Z575⟩,⟨Z1404,Z5143,Z1404,Z1404⟩,⟨(R u106 Z2184 106),(R Z6847 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u127 Z3244 127),(R Z7636 u24 24),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,Z7779,(R u1 Z41 1)⟩,⟨(R Z933 u90 90),(R Z4604 u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u93 Z1581 93),(R Z5445 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R Z7157 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3823,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u93 Z1077 93),(R (R Z4840 u72 72) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R Z6026 u64 64),Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4071 u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1249 u120 120),Z5006,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u103 Z2007 103),(R Z6747 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7483 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z607,Z4254,Z607,Z607⟩,⟨(R u60 Z1422 60),Z5210,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2214,(R Z6868 u64 64),Z2214,Z2214⟩,⟨Z3325,(R Z7656 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R Z7822 u64 64),Z88⟩,⟨Z986,(R Z4753 u72 72),Z986,Z986⟩,⟨Z1637,(R Z5516 u90 90),Z1637,Z1637⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7203 u24 24),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z262,Z3868,Z262,Z262⟩,⟨Z1128,Z4907,Z1128,Z1128⟩,⟨Z1838,(R (R Z6294 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z530,Z4124,Z530,Z530⟩,⟨Z1317,(R Z5075 u90 90),Z1317,Z1317⟩,⟨(R u56 Z2044 56),(R (R Z6787 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z2961 60),(R (R Z7511 u24 24) u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z671,Z4350,Z671,Z671⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5241 u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u60 Z2248 60),(R (R Z6935 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3388,(R (R Z7681 u24 24) u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1017,(R (R Z4775 u72 72) u102 102),Z1017,Z1017⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5592 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z314,(R Z3983 u72 72),Z314,Z314⟩,⟨Z1161,Z4931,Z1161,Z1161⟩,⟨Z1858,(R (R Z6341 u16 16) u80 80),Z1858,Z1858⟩,⟨(R Z2731 u125 125),(R (R Z7449 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z555,Z4151,Z555,Z555⟩,⟨Z1384,Z5109,Z1384,Z1384⟩,⟨(R u106 Z2164 106),(R Z6821 u24 24),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3061 60),Z7582,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4435 u90 90) u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5314 u90 90),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2281 106),Z7011,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3452,(R Z7729 u64 64),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,(R Z7762 u64 64),(R u65 Z28 65)⟩,⟨Z901,Z4531,Z901,Z901⟩,⟨(R u93 Z1528 93),(R Z5418 u90 90),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),(R Z7094 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z167,Z3758,Z167,Z167⟩,⟨Z1037,(R Z4816 u72 72),Z1037,Z1037⟩,⟨(R Z1791 u39 39),Z5712,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2552 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4031 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1193,Z4973,Z1193,Z1193⟩,⟨Z1936,Z6630,Z1936,Z1936⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7470 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z585,Z4209,Z585,Z585⟩,⟨Z1409,(R Z5159 u102 102),Z1409,Z1409⟩,⟨(R u106 Z2188 106),Z6851,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7640 u24 24),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R Z7790 u64 64),(R u1 Z45 1)⟩,⟨Z954,(R Z4735 u72 72),Z954,Z954⟩,⟨(R u93 Z1591 93),(R Z5455 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2446,(R (R Z7173 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,(R (R Z4850 u72 72) u102 102),Z1095,Z1095⟩,⟨Z1826,Z6070,Z1826,Z1826⟩,⟨(R u113 Z2603 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z496,Z4079,Z496,Z496⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5024 u102 102),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u103 Z2015 103),(R (R Z6764 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2916 u61 61),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z614 u80 80),Z4270,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1426 60),Z5216,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2224,Z6875,Z2224,Z2224⟩,⟨Z3335,(R Z7660 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R Z7832 u64 64),(R u1 Z92 1)⟩,⟨Z992,(R Z4757 u72 72),Z992,Z992⟩,⟨Z1645,Z5527,Z1645,Z1645⟩,⟨(R u49 Z2490 49),(R Z7277 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z3876,Z281,Z281⟩,⟨Z1136,Z4911,Z1136,Z1136⟩,⟨Z1846,(R (R Z6305 u16 16) u80 80),Z1846,Z1846⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7437 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z534,Z4134,Z534,Z534⟩,⟨Z1327,(R Z5089 u90 90),Z1327,Z1327⟩,⟨Z2048,(R (R Z6791 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u60 Z3008 60),Z7547,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z715,Z4376,Z715,Z715⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5249 u102 102),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u60 Z2252 60),(R (R Z6939 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3397,Z7689,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1021,(R Z4788 u72 72),Z1021,Z1021⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5602 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7308 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z3991 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1170 u24 24),Z4941,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1862,Z6358,Z1862,Z1862⟩,⟨(R u62 Z2743 62),(R (R Z7454 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z559,(R Z4156 u102 102),Z559,Z559⟩,⟨Z1389,(R Z5117 u90 90),Z1389,Z1389⟩,⟨(R u106 Z2171 106),(R Z6826 u24 24),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3072 60),Z7589,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z830,(R Z4449 u90 90),Z830,Z830⟩,⟨(R u93 Z1491 93),Z5322,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),(R Z7021 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3458,Z7735,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3465,Z7742,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4471,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R Z5341 u90 90),Z1500,Z1500⟩,⟨(R u45 Z2303 45),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z148,Z3677,Z148,Z148⟩,⟨Z1026,(R Z4799 u72 72),Z1026,Z1026⟩,⟨(R Z1737 u42 42),(R (R Z5620 u90 90) u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2525 49),Z7345,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z357,(R Z4007 u72 72),Z357,Z357⟩,⟨Z1177,(R Z4953 u90 90),Z1177,Z1177⟩,⟨Z1867,(R (R Z6490 u24 24) u64 64),Z1867,Z1867⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7459 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z564,Z4170,Z564,Z564⟩,⟨Z1394,Z5128,Z1394,Z1394⟩,⟨(R u106 Z2176 106),Z6834,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7611 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,Z7770,(R u65 Z34 65)⟩,⟨Z908,Z4569,Z908,Z908⟩,⟨(R u29 Z1554 29),(R Z5431 u90 90),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),(R (R Z7117 u24 24) u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z182,Z3763,Z182,Z182⟩,⟨Z1042,(R (R Z4827 u72 72) u90 90),Z1042,Z1042⟩,⟨(R u103 Z1809 103),(R Z5756 u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2557 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z460,Z4054,Z460,Z460⟩,⟨Z1199,(R (R Z4982 u90 90) u102 102),Z1199,Z1199⟩,⟨Z1946,(R Z6670 u64 64),Z1946,Z1946⟩,⟨(R u56 Z2841 56),(R (R Z7475 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z594,Z4216,Z594,Z594⟩,⟨Z1414,Z5197,Z1414,Z1414⟩,⟨Z2203,Z6858,Z2203,Z2203⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7647 u24 24),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R Z7802 u64 64),(R u65 Z66 65)⟩,⟨Z962,(R Z4740 u72 72),Z962,Z962⟩,⟨Z1606,(R Z5475 u102 102),Z1606,Z1606⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7194 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3858,Z244,Z244⟩,⟨(R Z1118 u24 24),(R Z4863 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1831,Z6146,Z1831,Z1831⟩,⟨(R u113 Z2614 113),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,(R Z4088 u102 102),Z512,Z512⟩,⟨(R u93 Z1292 93),(R Z5060 u90 90),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z6780 u16 16) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u113 Z2939 113),(R Z7500 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4326,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1432 60),(R Z5226 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2235,(R Z6883 u64 64),Z2235,Z2235⟩,⟨Z3352,(R Z7668 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R Z7842 u64 64),(R u1 Z103 1)⟩,⟨Z1003,(R Z4768 u72 72),Z1003,Z1003⟩,⟨(R Z1655 u80 80),(R Z5542 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z3923 u90 90),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1143,Z4922,Z1143,Z1143⟩,⟨Z1851,(R (R Z6318 u16 16) u80 80),Z1851,Z1851⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7442 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z544,(R Z4140 u90 90),Z544,Z544⟩,⟨Z1369,Z5096,Z1369,Z1369⟩,⟨Z2083,Z6810,Z2083,Z2083⟩,⟨(R u127 Z3043 127),(R Z7569 u24 24),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z722,Z4400,Z722,Z722⟩,⟨(R u29 Z1473 29),Z5262,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2269 106),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3422,Z7707,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R Z7747 u64 64),(R u65 Z21 65)⟩,⟨Z883,(R Z4479 u102 102),Z883,Z883⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5363,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2310 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z160,Z3719,Z160,Z160⟩,⟨Z1030,(R Z4803 u72 72),Z1030,Z1030⟩,⟨(R u106 Z1758 106),Z5658,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2529 49),(R Z7376 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4014 u72 72) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1181,Z4960,Z1181,Z1181⟩,⟨Z1871,Z6510,Z1871,Z1871⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7463 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z569,Z4194,Z569,Z569⟩,⟨Z1401,Z5138,Z1401,Z1401⟩,⟨(R u106 Z2180 106),Z6842,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7622 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3538,(R Z7775 u64 64),(R u1 Z38 1)⟩,⟨(R Z930 u90 90),(R Z4600 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u29 Z1565 29),(R Z5438 u90 90),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7151 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3773,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1065,(R (R Z4833 u72 72) u90 90),Z1065,Z1065⟩,⟨Z1819,Z5978,Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z471,Z4063,Z471,Z471⟩,⟨Z1232,Z4997,Z1232,Z1232⟩,⟨Z1950,(R Z6736 u24 24),Z1950,Z1950⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7480 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z601,Z4231,Z601,Z601⟩,⟨Z1419,Z5203,Z1419,Z1419⟩,⟨Z2211,Z6863,Z2211,Z2211⟩,⟨Z3320,(R Z7652 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R Z7811 u64 64),(R u65 Z70 65)⟩,⟨Z983,(R Z4746 u72 72),Z983,Z983⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5510 u90 90),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2475,(R (R Z7199 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z258,Z3862,Z258,Z258⟩,⟨Z1124,Z4904,Z1124,Z1124⟩,⟨Z1835,(R (R Z6234 u16 16) u80 80),Z1835,Z1835⟩,⟨Z2628,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z524,Z4104,Z524,Z524⟩,⟨Z1311,(R Z5064 u102 102),Z1311,Z1311⟩,⟨Z2030,(R (R Z6784 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u62 Z2953 62),(R Z7505 u24 24),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4335 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1445,(R Z5236 u90 90),Z1445,Z1445⟩,⟨(R Z2240 u111 111),(R (R Z6932 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3375,(R (R Z7672 u24 24) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1014 u24 24),(R Z4772 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5572,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z305,(R Z3979 u72 72),Z305,Z305⟩,⟨Z1147,Z4926,Z1147,Z1147⟩,⟨Z1855,(R (R Z6330 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u113 Z2713 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z550,Z4147,Z550,Z550⟩,⟨Z1381,Z5104,Z1381,Z1381⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6818 u24 24),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3055 60),(R (R Z7577 u24 24) u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4427 u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5279 u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2275,(R (R Z6981 u24 24) u64 64),Z2275,Z2275⟩,⟨Z3432,Z7718,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R Z7753 u64 64),(R u65 Z25 65)⟩,⟨Z897,(R Z4518 u102 102),Z897,Z897⟩,⟨(R u29 Z1508 29),(R Z5384 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z164,Z3739,Z164,Z164⟩,⟨Z1034,(R (R Z4813 u72 72) u90 90),Z1034,Z1034⟩,⟨(R Z1787 u39 39),Z5693,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2549 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4028 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1186,Z4968,Z1186,Z1186⟩,⟨(R u109 Z1917 109),Z6546,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z579,(R Z4202 u90 90),Z579,Z579⟩,⟨Z1406,(R Z5148 u102 102),Z1406,Z1406⟩,⟨(R u106 Z2185 106),Z6848,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u127 Z3246 127),(R Z7637 u24 24),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R Z7781 u64 64),(R u1 Z42 1)⟩,⟨Z936,Z4675,Z936,Z936⟩,⟨(R u93 Z1582 93),Z5448,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2386 45),Z7158,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3825,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u93 Z1082 93),(R Z4843 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,(R (R Z6042 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2590 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z486,Z4074,Z486,Z486⟩,⟨(R (R Z1250 u72 72) u120 120),Z5007,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u103 Z2009 103),(R (R Z6749 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7484 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z611,Z4258,Z611,Z611⟩,⟨(R u60 Z1423 60),Z5211,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2217,Z6869,Z2217,Z2217⟩,⟨Z3328,(R Z7657 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,Z7823,(R u1 Z89 1)⟩,⟨Z988,(R Z4754 u72 72),Z988,Z988⟩,⟨Z1639,Z5521,Z1639,Z1639⟩,⟨(R (R Z2484 u80 80) u111 111),Z7240,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z263,Z3873,Z263,Z263⟩,⟨Z1133,(R Z4908 u90 90),Z1133,Z1133⟩,⟨Z1839,(R (R Z6298 u16 16) u80 80),Z1839,Z1839⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7434 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z531,Z4126,Z531,Z531⟩,⟨Z1321,Z5082,Z1321,Z1321⟩,⟨Z2045,(R (R Z6788 u16 16) u80 80),Z2045,Z2045⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7516,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z694 u16 16),Z4351,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5242 u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2249,(R (R Z6936 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3392,(R (R Z7684 u24 24) u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,(R Z4778 u72 72),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5593 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z3984 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1166,Z4932,Z1166,Z1166⟩,⟨Z1859,(R (R Z6342 u16 16) u80 80),Z1859,Z1859⟩,⟨Z2734,(R (R Z7451 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z556,Z4152,Z556,Z556⟩,⟨Z1385,Z5110,Z1385,Z1385⟩,⟨(R u106 Z2165 106),(R Z6822 u24 24),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3066 60),Z7583,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4436 u90 90) u102 102),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1487 93),Z5316,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u106 Z2283 106),Z7013,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3454,(R Z7731 u64 64),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3506,(R Z7765 u64 64),(R u65 Z29 65)⟩,⟨Z904,Z4535,Z904,Z904⟩,⟨(R u93 Z1529 93),Z5420,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7107 u24 24),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z175,Z3759,Z175,Z175⟩,⟨Z1038,(R (R Z4817 u72 72) u102 102),Z1038,Z1038⟩,⟨(R u103 Z1796 103),(R Z5719 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2553 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4032 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1195,Z4974,Z1195,Z1195⟩,⟨Z1937,(R Z6650 u64 64),Z1937,Z1937⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7471 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4210,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1410,(R Z5160 u102 102),Z1410,Z1410⟩,⟨Z2189,Z6853,Z2189,Z2189⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7642 u24 24) u64 64),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R Z7795 u64 64),(R u65 Z62 65)⟩,⟨Z957,(R Z4736 u72 72),Z957,Z957⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5458,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2456 u64 64),(R Z7187 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1101,(R Z4853 u72 72),Z1101,Z1101⟩,⟨Z1827,Z6078,Z1827,Z1827⟩,⟨(R u113 Z2604 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4080,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1254,Z5042,Z1254,Z1254⟩,⟨(R u103 Z2016 103),Z6771,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2921 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z615,(R Z4278 u102 102),Z615,Z615⟩,⟨Z1427,Z5217,Z1427,Z1427⟩,⟨Z2225,(R Z6877 u64 64),Z2225,Z2225⟩,⟨Z3337,(R Z7662 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,Z7833,(R u1 Z99 1)⟩,⟨Z993,(R Z4758 u72 72),Z993,Z993⟩,⟨Z1647,Z5532,Z1647,Z1647⟩,⟨(R u49 Z2494 49),Z7278,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,⟨Z1137,(R Z4912 u102 102),Z1137,Z1137⟩,⟨Z1847,(R (R Z6306 u16 16) u80 80),Z1847,Z1847⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7438 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z536,Z4135,Z536,Z536⟩,⟨Z1329,Z5090,Z1329,Z1329⟩,⟨(R u56 Z2049 56),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u60 Z3009 60),(R Z7551 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4378,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1468 29),Z5252,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2259 60),(R (R Z6940 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3399,(R Z7696 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3665,Z139,Z139⟩,⟨Z1022,(R Z4789 u72 72),Z1022,Z1022⟩,⟨Z1712,(R Z5603 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R Z7335 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z3994 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1171 u24 24),Z4942,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1863,Z6378,Z1863,Z1863⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7455 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z560,Z4166,Z560,Z560⟩,⟨Z1390,(R (R Z5118 u90 90) u102 102),Z1390,Z1390⟩,⟨(R u106 Z2172 106),(R Z6827 u24 24),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7596 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4450 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),(R Z5327 u90 90),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3460,Z7736,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3467,Z7743,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4472,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5343 u90 90) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2305 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z152,Z3679,Z152,Z152⟩,⟨Z1027,(R (R Z4800 u72 72) u90 90),Z1027,Z1027⟩,⟨(R u106 Z1752 106),(R Z5638 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2526 49),Z7354,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z360,(R Z4008 u72 72),Z360,Z360⟩,⟨Z1178,Z4954,Z1178,Z1178⟩,⟨Z1868,Z6494,Z1868,Z1868⟩,⟨(R u56 Z2750 56),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z565,Z4171,Z565,Z565⟩,⟨Z1395,(R Z5129 u102 102),Z1395,Z1395⟩,⟨(R u106 Z2177 106),(R Z6838 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7613,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3531,Z7771,Z35⟩,⟨Z921,Z4571,Z921,Z921⟩,⟨(R u29 Z1555 29),(R Z5432 u90 90),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7127 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z183,Z3764,Z183,Z183⟩,⟨(R u29 Z1044 29),(R (R Z4828 u72 72) u90 90),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1810 103),(R Z5802 u102 102),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2558 113),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z462,Z4055,Z462,Z462⟩,⟨Z1200,(R Z4986 u90 90),Z1200,Z1200⟩,⟨Z1947,(R (R Z6716 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u56 Z2843 56),(R (R Z7476 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z595,(R Z4218 u102 102),Z595,Z595⟩,⟨Z1415,Z5198,Z1415,Z1415⟩,⟨Z2205,Z6860,Z2205,Z2205⟩,⟨Z3317,(R Z7649 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z7803,(R u65 Z67 65)⟩,⟨Z967,(R Z4741 u72 72),Z967,Z967⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5476 u102 102),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7195 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R Z1119 u24 24),(R (R Z4870 u72 72) u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1832,(R (R Z6173 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z518,Z4099,Z518,Z518⟩,⟨(R u93 Z1293 93),Z5061,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2946,(R Z7501 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4327,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1433 60),Z5229,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2236 u111 111),(R (R Z6886 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3357,(R Z7669 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R Z7845 u64 64),(R u1 Z104 1)⟩,⟨Z1004,(R Z4769 u72 72),Z1004,Z1004⟩,⟨(R Z1656 u80 80),Z5546,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2508 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z3974 u72 72),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1144,Z4923,Z1144,Z1144⟩,⟨Z1852,(R (R Z6321 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u49 Z2682 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z545,Z4142,Z545,Z545⟩,⟨Z1374,Z5097,Z1374,Z1374⟩,⟨(R u45 Z2096 45),Z6813,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u127 Z3044 127),(R Z7570 u24 24),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z724,Z4402,Z724,Z724⟩,⟨(R u29 Z1474 29),(R Z5268 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 Z2270 106),(R Z6973 u24 24),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3424,Z7709,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7748,(R u65 Z22 65)⟩,⟨Z894,Z4494,Z894,Z894⟩,⟨(R u29 Z1505 29),(R Z5364 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7075 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z161,Z3726,Z161,Z161⟩,⟨Z1031,(R (R Z4804 u72 72) u102 102),Z1031,Z1031⟩,⟨(R Z1761 u102 102),(R Z5663 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2530 49),(R Z7382 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4015 u72 72) u102 102),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1182,Z4961,Z1182,Z1182⟩,⟨(R Z1894 u39 39),Z6518,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7464 u16 16) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z573,Z4195,Z573,Z573⟩,⟨Z1402,(R Z5139 u102 102),Z1402,Z1402⟩,⟨(R u106 Z2182 106),Z6843,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7626 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3539,Z7776,(R u1 Z39 1)⟩,⟨(R Z931 u90 90),(R Z4602 u102 102),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u29 Z1567 29),Z5443,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),Z7153,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3774,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1070 93),(R Z4838 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,Z5986,Z1820,Z1820⟩,⟨(R u49 Z2587 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z476,Z4068,Z476,Z476⟩,⟨Z1238,Z5002,Z1238,Z1238⟩,⟨(R u103 Z2004 103),Z6743,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7481 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z605,Z4232,Z605,Z605⟩,⟨(R u60 Z1420 60),Z5208,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2212,Z6864,Z2212,Z2212⟩,⟨Z3321,(R Z7653 u24 24),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R Z7817 u64 64),(R u65 Z71 65)⟩,⟨Z984,(R Z4751 u72 72),Z984,Z984⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5512 u90 90) u102 102),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2478,(R (R Z7200 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z259,Z3864,Z259,Z259⟩,⟨Z1125,Z4905,Z1125,Z1125⟩,⟨Z1836,Z6238,Z1836,Z1836⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,⟨Z1315,Z5067,Z1315,Z1315⟩,⟨Z2041,(R (R Z6785 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7506 u24 24),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4346,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1447,(R Z5237 u90 90),Z1447,Z1447⟩,⟨(R Z2241 u111 111),(R (R Z6933 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3382,(R (R Z7677 u24 24) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1015 u24 24),(R Z4773 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5587 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z306,(R Z3980 u72 72),Z306,Z306⟩,⟨Z1148,Z4927,Z1148,Z1148⟩,⟨Z1856,(R (R Z6334 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2714 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z551,Z4148,Z551,Z551⟩,⟨Z1382,Z5105,Z1382,Z1382⟩,⟨(R u109 Z2121 109),(R Z6819 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3056 60),Z7578,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4433 u90 90) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5280 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2277,Z6984,Z2277,Z2277⟩,⟨Z3434,(R Z7722 u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,Z7754,(R u65 Z26 65)⟩,⟨Z898,(R Z4519 u102 102),Z898,Z898⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5385 u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2322 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z165,Z3741,Z165,Z165⟩,⟨Z1035,(R Z4814 u72 72),Z1035,Z1035⟩,⟨(R Z1788 u39 39),(R Z5708 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2550 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4029 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1187,Z4969,Z1187,Z1187⟩,⟨Z1928,Z6558,Z1928,Z1928⟩,⟨(R u56 Z2791 56),(R (R Z7468 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z580,(R Z4203 u90 90),Z580,Z580⟩,⟨Z1407,Z5151,Z1407,Z1407⟩,⟨(R u106 Z2186 106),Z6849,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3255 127),(R Z7638 u24 24),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,Z7782,(R u1 Z43 1)⟩,⟨Z941,(R Z4733 u72 72),Z941,Z941⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5449,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2395 45),(R Z7166 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z194,Z3826,Z194,Z194⟩,⟨(R u93 Z1083 93),(R Z4844 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,Z6058,Z1824,Z1824⟩,⟨(R u49 Z2591 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4075,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5016,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u103 Z2010 103),Z6759,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u49 Z2902 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4262 u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1424,Z5212,Z1424,Z1424⟩,⟨Z2218,(R Z6873 u64 64),Z2218,Z2218⟩,⟨Z3331,(R Z7658 u24 24),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,(R Z7829 u64 64),(R u1 Z90 1)⟩,⟨Z989,(R (R Z4755 u72 72) u90 90),Z989,Z989⟩,⟨Z1641,Z5522,Z1641,Z1641⟩,⟨(R (R Z2485 u80 80) u111 111),Z7254,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨Z1134,Z4909,Z1134,Z1134⟩,⟨Z1843,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1843,Z1843⟩,⟨Z2664,(R (R Z7435 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z532,Z4130,Z532,Z532⟩,⟨Z1322,Z5083,Z1322,Z1322⟩,⟨(R u56 Z2046 56),(R (R Z6789 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2999,(R Z7521 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z695 u16 16),(R Z4370 u90 90),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5247,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u60 Z2250 60),(R (R Z6937 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3393,(R (R Z7686 u24 24) u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3653,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1019,(R Z4779 u72 72),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5598 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z3986 u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1167,Z4938,Z1167,Z1167⟩,⟨Z1860,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1860,Z1860⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z557,(R Z4154 u102 102),Z557,Z557⟩,⟨Z1386,(R Z5115 u90 90),Z1386,Z1386⟩,⟨(R u106 Z2166 106),(R Z6824 u24 24),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3067 60),Z7585,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4446 u90 90),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1489 93),(R Z5318 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2286,(R Z7015 u64 64),Z2286,Z2286⟩,⟨Z3455,Z7733,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3512,(R Z7767 u64 64),(R u65 Z30 65)⟩,⟨Z905,(R Z4555 u102 102),Z905,Z905⟩,⟨(R u93 Z1534 93),(R Z5422 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2329,(R Z7111 u24 24),Z2329,Z2329⟩⟩,⟨⟨Z176,Z3760,Z176,Z176⟩,⟨Z1039,(R Z4820 u72 72),Z1039,Z1039⟩,⟨(R u103 Z1798 103),(R Z5720 u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2554 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4050,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1196,(R Z4979 u90 90),Z1196,Z1196⟩,⟨Z1940,Z6658,Z1940,Z1940⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7472 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R Z588 u16 16),Z4211,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1411,Z5178,Z1411,Z1411⟩,⟨Z2197,(R Z6855 u64 64),Z2197,Z2197⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7643 u24 24),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R Z7796 u64 64),(R u65 Z63 65)⟩,⟨Z958,(R Z4737 u72 72),Z958,Z958⟩,⟨(R u93 Z1593 93),Z5459,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2457 u16 16),(R (R Z7188 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1102,(R Z4854 u72 72),Z1102,Z1102⟩,⟨Z1828,(R (R Z6110 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4083,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u29 Z1255 29),Z5057,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2019 103),Z6774,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2928 113),(R Z7489 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4314,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1428 60),(R Z5222 u90 90),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2229,Z6878,Z2229,Z2229⟩,⟨Z3339,(R Z7664 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z7834,(R u1 Z100 1)⟩,⟨Z997,(R (R Z4759 u72 72) u102 102),Z997,Z997⟩,⟨Z1650,(R Z5533 u102 102),Z1650,Z1650⟩,⟨(R u49 Z2497 49),(R Z7282 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3878,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1139,Z4915,Z1139,Z1139⟩,⟨Z1848,(R (R Z6309 u16 16) u80 80),Z1848,Z1848⟩,⟨(R Z2677 u120 120),(R (R Z7439 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z539,(R Z4137 u90 90),Z539,Z539⟩,⟨Z1330,Z5091,Z1330,Z1330⟩,⟨(R u56 Z2050 56),Z6801,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u127 Z3037 127),Z7552,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4384,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1469 29),Z5253,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2261 60),(R (R Z6941 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3413,Z7697,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,⟨Z1023,(R (R Z4790 u72 72) u102 102),Z1023,Z1023⟩,⟨(R Z1734 u42 42),(R (R Z5608 u90 90) u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2521 113),(R Z7336 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z3998 u72 72) u90 90),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1172 u24 24),(R Z4943 u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1864,Z6406,Z1864,Z1864⟩,⟨(R u56 Z2746 56),(R (R Z7456 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z561,Z4167,Z561,Z561⟩,⟨Z1391,(R Z5121 u90 90),Z1391,Z1391⟩,⟨(R u106 Z2173 106),(R (R Z6828 u24 24) u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7597,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4451 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),Z5329,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),(R Z7067 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3462,Z7738,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3488,Z7745,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4476,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5347 u90 90),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z158,Z3716,Z158,Z158⟩,⟨Z1028,(R Z4801 u72 72),Z1028,Z1028⟩,⟨(R u106 Z1753 106),Z5653,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2527 49),(R Z7369 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z366,(R Z4011 u72 72),Z366,Z366⟩,⟨Z1179,Z4955,Z1179,Z1179⟩,⟨Z1869,Z6502,Z1869,Z1869⟩,⟨(R u62 Z2754 62),(R (R Z7461 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z567,Z4172,Z567,Z567⟩,⟨Z1396,Z5132,Z1396,Z1396⟩,⟨(R u106 Z2178 106),Z6840,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7617 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,Z7773,(R u1 Z36 1)⟩,⟨Z922,(R Z4598 u102 102),Z922,Z922⟩,⟨(R u29 Z1556 29),(R (R Z5434 u90 90) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),Z7134,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z187,Z3765,Z187,Z187⟩,⟨(R u29 Z1050 29),(R (R (R Z4829 u72 72) u90 90) u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1815,(R (R Z5970 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z465,Z4056,Z465,Z465⟩,⟨Z1228,Z4991,Z1228,Z1228⟩,⟨Z1948,(R Z6719 u24 24),Z1948,Z1948⟩,⟨(R u56 Z2846 56),(R (R Z7477 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z599,(R Z4219 u102 102),Z599,Z599⟩,⟨Z1416,(R Z5199 u102 102),Z1416,Z1416⟩,⟨Z2209,Z6861,Z2209,Z2209⟩,⟨Z3318,(R Z7650 u24 24),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,Z7808,(R u65 Z68 65)⟩,⟨Z970,(R (R Z4742 u72 72) u102 102),Z970,Z970⟩,⟨(R (R Z1628 u24 24) u64 64),Z5494,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2472,(R (R Z7196 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z249,Z3860,Z249,Z249⟩,⟨(R Z1121 u24 24),(R (R Z4871 u72 72) u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1833,(R (R Z6174 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,⟨(R Z1304 u90 90),Z5062,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6782 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7502 u24 24),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4330,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1434,Z5230,Z1434,Z1434⟩,⟨(R Z2237 u111 111),(R (R Z6902 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3359,(R Z7670 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R Z7847 u64 64),(R u65 Z115 65)⟩,⟨Z1005,(R Z4770 u72 72),Z1005,Z1005⟩,⟨(R Z1657 u80 80),(R Z5553 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2509 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,(R Z3975 u72 72),Z300,Z300⟩,⟨Z1145,(R Z4924 u90 90),Z1145,Z1145⟩,⟨Z1853,(R (R Z6322 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z547,Z4143,Z547,Z547⟩,⟨Z1375,(R Z5102 u90 90),Z1375,Z1375⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6815,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z3049 u124 124),(R Z7571 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4422 u90 90),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1475 29),Z5271,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u106 Z2272 106),(R Z6974 u24 24),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3427,Z7710,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z7749,(R u65 Z23 65)⟩,⟨Z895,Z4495,Z895,Z895⟩,⟨(R u29 Z1506 29),Z5367,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z162,Z3733,Z162,Z162⟩,⟨Z1032,(R Z4807 u72 72),Z1032,Z1032⟩,⟨Z1765,Z5667,Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4016 u72 72) u102 102),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1183,(R Z4966 u90 90),Z1183,Z1183⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6538,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7465 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z574,Z4200,Z574,Z574⟩,⟨Z1403,Z5142,Z1403,Z1403⟩,⟨(R u106 Z2183 106),Z6845,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u127 Z3242 127),(R Z7635 u24 24),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,Z7777,(R u1 Z40 1)⟩,⟨Z932,(R Z4603 u102 102),Z932,Z932⟩,⟨(R u93 Z1580 93),Z5444,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7155,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z191,Z3821,Z191,Z191⟩,⟨(R u93 Z1076 93),(R Z4839 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z6006,Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4070 u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1248 u72 72),(R Z5003 u102 102),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u103 Z2006 103),Z6745,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z606,Z4235,Z606,Z606⟩,⟨Z1421,(R Z5209 u90 90),Z1421,Z1421⟩,⟨Z2213,Z6866,Z2213,Z2213⟩,⟨Z3323,(R Z7655 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z87,Z3614,Z7818,Z87⟩,⟨Z985,(R Z4752 u72 72),Z985,Z985⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5515 u90 90),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2482 u111 111),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z261,Z3866,Z261,Z261⟩,⟨Z1127,Z4906,Z1127,Z1127⟩,⟨Z1837,Z6270,Z1837,Z1837⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z528,Z4123,Z528,Z528⟩,⟨Z1316,Z5068,Z1316,Z1316⟩,⟨(R u56 Z2042 56),(R (R Z6786 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7507 u24 24),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4347,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1456,(R (R Z5238 u90 90) u102 102),Z1456,Z1456⟩,⟨Z2242,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2242,Z2242⟩,⟨Z3385,(R Z7679 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1016,(R Z4774 u72 72),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5589 u90 90) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z308,(R Z3982 u72 72),Z308,Z308⟩,⟨Z1160,(R Z4928 u102 102),Z1160,Z1160⟩,⟨Z1857,(R (R Z6338 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u113 Z2720 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z554,Z4150,Z554,Z554⟩,⟨Z1383,(R Z5106 u102 102),Z1383,Z1383⟩,⟨(R u109 Z2122 109),(R Z6820 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3060 60),Z7580,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z750,(R (R Z4434 u90 90) u102 102),Z750,Z750⟩,⟨(R u93 Z1485 93),Z5298,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2279 106),Z6987,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3451,(R Z7726 u64 64),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,(R Z7758 u64 64),(R u65 Z27 65)⟩,⟨Z900,Z4529,Z900,Z900⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5403,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2324 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z166,Z3756,Z166,Z166⟩,⟨Z1036,(R Z4815 u72 72),Z1036,Z1036⟩,⟨Z1789,Z5711,Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4030 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1190,(R Z4970 u102 102),Z1190,Z1190⟩,⟨Z1930,Z6578,Z1930,Z1930⟩,⟨(R u56 Z2794 56),(R (R Z7469 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z581,Z4206,Z581,Z581⟩,⟨Z1408,Z5152,Z1408,Z1408⟩,⟨(R u106 Z2187 106),Z6850,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7639 u24 24),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R Z7786 u64 64),(R u1 Z44 1)⟩,⟨Z953,(R Z4734 u72 72),Z953,Z953⟩,⟨(R u93 Z1590 93),Z5454,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,(R Z7172 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3827,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,(R Z4849 u72 72),Z1091,Z1091⟩,⟨Z1825,Z6062,Z1825,Z1825⟩,⟨(R u113 Z2602 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4078,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5023 u102 102),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u103 Z2013 103),(R Z6763 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2913 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R Z613 u80 80),Z4266,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1425,(R Z5213 u102 102),Z1425,Z1425⟩,⟨Z2223,Z6874,Z2223,Z2223⟩,⟨Z3333,(R (R Z7659 u24 24) u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R Z7831 u64 64),(R u1 Z91 1)⟩,⟨Z991,(R Z4756 u72 72),Z991,Z991⟩,⟨Z1643,Z5526,Z1643,Z1643⟩,⟨(R (R Z2486 u80 80) u111 111),Z7267,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨Z1135,Z4910,Z1135,Z1135⟩,⟨Z1845,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1845,Z1845⟩,⟨Z2670,(R (R Z7436 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z533,Z4132,Z533,Z533⟩,⟨Z1323,Z5088,Z1323,Z1323⟩,⟨(R u56 Z2047 56),(R (R Z6790 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u60 Z3003 60),(R Z7530 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z714,Z4374,Z714,Z714⟩,⟨(R Z1464 u124 124),Z5248,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2251,(R (R Z6938 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3395,(R (R Z7687 u24 24) u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1020,(R (R Z4786 u72 72) u90 90),Z1020,Z1020⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5599 u90 90) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z3990 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1169 u24 24),(R Z4939 u90 90),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1861,Z6350,Z1861,Z1861⟩,⟨(R u56 Z2737 56),(R (R Z7453 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z558,(R Z4155 u102 102),Z558,Z558⟩,⟨Z1388,(R Z5116 u90 90),Z1388,Z1388⟩,⟨(R u106 Z2170 106),(R Z6825 u24 24),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3068 60),(R Z7587 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4447 u90 90),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1490 93),Z5321,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2293 u124 124),Z7017,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3456,Z7734,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3524,(R Z7768 u64 64),(R u65 Z31 65)⟩,⟨Z906,(R Z4556 u102 102),Z906,Z906⟩,⟨(R (R Z1552 u90 90) u126 126),Z5425,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u45 Z2331 45),(R Z7113 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z177,Z3761,Z177,Z177⟩,⟨Z1040,(R Z4821 u72 72),Z1040,Z1040⟩,⟨Z1800,Z5738,Z1800,Z1800⟩,⟨(R u113 Z2555 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z455,Z4051,Z455,Z455⟩,⟨Z1197,(R Z4980 u90 90),Z1197,Z1197⟩,⟨Z1943,Z6662,Z1943,Z1943⟩,⟨(R u127 Z2831 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z590 u16 16),Z4212,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1412,Z5193,Z1412,Z1412⟩,⟨Z2198,Z6856,Z2198,Z2198⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7644 u24 24),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,Z7797,(R u65 Z64 65)⟩,⟨Z959,(R (R Z4738 u72 72) u90 90),Z959,Z959⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5464 u102 102),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7190 u16 16) u24 24) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3837,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,(R (R Z4859 u72 72) u102 102),Z1114,Z1114⟩,⟨Z1829,Z6114,Z1829,Z1829⟩,⟨(R u113 Z2612 113),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4086 u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1261 29),Z5058,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2022 103),(R Z6778 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2933 113),Z7490,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4318 u90 90),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1429 60),Z5224,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2230,(R Z6880 u64 64),Z2230,Z2230⟩,⟨Z3341,(R Z7665 u24 24),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R Z7836 u64 64),(R u1 Z101 1)⟩,⟨Z998,(R Z4762 u72 72),Z998,Z998⟩,⟨(R Z1653 u80 80),Z5536,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2505 49),(R Z7286 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3879,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1140,Z4916,Z1140,Z1140⟩,⟨Z1849,(R (R Z6310 u16 16) u80 80),Z1849,Z1849⟩,⟨(R Z2678 u124 124),(R (R Z7440 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z541,(R Z4138 u90 90),Z541,Z541⟩,⟨Z1360,Z5092,Z1360,Z1360⟩,⟨(R u103 Z2061 103),(R Z6805 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u127 Z3038 127),(R Z7556 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4386 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1470 29),Z5258,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2262 60),(R (R Z6943 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3417,(R Z7704 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z146,Z3672,Z146,Z146⟩,⟨Z1024,(R Z4793 u72 72),Z1024,Z1024⟩,⟨Z1735,(R Z5612 u90 90),Z1735,Z1735⟩,⟨Z2522,(R (R Z7342 u24 24) u64 64),Z2522,Z2522⟩⟩,⟨⟨(R Z347 u72 72),(R Z4002 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1173 u24 24),Z4947,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1865,Z6426,Z1865,Z1865⟩,⟨(R u56 Z2747 56),(R (R Z7457 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z562,Z4168,Z562,Z562⟩,⟨Z1392,(R Z5122 u90 90),Z1392,Z1392⟩,⟨(R u106 Z2174 106),Z6831,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7604 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4452 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1496 93),Z5335,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2301 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3463,(R Z7740 u64 64),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32189 ok32189)
